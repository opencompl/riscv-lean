/-!
# Computable IEEE 754 binary floating point

A small, executable model of IEEE 754-2008 binary floating point, specialised the way RISC-V
(and Berkeley SoftFloat's `RISCV` specialisation) does it:

* every NaN result is the canonical quiet NaN (no NaN payload propagation),
* underflow tininess is detected *after* rounding,
* float-to-integer conversions saturate (`fromNaN`, `fromPosOverflow`, `fromNegOverflow`).

All operations work on the raw bit pattern (as a `Nat`) and return `(flags, result)`, where the
flags are the five RISC-V `fflags` bits `NV DZ OF UF NX` (bit 4 … bit 0), which coincide with
SoftFloat's `softfloat_flag_*` values.

The design goal is a readable *specification* that is also fast enough to run test vectors:
finite values are decoded to an exact `sign * m * 2^e` with `m : Nat`, `e : Int`; operations
compute the exact result (or a truncated result plus a sticky bit for `div`/`sqrt`), and a single
function `round` maps it back into the format.
-/

namespace SoftFloat

/-! ## Rounding modes and flags -/

/-- IEEE rounding modes, numbered as in the RISC-V `frm` field and SoftFloat's `softfloat_round_*`. -/
inductive RM where
  /-- round to nearest, ties to even (0) -/
  | rne
  /-- round towards zero (1) -/
  | rtz
  /-- round down, towards -∞ (2) -/
  | rdn
  /-- round up, towards +∞ (3) -/
  | rup
  /-- round to nearest, ties to max magnitude (4) -/
  | rmm
  deriving DecidableEq, Repr, Inhabited

/-- Decode a 3-bit rounding mode. The encodings 5–7 are not valid static rounding modes; the Sail
model rejects them before calling into floating point, so we map them to `rne`. -/
def RM.fromNat : Nat → RM
  | 1 => .rtz
  | 2 => .rdn
  | 3 => .rup
  | 4 => .rmm
  | _ => .rne

def RM.toNat : RM → Nat
  | .rne => 0 | .rtz => 1 | .rdn => 2 | .rup => 3 | .rmm => 4

/-- Exception flags (`fflags` layout). -/
def flagNX : Nat := 0x01
def flagUF : Nat := 0x02
def flagOF : Nat := 0x04
def flagDZ : Nat := 0x08
def flagNV : Nat := 0x10

@[inline] def nvIf (b : Bool) : Nat := if b then flagNV else 0

/-! ## Formats -/

/-- A binary interchange format with `eb` exponent bits and `mb` explicit fraction bits. -/
structure Fmt where
  eb : Nat
  mb : Nat
  deriving Repr, Inhabited

namespace Fmt

def f16  : Fmt := ⟨5, 10⟩
def bf16 : Fmt := ⟨8, 7⟩
def f32  : Fmt := ⟨8, 23⟩
def f64  : Fmt := ⟨11, 52⟩

variable (f : Fmt)

def width : Nat := 1 + f.eb + f.mb
def bias : Nat := 2 ^ (f.eb - 1) - 1
/-- Exponent of the smallest normal number. -/
def emin : Int := 1 - (f.bias : Int)
/-- Exponent of the largest normal number. -/
def emax : Int := f.bias
/-- All-ones biased exponent (infinities and NaNs). -/
def expMax : Nat := 2 ^ f.eb - 1

def signBit (s : Bool) : Nat := if s then 2 ^ (f.eb + f.mb) else 0
def zero (s : Bool) : Nat := f.signBit s
def inf (s : Bool) : Nat := f.signBit s + f.expMax * 2 ^ f.mb
/-- The canonical quiet NaN: positive, quiet bit set, rest of the payload zero. -/
def qnan : Nat := f.expMax * 2 ^ f.mb + 2 ^ (f.mb - 1)
def maxFinite (s : Bool) : Nat := f.signBit s + (f.expMax - 1) * 2 ^ f.mb + (2 ^ f.mb - 1)

end Fmt

/-! ## Decoding -/

/-- The value a bit pattern denotes. `fin s m e` is `(-1)^s * m * 2^e` with `m > 0`. -/
inductive Val where
  | nan (signaling : Bool)
  | inf (sign : Bool)
  | zero (sign : Bool)
  | fin (sign : Bool) (m : Nat) (e : Int)
  deriving Repr, Inhabited

def Val.sign : Val → Bool
  | .nan _ => false
  | .inf s | .zero s | .fin s _ _ => s

def Val.isNaN : Val → Bool
  | .nan _ => true
  | _ => false

def Val.isSNaN : Val → Bool
  | .nan s => s
  | _ => false

def decode (f : Fmt) (x : Nat) : Val :=
  let s := x.testBit (f.eb + f.mb)
  let ex := (x >>> f.mb) % 2 ^ f.eb
  let frac := x % 2 ^ f.mb
  if ex == f.expMax then
    if frac == 0 then .inf s else .nan (!frac.testBit (f.mb - 1))
  else if ex == 0 then
    if frac == 0 then .zero s else .fin s frac (f.emin - f.mb)
  else
    .fin s (frac + 2 ^ f.mb) ((ex : Int) - f.bias - f.mb)

/-! ## Rounding -/

/-- Whether to round a magnitude up, given the rounding mode, the sign of the value, the parity of
the truncated result, and where the discarded part lies relative to one half ulp. -/
def roundUp (rm : RM) (s : Bool) (odd above tie inexact : Bool) : Bool :=
  match rm with
  | .rne => above || (tie && odd)
  | .rtz => false
  | .rdn => inexact && s
  | .rup => inexact && !s
  | .rmm => above || tie

/-- Round the magnitude `m + δ` (with `0 < δ < 1` iff `sticky`) to a multiple of `2^sh`, returning
the quotient and whether the result is inexact. -/
def roundAt (rm : RM) (s : Bool) (m : Nat) (sh : Int) (sticky : Bool) : Nat × Bool :=
  -- With `sh ≤ 0` all of `m` is kept; shift one guard position so the sticky part still counts as
  -- "below half".
  let (m, k) := if sh ≤ 0 then (m <<< (1 - sh).toNat, 1) else (m, sh.toNat)
  let r := m >>> k
  let rem := m % 2 ^ k
  let half := 2 ^ (k - 1)
  let inexact := rem != 0 || sticky
  let above := rem > half || (rem == half && sticky)
  let tie := rem == half && !sticky
  (if roundUp rm s (r % 2 == 1) above tie inexact then r + 1 else r, inexact)

/-- Round `(-1)^s * (m + δ) * 2^e` (with `0 < δ < 1` iff `sticky`; `m > 0`) into format `f`.
Returns `(flags, bits)`. Callers that use `sticky` must supply at least `mb + 3` bits in `m`. -/
def round (f : Fmt) (rm : RM) (s : Bool) (m : Nat) (e : Int) (sticky : Bool := false) :
    Nat × Nat :=
  let p := f.mb + 1
  -- exponent of the leading bit of the exact value
  let E : Int := e + (Nat.log2 m : Int)
  -- the quantum (weight of the last kept bit): `p` significant bits, but not below subnormals
  let q : Int := max (E - f.mb) (f.emin - f.mb)
  let (r, nx) := roundAt rm s m (q - e) sticky
  let (r, q) := if r == 2 ^ p then (2 ^ (p - 1), q + 1) else (r, q)
  -- tininess after rounding: would the result, rounded with unbounded exponent range, be < 2^emin?
  let tiny : Bool :=
    if E < f.emin - 1 then true
    else if E == f.emin - 1 then (roundAt rm s m (E - f.mb - e) sticky).1 < 2 ^ p
    else false
  let fNX := if nx then flagNX else 0
  let fUF := if tiny && nx then flagUF else 0
  if r ≥ 2 ^ f.mb then
    let E' := q + f.mb
    if E' > f.emax then
      let toInf := match rm with
        | .rne | .rmm => true
        | .rtz => false
        | .rdn => s
        | .rup => !s
      (flagOF ||| flagNX, if toInf then f.inf s else f.maxFinite s)
    else
      (fNX ||| fUF, f.signBit s + (E' + f.bias).toNat * 2 ^ f.mb + (r - 2 ^ f.mb))
  else
    -- subnormal (or zero): the exponent field is 0 and `r` is the fraction
    (fNX ||| fUF, f.signBit s + r)

/-- Round an exact signed value `v * 2^e` (`v : Int`). An exact zero becomes `+0`, or `-0` when
rounding down (the IEEE rule for exact cancellation). -/
def roundInt (f : Fmt) (rm : RM) (v : Int) (e : Int) : Nat × Nat :=
  if v == 0 then (0, f.zero (rm == .rdn)) else round f rm (v < 0) v.natAbs e

/-- `(-1)^s * m * 2^e` as an integer multiple of `2^e'` for `e' ≤ e`. -/
def scaled (s : Bool) (m : Nat) (e e' : Int) : Int :=
  let v : Int := (m * 2 ^ (e - e').toNat : Nat)
  if s then -v else v

/-! ## Arithmetic -/

/-- Exact sum of two finite nonzero values, rounded once. -/
def addFin (f : Fmt) (rm : RM) (sa : Bool) (ma : Nat) (ea : Int) (sb : Bool) (mb : Nat) (eb : Int) :
    Nat × Nat :=
  let e := min ea eb
  roundInt f rm (scaled sa ma ea e + scaled sb mb eb e) e

def add (f : Fmt) (rm : RM) (a b : Nat) : Nat × Nat :=
  match decode f a, decode f b with
  | .nan sa, .nan sb => (nvIf (sa || sb), f.qnan)
  | .nan s, _ | _, .nan s => (nvIf s, f.qnan)
  | .inf sa, .inf sb => if sa == sb then (0, f.inf sa) else (flagNV, f.qnan)
  | .inf s, _ | _, .inf s => (0, f.inf s)
  | .zero sa, .zero sb => (0, f.zero (if sa == sb then sa else rm == .rdn))
  | .zero _, _ => (0, b)
  | _, .zero _ => (0, a)
  | .fin sa ma ea, .fin sb mb eb => addFin f rm sa ma ea sb mb eb

/-- Flip the sign bit. -/
def neg (f : Fmt) (a : Nat) : Nat := a ^^^ f.signBit true

def sub (f : Fmt) (rm : RM) (a b : Nat) : Nat × Nat := add f rm a (neg f b)

def mul (f : Fmt) (rm : RM) (a b : Nat) : Nat × Nat :=
  match decode f a, decode f b with
  | .nan sa, .nan sb => (nvIf (sa || sb), f.qnan)
  | .nan s, _ | _, .nan s => (nvIf s, f.qnan)
  | .inf _, .zero _ | .zero _, .inf _ => (flagNV, f.qnan)
  | .inf sa, x | x, .inf sa => (0, f.inf (sa ^^ x.sign))
  | .zero sa, x | x, .zero sa => (0, f.zero (sa ^^ x.sign))
  | .fin sa ma ea, .fin sb mb eb => round f rm (sa ^^ sb) (ma * mb) (ea + eb)

def div (f : Fmt) (rm : RM) (a b : Nat) : Nat × Nat :=
  match decode f a, decode f b with
  | .nan sa, .nan sb => (nvIf (sa || sb), f.qnan)
  | .nan s, _ | _, .nan s => (nvIf s, f.qnan)
  | .inf _, .inf _ | .zero _, .zero _ => (flagNV, f.qnan)
  | .inf sa, x => (0, f.inf (sa ^^ x.sign))
  | x, .inf sb => (0, f.zero (x.sign ^^ sb))
  | .zero sa, x => (0, f.zero (sa ^^ x.sign))
  | x, .zero sb => (flagDZ, f.inf (x.sign ^^ sb))
  | .fin sa ma ea, .fin sb mb eb =>
    -- enough quotient bits that at least `mb + 4` survive above the rounding position
    let k := f.mb + 5 + Nat.log2 mb
    let n := ma <<< k
    round f rm (sa ^^ sb) (n / mb) (ea - eb - k) (n % mb != 0)

/-- Integer square root (`⌊√n⌋`) by Newton's method from an over-estimate. -/
def isqrt (n : Nat) : Nat :=
  if n < 2 then n else go (n.log2 + 2) (2 ^ (n.log2 / 2 + 1))
where
  go : Nat → Nat → Nat
    | 0, x => x
    | fuel + 1, x =>
      let y := (x + n / x) / 2
      if y ≥ x then x else go fuel y

def sqrt (f : Fmt) (rm : RM) (a : Nat) : Nat × Nat :=
  match decode f a with
  | .nan s => (nvIf s, f.qnan)
  | .zero _ => (0, a)
  | .inf false => (0, a)
  | .inf true | .fin true _ _ => (flagNV, f.qnan)
  | .fin false m e =>
    let (m, e) := if e % 2 == 1 then (2 * m, e - 1) else (m, e)
    let k := f.mb + 5
    let n := m <<< (2 * k)
    let r := isqrt n
    round f rm false r ((e - 2 * k) / 2) (r * r != n)

/-- Fused multiply-add `a * b + c` with a single rounding. -/
def mulAdd (f : Fmt) (rm : RM) (a b c : Nat) : Nat × Nat :=
  let va := decode f a
  let vb := decode f b
  let vc := decode f c
  let sp := va.sign ^^ vb.sign
  match va, vb with
    | .nan _, _ | _, .nan _ => (nvIf (va.isSNaN || vb.isSNaN || vc.isSNaN), f.qnan)
    | .inf _, .zero _ | .zero _, .inf _ => (flagNV, f.qnan)
    | .inf _, _ | _, .inf _ =>
      match vc with
      | .nan s => (nvIf s, f.qnan)
      | .inf sc => if sc == sp then (0, f.inf sp) else (flagNV, f.qnan)
      | _ => (0, f.inf sp)
    | .zero _, _ | _, .zero _ =>
      match vc with
      | .nan s => (nvIf s, f.qnan)
      | .inf _ => (0, c)
      | .zero sc => (0, f.zero (if sc == sp then sp else rm == .rdn))
      | .fin .. => (0, c)
    | .fin _ ma ea, .fin _ mb eb =>
      match vc with
      | .nan s => (nvIf s, f.qnan)
      | .inf _ => (0, c)
      | .zero _ => round f rm sp (ma * mb) (ea + eb)
      | .fin sc mc ec => addFin f rm sp (ma * mb) (ea + eb) sc mc ec

/-! ## Comparisons -/

/-- Magnitude bits (everything but the sign). -/
def mag (f : Fmt) (a : Nat) : Nat := a % 2 ^ (f.eb + f.mb)

/-- Equality of two non-NaN values (`+0 = -0`). -/
def eqVal (f : Fmt) (a b : Nat) : Bool :=
  a == b || (mag f a == 0 && mag f b == 0)

/-- Strict order on two non-NaN values. -/
def ltVal (f : Fmt) (a b : Nat) : Bool :=
  let sa := (decode f a).sign
  let sb := (decode f b).sign
  if sa != sb then sa && !(mag f a == 0 && mag f b == 0)
  else if sa then mag f a > mag f b
  else mag f a < mag f b

/-- Shared shape of all comparisons. `signaling`: any NaN operand raises invalid; otherwise only
signaling NaNs do. Unordered operands compare false. -/
def compare (f : Fmt) (signaling : Bool) (rel : Nat → Nat → Bool) (a b : Nat) : Nat × Bool :=
  let va := decode f a
  let vb := decode f b
  if va.isNaN || vb.isNaN then
    (nvIf (signaling || va.isSNaN || vb.isSNaN), false)
  else (0, rel a b)

def eq (f : Fmt) := compare f false (eqVal f)
def lt (f : Fmt) := compare f true (ltVal f)
def le (f : Fmt) := compare f true (fun a b => ltVal f a b || eqVal f a b)
def ltQuiet (f : Fmt) := compare f false (ltVal f)
def leQuiet (f : Fmt) := compare f false (fun a b => ltVal f a b || eqVal f a b)

/-! ## Conversions -/

/-- Round a finite value `(-1)^s * m * 2^e` to an integer magnitude; also report inexactness. -/
def roundToIntMag (rm : RM) (s : Bool) (m : Nat) (e : Int) : Nat × Bool :=
  if e ≥ 0 then (m <<< e.toNat, false) else roundAt rm s m (-e) false

/-- Convert to a `w`-bit (un)signed integer with RISC-V saturation. Returns `(flags, bits)` where
`bits < 2^w` is the two's-complement encoding. `exact` controls whether inexact is signalled. -/
def toInt (f : Fmt) (signed : Bool) (w : Nat) (rm : RM) (exact : Bool) (a : Nat) : Nat × Nat :=
  let maxPos : Nat := if signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1
  let negOvf : Nat := if signed then 2 ^ (w - 1) else 0
  let ovf (s : Bool) : Nat × Nat := (flagNV, if s then negOvf else maxPos)
  match decode f a with
  | .nan _ => (flagNV, maxPos)
  | .inf s => ovf s
  | .zero _ => (0, 0)
  | .fin s m e =>
    let (r, nx) := roundToIntMag rm s m e
    let v : Int := if s then -(r : Int) else r
    let lo : Int := if signed then -(2 ^ (w - 1) : Nat) else 0
    let hi : Int := if signed then (2 ^ (w - 1) : Nat) else (2 ^ w : Nat)
    if lo ≤ v && v < hi then
      (if exact && nx then flagNX else 0, (v % (2 ^ w : Nat)).toNat)
    else ovf s

/-- Convert a `w`-bit (un)signed integer (given as its bit pattern) to format `f`. -/
def ofInt (f : Fmt) (signed : Bool) (w : Nat) (rm : RM) (x : Nat) : Nat × Nat :=
  let v : Int := if signed && x.testBit (w - 1) then (x : Int) - (2 ^ w : Nat) else x
  if v == 0 then (0, f.zero false) else round f rm (v < 0) v.natAbs 0

/-- Convert between formats (exact when widening). -/
def convert (src dst : Fmt) (rm : RM) (a : Nat) : Nat × Nat :=
  match decode src a with
  | .nan s => (nvIf s, dst.qnan)
  | .inf s => (0, dst.inf s)
  | .zero s => (0, dst.zero s)
  | .fin s m e => round dst rm s m e

/-- Round to an integral value in the same format. `exact` controls whether inexact is signalled. -/
def roundToInt (f : Fmt) (rm : RM) (exact : Bool) (a : Nat) : Nat × Nat :=
  match decode f a with
  | .nan s => (nvIf s, f.qnan)
  | .inf _ | .zero _ => (0, a)
  | .fin s m e =>
    if e ≥ 0 then (0, a)
    else
      let (r, nx) := roundAt rm s m (-e) false
      let flags := if exact && nx then flagNX else 0
      (flags, if r == 0 then f.zero s else (round f rm s r 0).2)

end SoftFloat

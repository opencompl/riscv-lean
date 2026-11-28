import RISCV.Instructions
import RISCV.User.Decode
import RISCV.User.State
import SoftFloat.Sail

/-!
# Execution semantics of the user-mode RV64 model

`exec i len s` executes the decoded instruction `i` of byte length `len` at `s.pc`; `step s` fetches,
decodes and executes one instruction. Integer operations reuse the bit-vector semantics of
`RISCV.Instructions` (proven equal to the Sail model); floating-point operations use the
computable Sail floating-point primitives of `SoftFloat.Sail`.

Execution stops (returns `Except.error`) on `ecall`, `ebreak`, illegal instructions and misaligned
atomics; the state is then the one *before* the instruction, so a caller can e.g. emulate a system
call and resume at `pc + 4`.
-/

namespace RV64.User

open SoftFloat.Sail

/-- Why execution stopped. -/
inductive Exit
  | ecall
  | ebreak
  | illegal
  | misalignedAtomic
  deriving DecidableEq, Repr

abbrev Result := Except Exit State

/-! ## Integer operations -/

def evalOp (op : ROp) (v1 v2 : BitVec 64) : BitVec 64 :=
  match op with
  | .add => RV64.add v2 v1 | .sub => RV64.sub v2 v1 | .sll => RV64.sll v2 v1
  | .slt => RV64.slt v2 v1 | .sltu => RV64.sltu v2 v1 | .xor => RV64.xor v2 v1
  | .srl => RV64.srl v2 v1 | .sra => RV64.sra v2 v1 | .or => RV64.or v2 v1
  | .and => RV64.and v2 v1
  | .addw => RV64.addw v2 v1 | .subw => RV64.subw v2 v1 | .sllw => RV64.sllw v2 v1
  | .srlw => RV64.srlw v2 v1 | .sraw => RV64.sraw v2 v1
  | .mul => RV64.mul v2 v1 | .mulh => RV64.mulh v2 v1 | .mulhsu => RV64.mulhsu v2 v1
  | .mulhu => RV64.mulhu v2 v1 | .div => RV64.div v2 v1 | .divu => RV64.divu v2 v1
  | .rem => RV64.rem v2 v1 | .remu => RV64.remu v2 v1
  | .mulw => RV64.mulw v2 v1 | .divw => RV64.divw v2 v1 | .divuw => RV64.divuw v2 v1
  | .remw => RV64.remw v2 v1 | .remuw => RV64.remuw v2 v1
  | .adduw => RV64.adduw v2 v1 | .sh1add => RV64.sh1add v2 v1 | .sh2add => RV64.sh2add v2 v1
  | .sh3add => RV64.sh3add v2 v1 | .sh1adduw => RV64.sh1adduw v2 v1
  | .sh2adduw => RV64.sh2adduw v2 v1 | .sh3adduw => RV64.sh3adduw v2 v1
  | .andn => RV64.andn v2 v1 | .orn => RV64.orn v2 v1 | .xnor => RV64.xnor v2 v1
  | .max => RV64.max v2 v1 | .maxu => RV64.maxu v2 v1 | .min => RV64.min v2 v1
  | .minu => RV64.minu v2 v1 | .rol => RV64.rol v2 v1 | .ror => RV64.ror v2 v1
  | .rolw => RV64.rolw v2 v1 | .rorw => RV64.rorw v2 v1
  | .bclr => RV64.bclr v2 v1 | .bext => RV64.bext v2 v1 | .binv => RV64.binv v2 v1
  | .bset => RV64.bset v2 v1
  | .pack => RV64.pack v2 v1 | .packh => RV64.packh v2 v1 | .packw => RV64.packw v2 v1
  | .czeroeqz => RV64.czeroeqz v2 v1 | .czeronez => RV64.czeronez v2 v1

def evalUnary (op : UOp) (v : BitVec 64) : BitVec 64 :=
  match op with
  | .clz => RV64.clz v | .clzw => RV64.clzw v | .ctz => RV64.ctz v | .ctzw => RV64.ctzw v
  | .cpop => RV64.cpop v | .cpopw => RV64.cpopw v | .sextb => RV64.sextb v
  | .sexth => RV64.sexth v | .orcb => RV64.orcb v | .rev8 => RV64.rev8 v
  | .brev8 => RV64.brev8 v

def evalOpImm (op : IOp) (imm : BitVec 12) (v : BitVec 64) : BitVec 64 :=
  match op with
  | .addi => RV64.addi imm v | .slti => RV64.slti imm v | .sltiu => RV64.sltiu imm v
  | .xori => RV64.xori imm v | .ori => RV64.ori imm v | .andi => RV64.andi imm v
  | .addiw => RV64.addiw imm v

def evalShift (op : ShOp) (sh : BitVec 6) (v : BitVec 64) : BitVec 64 :=
  match op with
  | .slli => RV64.slli sh v | .srli => RV64.srli sh v | .srai => RV64.srai sh v
  | .rori => RV64.rori sh v | .bclri => RV64.bclri sh v | .bexti => RV64.bexti sh v
  | .binvi => RV64.binvi sh v | .bseti => RV64.bseti sh v | .slliuw => RV64.slliuw sh v

def evalShiftW (op : ShWOp) (sh : BitVec 5) (v : BitVec 64) : BitVec 64 :=
  match op with
  | .slliw => RV64.slliw sh v | .srliw => RV64.srliw sh v | .sraiw => RV64.sraiw sh v
  | .roriw => RV64.roriw sh v

def evalBranch (op : BrOp) (v1 v2 : BitVec 64) : Bool :=
  match op with
  | .beq => v1 == v2 | .bne => v1 != v2 | .blt => v1.slt v2 | .bge => !(v1.slt v2)
  | .bltu => v1.ult v2 | .bgeu => !(v1.ult v2)

def evalAmo (op : AmoOp) (w : Nat) (mem src : BitVec w) : BitVec w :=
  match op with
  | .swap => src | .add => mem + src | .xor => mem ^^^ src | .and => mem &&& src
  | .or => mem ||| src
  | .min => if mem.slt src then mem else src
  | .max => if mem.slt src then src else mem
  | .minu => if mem.ult src then mem else src
  | .maxu => if mem.ult src then src else mem

/-! ## Floating point helpers -/

def canonicalNaNS : BitVec 32 := 0x7FC00000#32
def canonicalNaND : BitVec 64 := 0x7FF8000000000000#64

/-- Read a single-precision value from a 64-bit register; improperly NaN-boxed values read as the
canonical NaN. -/
def unboxS (v : BitVec 64) : BitVec 32 :=
  if v.extractLsb' 32 32 = BitVec.allOnes 32 then v.extractLsb' 0 32 else canonicalNaNS

def boxS (v : BitVec 32) : BitVec 64 := BitVec.allOnes 32 ++ v

/-- Lift a single-precision operation to NaN-boxed 64-bit registers. -/
@[inline] def liftS {α} (f : α → BitVec 5 × BitVec 32) (a : α) : BitVec 5 × BitVec 64 :=
  let (fl, r) := f a; (fl, boxS r)

def fbinop (op : FBinOp) (fmt : FFmt) (rm : BitVec 3) (a b : BitVec 64) : BitVec 5 × BitVec 64 :=
  match fmt, op with
  | .d, .add => riscv_f64Add rm a b
  | .d, .sub => riscv_f64Sub rm a b
  | .d, .mul => riscv_f64Mul rm a b
  | .d, .div => riscv_f64Div rm a b
  | .s, .add => liftS (fun _ => riscv_f32Add rm (unboxS a) (unboxS b)) ()
  | .s, .sub => liftS (fun _ => riscv_f32Sub rm (unboxS a) (unboxS b)) ()
  | .s, .mul => liftS (fun _ => riscv_f32Mul rm (unboxS a) (unboxS b)) ()
  | .s, .div => liftS (fun _ => riscv_f32Div rm (unboxS a) (unboxS b)) ()

def negD (v : BitVec 64) : BitVec 64 := v ^^^ 0x8000000000000000#64
def negS (v : BitVec 32) : BitVec 32 := v ^^^ 0x80000000#32

def fmaop (op : FmaOp) (fmt : FFmt) (rm : BitVec 3) (a b c : BitVec 64) : BitVec 5 × BitVec 64 :=
  match fmt with
  | .d =>
    match op with
    | .fmadd => riscv_f64MulAdd rm a b c
    | .fmsub => riscv_f64MulAdd rm a b (negD c)
    | .fnmsub => riscv_f64MulAdd rm (negD a) b c
    | .fnmadd => riscv_f64MulAdd rm (negD a) b (negD c)
  | .s =>
    let a := unboxS a; let b := unboxS b; let c := unboxS c
    liftS (fun _ => match op with
      | .fmadd => riscv_f32MulAdd rm a b c
      | .fmsub => riscv_f32MulAdd rm a b (negS c)
      | .fnmsub => riscv_f32MulAdd rm (negS a) b c
      | .fnmadd => riscv_f32MulAdd rm (negS a) b (negS c)) ()

def fsqrtop (fmt : FFmt) (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 64 :=
  match fmt with
  | .d => riscv_f64Sqrt rm a
  | .s => liftS (riscv_f32Sqrt rm) (unboxS a)

/-- Sign injection on raw bit patterns of width `w` (sign bit is bit `w - 1`). -/
def sgnj {w : Nat} (op : SgnOp) (a b : BitVec w) : BitVec w :=
  let sa := a.getMsbD 0
  let sb := b.getMsbD 0
  let s := match op with
    | .sgnj => sb
    | .sgnjn => !sb
    | .sgnjx => sa ^^ sb
  (BitVec.ofBool s ++ a.extractLsb' 0 (w - 1)).setWidth w

def fsgnjop (op : SgnOp) (fmt : FFmt) (a b : BitVec 64) : BitVec 64 :=
  match fmt with
  | .d => sgnj op a b
  | .s => boxS (sgnj op (unboxS a) (unboxS b))

/-- Classification of a raw value in format `f` into SoftFloat terms: (isNaN, isSNaN, sign, isZero). -/
def classify (f : SoftFloat.Fmt) (a : Nat) : Bool × Bool × Bool × Bool :=
  match SoftFloat.decode f a with
  | .nan sig => (true, sig, false, false)
  | .zero s => (false, false, s, true)
  | v => (false, false, v.sign, false)

/-- `fmin`/`fmax` as specified since version 2.2 of the F extension (IEEE 754-2019
`minimumNumber`/`maximumNumber`, with `-0 < +0`). -/
def fminmaxN (f : SoftFloat.Fmt) (isMax : Bool) (a b : Nat) : Nat × Nat :=
  let (na, sa, nega, _) := classify f a
  let (nb, sb, _, _) := classify f b
  let nv := SoftFloat.nvIf (sa || sb)
  if na && nb then (nv, f.qnan)
  else if na then (nv, b)
  else if nb then (nv, a)
  else
    let lt := SoftFloat.ltVal f a b
    let gt := SoftFloat.ltVal f b a
    let eq := SoftFloat.eqVal f a b
    let pickA := if isMax then gt || (eq && !nega) else lt || (eq && nega)
    (nv, if pickA then a else b)

def fminmaxop (isMax : Bool) (fmt : FFmt) (a b : BitVec 64) : BitVec 5 × BitVec 64 :=
  match fmt with
  | .d =>
    let (fl, r) := fminmaxN .f64 isMax a.toNat b.toNat
    (.ofNat 5 fl, .ofNat 64 r)
  | .s =>
    let (fl, r) := fminmaxN .f32 isMax (unboxS a).toNat (unboxS b).toNat
    (.ofNat 5 fl, boxS (.ofNat 32 r))

def fcmpop (op : FCmpOp) (fmt : FFmt) (a b : BitVec 64) : BitVec 5 × Bool :=
  match fmt, op with
  | .d, .feq => riscv_f64Eq a b
  | .d, .flt => riscv_f64Lt a b
  | .d, .fle => riscv_f64Le a b
  | .s, .feq => riscv_f32Eq (unboxS a) (unboxS b)
  | .s, .flt => riscv_f32Lt (unboxS a) (unboxS b)
  | .s, .fle => riscv_f32Le (unboxS a) (unboxS b)

/-- The 10-bit `fclass` mask of a raw value in format `f`. -/
def fclassN (f : SoftFloat.Fmt) (a : Nat) : Nat :=
  let s := a.testBit (f.eb + f.mb)
  let ex := (a >>> f.mb) % 2 ^ f.eb
  let frac := a % 2 ^ f.mb
  let bit :=
    if ex == f.expMax then
      if frac == 0 then (if s then 0 else 7)
      else if frac.testBit (f.mb - 1) then 9 else 8
    else if ex == 0 then
      if frac == 0 then (if s then 3 else 4) else (if s then 2 else 5)
    else (if s then 1 else 6)
  2 ^ bit

def fclassop (fmt : FFmt) (a : BitVec 64) : BitVec 64 :=
  match fmt with
  | .d => .ofNat 64 (fclassN .f64 a.toNat)
  | .s => .ofNat 64 (fclassN .f32 (unboxS a).toNat)

def fcvtFFop (dst src : FFmt) (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 64 :=
  match dst, src with
  | .s, .d => liftS (riscv_f64ToF32 rm) a
  | .d, .s => riscv_f32ToF64 rm (unboxS a)
  | .s, .s => (0, a)  -- not decodable
  | .d, .d => (0, a)  -- not decodable

def fcvtToIntop (fmt : FFmt) (signed long : Bool) (rm : BitVec 3) (a : BitVec 64) :
    BitVec 5 × BitVec 64 :=
  let w32 (r : BitVec 5 × BitVec 32) : BitVec 5 × BitVec 64 := (r.1, r.2.signExtend 64)
  match fmt, signed, long with
  | .d, true, false => w32 (riscv_f64ToI32 rm a)
  | .d, false, false => w32 (riscv_f64ToUi32 rm a)
  | .d, true, true => riscv_f64ToI64 rm a
  | .d, false, true => riscv_f64ToUi64 rm a
  | .s, true, false => w32 (riscv_f32ToI32 rm (unboxS a))
  | .s, false, false => w32 (riscv_f32ToUi32 rm (unboxS a))
  | .s, true, true => riscv_f32ToI64 rm (unboxS a)
  | .s, false, true => riscv_f32ToUi64 rm (unboxS a)

def fcvtOfIntop (fmt : FFmt) (signed long : Bool) (rm : BitVec 3) (v : BitVec 64) :
    BitVec 5 × BitVec 64 :=
  let lo := v.extractLsb' 0 32
  match fmt, signed, long with
  | .d, true, false => riscv_i32ToF64 rm lo
  | .d, false, false => riscv_ui32ToF64 rm lo
  | .d, true, true => riscv_i64ToF64 rm v
  | .d, false, true => riscv_ui64ToF64 rm v
  | .s, true, false => liftS (riscv_i32ToF32 rm) lo
  | .s, false, false => liftS (riscv_ui32ToF32 rm) lo
  | .s, true, true => liftS (riscv_i64ToF32 rm) v
  | .s, false, true => liftS (riscv_ui64ToF32 rm) v

/-! ## Execution -/

/-- Resolve a rounding-mode field: `7` means "dynamic" (use `frm`); 5, 6 and an invalid `frm` are
illegal. -/
def State.resolveRm (s : State) (rm : BitVec 3) : Option (BitVec 3) :=
  let r := if rm = 7 then s.frm else rm
  if r.toNat ≤ 4 then some r else none

def State.next (s : State) (len : BitVec 64) : State := { s with pc := s.pc + len }

def loadValue (s : State) (op : LdOp) (a : BitVec 64) : BitVec 64 :=
  match op with
  | .lb => (s.read8 a).signExtend 64
  | .lh => (s.read16 a).signExtend 64
  | .lw => (s.read32 a).signExtend 64
  | .ld => s.read64 a
  | .lbu => (s.read8 a).setWidth 64
  | .lhu => (s.read16 a).setWidth 64
  | .lwu => (s.read32 a).setWidth 64

def storeValue (s : State) (op : StOp) (a v : BitVec 64) : State :=
  match op with
  | .sb => s.write8 a (v.extractLsb' 0 8)
  | .sh => s.write16 a (v.extractLsb' 0 16)
  | .sw => s.write32 a (v.extractLsb' 0 32)
  | .sd => s.write64 a v

def csrRead (s : State) (csr : BitVec 12) : Option (BitVec 64) :=
  match csr.toNat with
  | 0x001 => some (s.fflags.setWidth 64)
  | 0x002 => some (s.frm.setWidth 64)
  | 0x003 => some ((s.frm ++ s.fflags).setWidth 64)
  | _ => none

def csrWrite (s : State) (csr : BitVec 12) (v : BitVec 64) : State :=
  match csr.toNat with
  | 0x001 => { s with fflags := v.extractLsb' 0 5 }
  | 0x002 => { s with frm := v.extractLsb' 0 3 }
  | 0x003 => { s with fflags := v.extractLsb' 0 5, frm := v.extractLsb' 5 3 }
  | _ => s

/-- Write a floating-point result and accrue its flags. -/
def State.fpResult (s : State) (rd : Reg) (r : BitVec 5 × BitVec 64) : State :=
  (s.raise r.1).setF rd r.2

/-- Execute `i`, of byte length `len`, at `s.pc`. -/
def exec (i : Instr) (len : BitVec 64) (s : State) : Result :=
  let pc := s.pc
  match i with
  | .lui rd imm => pure ((s.setX rd (RV64.lui imm)).next len)
  | .auipc rd imm => pure ((s.setX rd (RV64.auipc imm pc)).next len)
  | .jal rd off => pure { s.setX rd (pc + len) with pc := pc + off.signExtend 64 }
  | .jalr rd rs1 imm =>
    let target := (s.getX rs1 + imm.signExtend 64) &&& ~~~1#64
    pure { s.setX rd (pc + len) with pc := target }
  | .branch op rs1 rs2 off =>
    if evalBranch op (s.getX rs1) (s.getX rs2) then pure { s with pc := pc + off.signExtend 64 }
    else pure (s.next len)
  | .load op rd rs1 imm =>
    pure ((s.setX rd (loadValue s op (s.getX rs1 + imm.signExtend 64))).next len)
  | .store op rs1 rs2 imm =>
    pure ((storeValue s op (s.getX rs1 + imm.signExtend 64) (s.getX rs2)).next len)
  | .opImm op rd rs1 imm => pure ((s.setX rd (evalOpImm op imm (s.getX rs1))).next len)
  | .shiftImm op rd rs1 sh => pure ((s.setX rd (evalShift op sh (s.getX rs1))).next len)
  | .shiftImmW op rd rs1 sh => pure ((s.setX rd (evalShiftW op sh (s.getX rs1))).next len)
  | .op op rd rs1 rs2 => pure ((s.setX rd (evalOp op (s.getX rs1) (s.getX rs2))).next len)
  | .unary op rd rs1 => pure ((s.setX rd (evalUnary op (s.getX rs1))).next len)
  | .fence | .fencei => pure (s.next len)
  | .ecall => throw .ecall
  | .ebreak => throw .ebreak
  | .lr wd rd rs1 =>
    let a := s.getX rs1
    match wd with
    | .w => if a.toNat % 4 != 0 then throw .misalignedAtomic else
      pure ({ s.setX rd ((s.read32 a).signExtend 64) with reservation := some a }.next len)
    | .d => if a.toNat % 8 != 0 then throw .misalignedAtomic else
      pure ({ s.setX rd (s.read64 a) with reservation := some a }.next len)
  | .sc wd rd rs1 rs2 =>
    let a := s.getX rs1
    let ok := s.reservation == some a
    let align := match wd with | .w => 4 | .d => 8
    if a.toNat % align != 0 then throw .misalignedAtomic else
    let s' := if ok then
      (match wd with
        | .w => s.write32 a ((s.getX rs2).extractLsb' 0 32)
        | .d => s.write64 a (s.getX rs2))
      else s
    pure ({ s'.setX rd (if ok then 0 else 1) with reservation := none }.next len)
  | .amo op wd rd rs1 rs2 =>
    let a := s.getX rs1
    let v := s.getX rs2
    match wd with
    | .w => if a.toNat % 4 != 0 then throw .misalignedAtomic else
      let m := s.read32 a
      pure (((s.write32 a (evalAmo op 32 m (v.extractLsb' 0 32))).setX rd (m.signExtend 64)).next len)
    | .d => if a.toNat % 8 != 0 then throw .misalignedAtomic else
      let m := s.read64 a
      pure (((s.write64 a (evalAmo op 64 m v)).setX rd m).next len)
  | .csr op imm rd src csr =>
    match csrRead s csr with
    | none => throw .illegal
    | some old =>
      let v : BitVec 64 := if imm then src.setWidth 64 else s.getX src
      let writes := op == .rw || src != 0
      let new := match op with
        | .rw => v
        | .rs => old ||| v
        | .rc => old &&& ~~~v
      let s' := if writes then csrWrite s csr new else s
      pure ((s'.setX rd old).next len)
  | .fload wd rd rs1 imm =>
    let a := s.getX rs1 + imm.signExtend 64
    let v := match wd with
      | .w => boxS (s.read32 a)
      | .d => s.read64 a
    pure ((s.setF rd v).next len)
  | .fstore wd rs1 rs2 imm =>
    let a := s.getX rs1 + imm.signExtend 64
    let v := s.getF rs2
    pure ((match wd with
      | .w => s.write32 a (v.extractLsb' 0 32)
      | .d => s.write64 a v).next len)
  | .fma op fmt rd rs1 rs2 rs3 rm =>
    match s.resolveRm rm with
    | none => throw .illegal
    | some rm => pure ((s.fpResult rd (fmaop op fmt rm (s.getF rs1) (s.getF rs2) (s.getF rs3))).next len)
  | .fbin op fmt rd rs1 rs2 rm =>
    match s.resolveRm rm with
    | none => throw .illegal
    | some rm => pure ((s.fpResult rd (fbinop op fmt rm (s.getF rs1) (s.getF rs2))).next len)
  | .fsqrt fmt rd rs1 rm =>
    match s.resolveRm rm with
    | none => throw .illegal
    | some rm => pure ((s.fpResult rd (fsqrtop fmt rm (s.getF rs1))).next len)
  | .fsgnj op fmt rd rs1 rs2 => pure ((s.setF rd (fsgnjop op fmt (s.getF rs1) (s.getF rs2))).next len)
  | .fminmax isMax fmt rd rs1 rs2 =>
    pure ((s.fpResult rd (fminmaxop isMax fmt (s.getF rs1) (s.getF rs2))).next len)
  | .fcmp op fmt rd rs1 rs2 =>
    let (fl, b) := fcmpop op fmt (s.getF rs1) (s.getF rs2)
    pure (((s.raise fl).setX rd ((BitVec.ofBool b).setWidth 64)).next len)
  | .fclass fmt rd rs1 => pure ((s.setX rd (fclassop fmt (s.getF rs1))).next len)
  | .fcvtFF dst src rd rs1 rm =>
    match s.resolveRm rm with
    | none => throw .illegal
    | some rm => pure ((s.fpResult rd (fcvtFFop dst src rm (s.getF rs1))).next len)
  | .fcvtToInt fmt signed long rd rs1 rm =>
    match s.resolveRm rm with
    | none => throw .illegal
    | some rm =>
      let (fl, v) := fcvtToIntop fmt signed long rm (s.getF rs1)
      pure (((s.raise fl).setX rd v).next len)
  | .fcvtOfInt fmt signed long rd rs1 rm =>
    match s.resolveRm rm with
    | none => throw .illegal
    | some rm => pure ((s.fpResult rd (fcvtOfIntop fmt signed long rm (s.getX rs1))).next len)
  | .fmvToInt fmt rd rs1 =>
    let v := s.getF rs1
    pure ((s.setX rd (match fmt with
      | .d => v
      | .s => (v.extractLsb' 0 32).signExtend 64)).next len)
  | .fmvOfInt fmt rd rs1 =>
    let v := s.getX rs1
    pure ((s.setF rd (match fmt with
      | .d => v
      | .s => boxS (v.extractLsb' 0 32))).next len)

/-- Fetch the instruction at `pc`: either a compressed 16-bit or a 32-bit instruction. -/
def fetch (s : State) : Option (Instr × BitVec 64) :=
  let lo := s.read16 s.pc
  if lo.extractLsb' 0 2 = 3#2 then
    (decode32 (s.read16 (s.pc + 2) ++ lo)).map (·, 4)
  else
    (decode16 lo).map (·, 2)

/-- Execute one instruction. -/
def step (s : State) : Result :=
  match fetch s with
  | none => throw .illegal
  | some (i, len) => exec i len s

/-- Execute up to `n` instructions; returns the final state, the number of instructions executed,
and the exit reason if execution stopped early. -/
def run (n : Nat) (s : State) : State × Nat × Option Exit :=
  go n 0 s
where
  go : Nat → Nat → State → State × Nat × Option Exit
    | 0, k, s => (s, k, none)
    | n + 1, k, s =>
      match step s with
      | .ok s' => go n (k + 1) s'
      | .error e => (s, k, some e)

end RV64.User

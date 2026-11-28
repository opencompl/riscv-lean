import SoftFloat.Core

/-!
Check `SoftFloat.Core` against Berkeley TestFloat.

Usage: `testfloat_gen <args> <function> | lake exe floattest <function> <rm> [exact]`

`<function>` uses TestFloat's names (`f64_add`, `f32_to_i64`, `ui32_to_f16`, `f64_le_quiet`, …),
`<rm>` is the RISC-V rounding-mode number (0–4). Each input line is
`operand... expected flags` in hex. Prints mismatches (at most 20) and a summary line; exits with
status 1 on any mismatch.
-/

open SoftFloat

def hexVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else panic! s!"bad hex digit {c}"

def parseHex (s : String) : Nat := s.foldl (fun n c => 16 * n + hexVal c) 0

def fmtOf : String → Fmt
  | "f16" => .f16
  | "bf16" => .bf16
  | "f32" => .f32
  | "f64" => .f64
  | s => panic! s!"unknown format {s}"

def intOf : String → Bool × Nat
  | "i32" => (true, 32)
  | "ui32" => (false, 32)
  | "i64" => (true, 64)
  | "ui64" => (false, 64)
  | s => panic! s!"unknown integer type {s}"

def isFmt (s : String) : Bool := s ∈ ["f16", "bf16", "f32", "f64"]

def boolNat (r : Nat × Bool) : Nat × Nat := (r.1, if r.2 then 1 else 0)

/-- The operation under test: number of operands and the function computing `(flags, result)`. -/
def opOf (name : String) (rm : RM) (exact : Bool) : Nat × (Array Nat → Nat × Nat) :=
  match name.splitOn "_" with
  | [a, "to", b] =>
    if isFmt a && isFmt b then (1, fun x => convert (fmtOf a) (fmtOf b) rm x[0]!)
    else if isFmt a then
      let (s, w) := intOf b
      (1, fun x => toInt (fmtOf a) s w rm exact x[0]!)
    else
      let (s, w) := intOf a
      (1, fun x => ofInt (fmtOf b) s w rm x[0]!)
  | [f, "add"] => (2, fun x => add (fmtOf f) rm x[0]! x[1]!)
  | [f, "sub"] => (2, fun x => sub (fmtOf f) rm x[0]! x[1]!)
  | [f, "mul"] => (2, fun x => mul (fmtOf f) rm x[0]! x[1]!)
  | [f, "div"] => (2, fun x => div (fmtOf f) rm x[0]! x[1]!)
  | [f, "mulAdd"] => (3, fun x => mulAdd (fmtOf f) rm x[0]! x[1]! x[2]!)
  | [f, "sqrt"] => (1, fun x => sqrt (fmtOf f) rm x[0]!)
  | [f, "roundToInt"] => (1, fun x => roundToInt (fmtOf f) rm exact x[0]!)
  | [f, "eq"] => (2, fun x => boolNat (eq (fmtOf f) x[0]! x[1]!))
  | [f, "lt"] => (2, fun x => boolNat (lt (fmtOf f) x[0]! x[1]!))
  | [f, "le"] => (2, fun x => boolNat (le (fmtOf f) x[0]! x[1]!))
  | [f, "lt", "quiet"] => (2, fun x => boolNat (ltQuiet (fmtOf f) x[0]! x[1]!))
  | [f, "le", "quiet"] => (2, fun x => boolNat (leQuiet (fmtOf f) x[0]! x[1]!))
  | _ => panic! s!"unknown function {name}"

partial def loop (stdin : IO.FS.Stream) (arity : Nat) (op : Array Nat → Nat × Nat)
    (n bad : Nat) : IO (Nat × Nat) := do
  let line ← stdin.getLine
  if line.isEmpty then return (n, bad)
  let ws := (line.trimAscii.toString.splitOn " ").filter (· ≠ "") |>.toArray
  if ws.size != arity + 2 then panic! s!"bad line: {line}"
  let args := ws[:arity].toArray.map parseHex
  let expected := (parseHex ws[arity + 1]!, parseHex ws[arity]!)
  let got := op args
  let bad' := if got == expected then bad else bad + 1
  if got != expected && bad < 20 then
    IO.println s!"MISMATCH {ws[:arity].toArray}: expected result {ws[arity]!} flags \
      {ws[arity + 1]!}, got result {String.ofList (Nat.toDigits 16 got.2)} flags {got.1}"
  loop stdin arity op (n + 1) bad'

def main (args : List String) : IO UInt32 := do
  let (name, rm, exact) := match args with
    | [n, r] => (n, r.toNat!, false)
    | [n, r, "exact"] => (n, r.toNat!, true)
    | _ => panic! "usage: floattest <function> <rm> [exact]"
  let (arity, op) := opOf name (.fromNat rm) exact
  let (n, bad) ← loop (← IO.getStdin) arity op 0 0
  IO.println s!"{name} rm={rm}{if exact then " exact" else ""}: {n} cases, {bad} mismatches"
  return if bad == 0 && n > 0 then 0 else 1

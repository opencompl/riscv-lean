import RISCV.User

/-!
Read instruction words (hex, one per line; 4 digits = compressed, 8 digits = 32-bit) and print, per
line, `1 <instr>` if `RV64.User` decodes it and `0` otherwise. Used by `Test/decode_fuzz.py`.
-/

open RV64.User

def hexVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else panic! s!"bad hex digit {c}"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line := (← stdin.getLine).trimAscii.toString
    if line.isEmpty then break
    let w := line.foldl (fun n c => 16 * n + hexVal c) 0
    let r := if line.length == 4 then decode16 (BitVec.ofNat 16 w) else decode32 (BitVec.ofNat 32 w)
    stdout.putStrLn (match r with | some i => s!"1 {repr i}" | none => "0")

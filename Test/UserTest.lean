import RISCV.User
import Std.Data.HashMap

/-!
Replay a Spike commit trace (written by `Test/spike/difftest.py`) through `RV64.User.step` and check
every commit: the pc, every register / CSR write Spike reports, that no other register changed, and
the stored bytes. Stops at the first mismatch.

Usage: `lake exe usertest <trace>`
-/

open RV64.User

def hexVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else panic! s!"bad hex digit {c}"

def hex (s : String) : Nat := s.foldl (fun n c => 16 * n + hexVal c) 0

def showHex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- What Spike reports for one committed instruction. -/
structure Commit where
  pc : Nat
  insn : Nat
  xw : List (Nat × Nat) := []
  fw : List (Nat × Nat) := []
  fflags : Option Nat := none
  frm : Option Nat := none
  stores : List (Nat × Nat × Nat) := []
  deriving Inhabited

partial def parseWrites (c : Commit) : List String → Commit
  | "x" :: r :: v :: rest => parseWrites { c with xw := (r.toNat!, hex v) :: c.xw } rest
  | "f" :: r :: v :: rest => parseWrites { c with fw := (r.toNat!, hex v) :: c.fw } rest
  | "fflags" :: v :: rest => parseWrites { c with fflags := some (hex v) } rest
  | "frm" :: v :: rest => parseWrites { c with frm := some (hex v) } rest
  | "fcsr" :: v :: rest =>
    parseWrites { c with fflags := some (hex v % 32), frm := some (hex v / 32 % 8) } rest
  | "st" :: a :: n :: v :: rest =>
    parseWrites { c with stores := (hex a, n.toNat!, hex v) :: c.stores } rest
  | [] => c
  | ws => panic! s!"cannot parse writes {ws}"

def readN (s : State) (a : BitVec 64) : Nat → Nat
  | 1 => (s.read8 a).toNat
  | 2 => (s.read16 a).toNat
  | 4 => (s.read32 a).toNat
  | 8 => (s.read64 a).toNat
  | n => panic! s!"bad store size {n}"

/-- Compare one step; returns an error message on mismatch. -/
def check (s s' : State) (c : Commit) : Option String := Id.run do
  for r in [1:32] do
    let rb := BitVec.ofNat 5 r
    let expected := match c.xw.find? (·.1 == r) with
      | some (_, v) => v
      | none => (s.getX rb).toNat
    if (s'.getX rb).toNat != expected then
      return some s!"x{r}: spike {showHex expected}, model {showHex (s'.getX rb).toNat}"
  for r in [0:32] do
    let rb := BitVec.ofNat 5 r
    let expected := match c.fw.find? (·.1 == r) with
      | some (_, v) => v
      | none => (s.getF rb).toNat
    if (s'.getF rb).toNat != expected then
      return some s!"f{r}: spike {showHex expected}, model {showHex (s'.getF rb).toNat}"
  let ef := c.fflags.getD s.fflags.toNat
  if s'.fflags.toNat != ef then
    return some s!"fflags: spike {showHex ef}, model {showHex s'.fflags.toNat}"
  let em := c.frm.getD s.frm.toNat
  if s'.frm.toNat != em then
    return some s!"frm: spike {showHex em}, model {showHex s'.frm.toNat}"
  for (a, n, v) in c.stores do
    let got := readN s' (BitVec.ofNat 64 a) n
    if got != v then
      return some s!"store at {showHex a} ({n} bytes): spike {showHex v}, model {showHex got}"
  return none

def main (args : List String) : IO UInt32 := do
  let path := match args with
    | [p] => p
    | _ => panic! "usage: usertest <trace>"
  let lines ← IO.FS.lines path
  let mut memMap : Std.HashMap (BitVec 64) (BitVec 8) := {}
  let mut xs : Array Nat := .replicate 32 0
  let mut fs : Array Nat := .replicate 32 0
  let mut fflags := 0
  let mut frm := 0
  let mut start := 0
  let mut stop : Option Nat := none
  let mut commits : Array Commit := #[]
  for line in lines do
    match (line.splitOn " ").filter (· ≠ "") with
    | ["mem", a, bytes] =>
      let base := hex a
      let cs := bytes.toList.toArray
      for k in [0:cs.size / 2] do
        memMap := memMap.insert (BitVec.ofNat 64 (base + k))
          (BitVec.ofNat 8 (16 * hexVal cs[2 * k]! + hexVal cs[2 * k + 1]!))
    | ["x", r, v] => xs := xs.set! r.toNat! (hex v)
    | ["f", r, v] => fs := fs.set! r.toNat! (hex v)
    | ["fcsr", fl, rm] => fflags := hex fl; frm := hex rm
    | ["start", a] => start := hex a
    | ["end", a] => stop := some (hex a)
    | "commit" :: pc :: insn :: ws => commits := commits.push (parseWrites { pc := hex pc, insn := hex insn } ws)
    | ws => panic! s!"bad trace line {ws}"
  let mem := memMap
  let mut s : State := State.init (BitVec.ofNat 64 start) (fun a => mem.getD a 0)
  for r in [1:32] do s := s.setX (BitVec.ofNat 5 r) (BitVec.ofNat 64 xs[r]!)
  for r in [0:32] do s := s.setF (BitVec.ofNat 5 r) (BitVec.ofNat 64 fs[r]!)
  s := { s with fflags := BitVec.ofNat 5 fflags, frm := BitVec.ofNat 3 frm }
  let mut k := 0
  for c in commits do
    let where_ := s!"commit {k} pc {showHex c.pc} insn {showHex c.insn}"
    if s.pc.toNat != c.pc then
      IO.println s!"MISMATCH {where_}: model pc {showHex s.pc.toNat}"
      return 1
    let instr := (fetch s).map (·.1)
    match step s with
    | .error e =>
      IO.println s!"MISMATCH {where_}: model stopped with {repr e} ({repr instr})"
      return 1
    | .ok s' =>
      if let some msg := check s s' c then
        IO.println s!"MISMATCH {where_} {repr instr}: {msg}"
        return 1
      s := s'
    k := k + 1
  if let some e := stop then
    if s.pc.toNat != e then
      IO.println s!"MISMATCH at end: model pc {showHex s.pc.toNat}, expected {showHex e}"
      return 1
  IO.println s!"{commits.size} commits match"
  return 0

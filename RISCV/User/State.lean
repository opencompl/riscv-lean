/-!
# Machine state of the user-mode RV64 model

A single hart running in user mode with a flat physical address space: the integer and
floating-point register files, the program counter, `fcsr` (split into `fflags` and `frm`),
byte-addressed memory and the LR/SC reservation.

Memory is a total function from addresses to bytes. Misaligned accesses are allowed (as user-mode
Linux provides them); every access is byte-wise little endian.
-/

namespace RV64.User

structure State where
  pc : BitVec 64
  /-- Integer registers; index 0 is never written, and `getX` reads it as zero. -/
  x : Vector (BitVec 64) 32
  /-- Floating-point registers, 64 bits each; single-precision values are NaN-boxed. -/
  f : Vector (BitVec 64) 32
  fflags : BitVec 5
  frm : BitVec 3
  mem : BitVec 64 → BitVec 8
  /-- Address of the active load reservation (set by `lr`, consumed by `sc`). -/
  reservation : Option (BitVec 64)

namespace State

/-- All-zero registers, `fcsr = 0`, empty memory. -/
def init (pc : BitVec 64) (mem : BitVec 64 → BitVec 8) : State :=
  ⟨pc, .replicate 32 0, .replicate 32 0, 0, 0, mem, none⟩

variable (s : State)

def getX (r : BitVec 5) : BitVec 64 :=
  if r = 0 then 0 else s.x[r.toNat]'(r.isLt)

def setX (r : BitVec 5) (v : BitVec 64) : State :=
  if r = 0 then s else { s with x := s.x.set r.toNat v r.isLt }

def getF (r : BitVec 5) : BitVec 64 := s.f[r.toNat]'(r.isLt)

def setF (r : BitVec 5) (v : BitVec 64) : State := { s with f := s.f.set r.toNat v r.isLt }

/-- Accrue floating-point exception flags. -/
def raise (flags : BitVec 5) : State := { s with fflags := s.fflags ||| flags }

def read8 (a : BitVec 64) : BitVec 8 := s.mem a
def read16 (a : BitVec 64) : BitVec 16 := s.read8 (a + 1) ++ s.read8 a
def read32 (a : BitVec 64) : BitVec 32 := s.read16 (a + 2) ++ s.read16 a
def read64 (a : BitVec 64) : BitVec 64 := s.read32 (a + 4) ++ s.read32 a

def write8 (a : BitVec 64) (v : BitVec 8) : State :=
  { s with mem := fun b => if b = a then v else s.mem b }
def write16 (a : BitVec 64) (v : BitVec 16) : State :=
  (s.write8 a (v.extractLsb' 0 8)).write8 (a + 1) (v.extractLsb' 8 8)
def write32 (a : BitVec 64) (v : BitVec 32) : State :=
  (s.write16 a (v.extractLsb' 0 16)).write16 (a + 2) (v.extractLsb' 16 16)
def write64 (a : BitVec 64) (v : BitVec 64) : State :=
  (s.write32 a (v.extractLsb' 0 32)).write32 (a + 4) (v.extractLsb' 32 32)

end State

end RV64.User

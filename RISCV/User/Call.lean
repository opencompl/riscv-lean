import RISCV.User.Exec

/-!
# Calling a function in the user-mode model

Definitions for stating that compiled functions behave the same under the RISC-V calling
convention (psABI): load a function's code, enter it with a return address in `ra`, run until it
returns, and compare what a caller can observe.
-/

namespace RV64.User

/-- Memory `m` with the bytes `code` placed at `base`. -/
def loadCode (base : BitVec 64) (code : List (BitVec 8)) (m : BitVec 64 → BitVec 8) :
    BitVec 64 → BitVec 8 :=
  fun a => if h : (a - base).toNat < code.length then code[(a - base).toNat] else m a

/-- The state right after a caller executed `call base` with return address `ra`: the function's
code is in memory at `base`, `ra` holds the return address, everything else is arbitrary. -/
def State.callAt (s : State) (base : BitVec 64) (code : List (BitVec 8)) (ra : BitVec 64) :
    State :=
  { s.setX 1 ra with pc := base, mem := loadCode base code s.mem }

/-- Execute until `pc = target`, for at most `fuel` steps. `none` if execution stops (ecall,
illegal instruction, …) or the fuel runs out first. -/
def runUntil (target : BitVec 64) : Nat → State → Option State
  | 0, _ => none
  | n + 1, s =>
    if s.pc = target then some s
    else match step s with
      | .ok s' => runUntil target n s'
      | .error _ => none

/-- Registers a function must preserve under the psABI: `sp`, `s0`–`s11`. -/
def calleeSaved : List (BitVec 5) := [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- What the caller of `long f(...)` can observe after the return: the return value `a0`, the
callee-saved registers, and memory outside the code region `[base, base + len)`. -/
def SameObservable (base : BitVec 64) (len : Nat) (t t' : State) : Prop :=
  t.getX 10 = t'.getX 10 ∧
  (∀ r ∈ calleeSaved, t.getX r = t'.getX r) ∧
  (∀ a, len ≤ (a - base).toNat → t.mem a = t'.mem a)

/-! ## Register lemmas -/

@[simp] theorem State.getX_zero (s : State) : s.getX 0 = 0 := by simp [State.getX]
@[simp] theorem State.getX_zero' (s : State) : s.getX 0#5 = 0 := State.getX_zero s

theorem State.getX_setX (s : State) (r r' : BitVec 5) (v : BitVec 64) :
    (s.setX r v).getX r' = if r' = 0 then 0 else if r' = r then v else s.getX r' := by
  unfold State.setX State.getX
  by_cases h1 : r' = 0
  · simp_all
  · by_cases h2 : r = 0
    · simp_all
    · by_cases h3 : r' = r
      · subst h3; simp_all
      · have : r.toNat ≠ r'.toNat := fun e => h3 (BitVec.eq_of_toNat_eq e).symm
        simp_all [Vector.getElem_set_ne _ _ this]

@[simp] theorem State.getX_setX_self (s : State) (r : BitVec 5) (v : BitVec 64) (h : r ≠ 0) :
    (s.setX r v).getX r = v := by rw [State.getX_setX]; simp_all

@[simp] theorem State.getX_setX_ne (s : State) (r r' : BitVec 5) (v : BitVec 64) (h : r' ≠ r) :
    (s.setX r v).getX r' = s.getX r' := by
  rw [State.getX_setX]; by_cases h1 : r' = 0 <;> simp_all [State.getX]

@[simp] theorem State.setX_pc (s : State) (r : BitVec 5) (v : BitVec 64) :
    (s.setX r v).pc = s.pc := by unfold State.setX; split <;> rfl

@[simp] theorem State.setX_mem (s : State) (r : BitVec 5) (v : BitVec 64) :
    (s.setX r v).mem = s.mem := by unfold State.setX; split <;> rfl

@[simp] theorem State.getX_pc (s : State) (pc : BitVec 64) (r : BitVec 5) :
    ({ s with pc := pc } : State).getX r = s.getX r := rfl

/-- Reading a register of a state literal that copies its register file from `t`. -/
@[simp] theorem State.getX_mk_x (t : State) (pc : BitVec 64) (f : Vector (BitVec 64) 32)
    (fl : BitVec 5) (rm : BitVec 3) (m : BitVec 64 → BitVec 8) (res : Option (BitVec 64))
    (r : BitVec 5) :
    ({ pc := pc, x := t.x, f := f, fflags := fl, frm := rm, mem := m, reservation := res } :
      State).getX r = t.getX r := rfl

@[simp] theorem State.next_pc (s : State) (len : BitVec 64) : (s.next len).pc = s.pc + len := rfl
@[simp] theorem State.next_mem (s : State) (len : BitVec 64) : (s.next len).mem = s.mem := rfl
@[simp] theorem State.getX_next (s : State) (len : BitVec 64) (r : BitVec 5) :
    (s.next len).getX r = s.getX r := rfl

@[simp] theorem State.callAt_pc (s : State) (base ra : BitVec 64) (code : List (BitVec 8)) :
    (s.callAt base code ra).pc = base := rfl
@[simp] theorem State.callAt_mem (s : State) (base ra : BitVec 64) (code : List (BitVec 8)) :
    (s.callAt base code ra).mem = loadCode base code s.mem := rfl
theorem State.getX_callAt (s : State) (base ra : BitVec 64) (code : List (BitVec 8)) (r : BitVec 5) :
    (s.callAt base code ra).getX r = (s.setX 1 ra).getX r := rfl

/-! ## Stepping lemmas -/

theorem step_of_fetch {s : State} {i : Instr} {len : BitVec 64} (h : fetch s = some (i, len)) :
    step s = exec i len s := by simp [step, h]

theorem runUntil_stop {target : BitVec 64} {n : Nat} {s : State} (h : s.pc = target) :
    runUntil target (n + 1) s = some s := by simp [runUntil, h]

theorem runUntil_step {target : BitVec 64} {n : Nat} {s s' : State} (h : s.pc ≠ target)
    (hs : step s = .ok s') : runUntil target (n + 1) s = runUntil target n s' := by
  simp [runUntil, h, hs]

/-- More fuel does not change a result. -/
theorem runUntil_mono {target : BitVec 64} {n k : Nat} {s t : State}
    (h : runUntil target n s = some t) : runUntil target (n + k) s = some t := by
  induction n generalizing s with
  | zero => simp [runUntil] at h
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega]
    unfold runUntil at h ⊢
    by_cases hp : s.pc = target
    · simp_all
    · simp only [hp, if_false] at h ⊢
      cases hs : step s with
      | error e => simp [hs] at h
      | ok s' => simp only [hs] at h ⊢; exact ih h

end RV64.User

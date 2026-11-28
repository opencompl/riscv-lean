import RISCV.User.Call
import Std.Tactic.BVDecide

/-!
# Two compilations of one C function behave the same

`Examples/MaxAdd/f.c`:

```c
long f(long x, long y) {
  long m = x > y ? x : y;
  return m + y * 8;
}
```

compiled with `clang -O2 -mno-relax --target=riscv64-unknown-elf` (clang 23) for two targets:

| `-march=rv64gc` (`codeGC`) | `-march=rv64gc_zba_zbb` (`codeZB`) |
|----------------------------|------------------------------------|
| `blt a1, a0, +6`           | `max a0, a0, a1`                   |
| `c.mv a0, a1`              | `sh3add a0, a1, a0`                |
| `c.slli a1, 3`             | `c.jr ra`                          |
| `c.add a0, a1`             |                                    |
| `c.jr ra`                  |                                    |

The two machine-code sequences are different (one branches, the other uses `max`; the first one
clobbers `a1`, which the calling convention allows), but a caller cannot tell them apart:
`equiv` below.
-/

namespace Examples.MaxAdd

open RV64.User

/-- Machine code of `f` for `rv64gc` (bytes of `.text` of `f_gc.o`). -/
def codeGC : List (BitVec 8) :=
  [0x63, 0xc3, 0xa5, 0x00, 0x2e, 0x85, 0x8e, 0x05, 0x2e, 0x95, 0x82, 0x80]

/-- Machine code of `f` for `rv64gc_zba_zbb` (bytes of `.text` of `f_zb.o`). -/
def codeZB : List (BitVec 8) :=
  [0x33, 0x65, 0xb5, 0x0a, 0x33, 0xe5, 0xa5, 0x20, 0x82, 0x80]

/-- Where the function is loaded. -/
def base : BitVec 64 := 0x10000

/-- The C function on 64-bit values. Signed overflow is undefined in C; the compiled code wraps,
and so does this specification. -/
def spec (x y : BitVec 64) : BitVec 64 := (if y.slt x then x else y) + y * 8

/-- A caller's return address: 2-byte aligned (as every code address with the C extension) and
outside the function's code. -/
def ValidRa (ra : BitVec 64) : Prop := ra &&& 1 = 0 ∧ 12 ≤ (ra - base).toNat

/-! ## Fetching the instructions -/

theorem fetchZB0 (t : State) (m) (hm : t.mem = loadCode base codeZB m) (hp : t.pc = base) :
    fetch t = some (.op .max 10 10 11, 4) := by
  simp [fetch, State.read16, State.read8, hm, hp, loadCode, codeZB, base]; decide
theorem fetchZB4 (t : State) (m) (hm : t.mem = loadCode base codeZB m) (hp : t.pc = base + 4) :
    fetch t = some (.op .sh3add 10 11 10, 4) := by
  simp [fetch, State.read16, State.read8, hm, hp, loadCode, codeZB, base]; decide
theorem fetchZB8 (t : State) (m) (hm : t.mem = loadCode base codeZB m) (hp : t.pc = base + 8) :
    fetch t = some (.jalr 0 1 0, 2) := by
  simp [fetch, State.read16, State.read8, hm, hp, loadCode, codeZB, base]; decide

/-- The Zba/Zbb compilation returns `spec x y`, preserves the callee-saved registers and does
not write memory. -/
theorem zb_correct (s : State) (ra : BitVec 64) (hra : ValidRa ra) :
    ∃ t, runUntil ra 6 (s.callAt base codeZB ra) = some t ∧
      t.getX 10 = spec (s.getX 10) (s.getX 11) ∧
      (∀ r ∈ calleeSaved, t.getX r = s.getX r) ∧ t.mem = loadCode base codeZB s.mem := by
  obtain ⟨h1, h2⟩ := hra
  have n0 : base ≠ ra := by intro h; subst h; simp at h2
  have n4 : base + 4 ≠ ra := by intro h; subst h; simp [base] at h2
  have n8 : base + 8 ≠ ra := by intro h; subst h; simp [base] at h2
  generalize hs0 : s.callAt base codeZB ra = s0
  have m0 : s0.mem = loadCode base codeZB s.mem := by rw [← hs0]; rfl
  have p0 : s0.pc = base := by rw [← hs0]; rfl
  rw [runUntil_step (p0 ▸ n0) (step_of_fetch (fetchZB0 s0 _ m0 p0))]
  generalize hs1 : (s0.setX 10 (evalOp .max (s0.getX 10) (s0.getX 11))).next 4 = s1
  have m1 : s1.mem = loadCode base codeZB s.mem := by rw [← hs1]; simp [m0]
  have p1 : s1.pc = base + 4 := by rw [← hs1]; simp [p0]
  rw [runUntil_step (p1 ▸ n4) (step_of_fetch (fetchZB4 s1 _ m1 p1))]
  generalize hs2 : (s1.setX 10 (evalOp .sh3add (s1.getX 11) (s1.getX 10))).next 4 = s2
  have m2 : s2.mem = loadCode base codeZB s.mem := by rw [← hs2]; simp [m1]
  have p2 : s2.pc = base + 8 := by rw [← hs2]; simp [p1]; bv_decide
  rw [runUntil_step (p2 ▸ n8) (step_of_fetch (fetchZB8 s2 _ m2 p2))]
  refine ⟨_, runUntil_stop ?_, ?_, ?_, ?_⟩ <;> subst hs2 hs1 hs0
  · simp [State.getX_callAt]; bv_decide
  · simp [State.getX_callAt, evalOp, spec, RV64.max, RV64.sh3add]
    bv_decide
  · intro r hr
    simp [calleeSaved] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [State.getX_callAt]
  · simp

section
variable (t : State) (m : BitVec 64 → BitVec 8) (hm : t.mem = loadCode base codeGC m)
include hm
theorem fetchGC0 (hp : t.pc = base) : fetch t = some (.branch .blt 11 10 6, 4) := by
  simp [fetch, State.read16, State.read8, hm, hp, loadCode, codeGC, base]; decide
theorem fetchGC4 (hp : t.pc = base + 4) : fetch t = some (.op .add 10 0 11, 2) := by
  simp [fetch, State.read16, State.read8, hm, hp, loadCode, codeGC, base]; decide
theorem fetchGC6 (hp : t.pc = base + 6) : fetch t = some (.shiftImm .slli 11 11 3, 2) := by
  simp [fetch, State.read16, State.read8, hm, hp, loadCode, codeGC, base]; decide
theorem fetchGC8 (hp : t.pc = base + 8) : fetch t = some (.op .add 10 10 11, 2) := by
  simp [fetch, State.read16, State.read8, hm, hp, loadCode, codeGC, base]; decide
theorem fetchGC10 (hp : t.pc = base + 10) : fetch t = some (.jalr 0 1 0, 2) := by
  simp [fetch, State.read16, State.read8, hm, hp, loadCode, codeGC, base]; decide
end

/-- The plain RV64GC compilation (with a branch) returns `spec x y`, preserves the
callee-saved registers and does not write memory. -/
theorem gc_correct (s : State) (ra : BitVec 64) (hra : ValidRa ra) :
    ∃ t, runUntil ra 6 (s.callAt base codeGC ra) = some t ∧
      t.getX 10 = spec (s.getX 10) (s.getX 11) ∧
      (∀ r ∈ calleeSaved, t.getX r = s.getX r) ∧ t.mem = loadCode base codeGC s.mem := by
  obtain ⟨h1, h2⟩ := hra
  have ne : ∀ k : BitVec 64, k.toNat < 12 → base + k ≠ ra := by
    intro k hk h; subst h; simp [base] at h2; omega
  have n0 : base ≠ ra := by simpa using ne 0 (by decide)
  generalize hs0 : s.callAt base codeGC ra = s0
  have m0 : s0.mem = loadCode base codeGC s.mem := by rw [← hs0]; rfl
  have p0 : s0.pc = base := by rw [← hs0]; rfl
  -- the tail shared by both paths: slli a1, a1, 3; add a0, a0, a1; jr ra
  have tail : ∀ u : State, u.mem = loadCode base codeGC s.mem → u.pc = base + 6 →
      u.getX 1 = ra → (∀ r ∈ calleeSaved, u.getX r = s.getX r) →
      ∃ t, runUntil ra 4 u = some t ∧ t.getX 10 = u.getX 10 + u.getX 11 <<< 3 ∧
        (∀ r ∈ calleeSaved, t.getX r = s.getX r) ∧ t.mem = loadCode base codeGC s.mem := by
    intro u mu pu hra' hcs
    rw [runUntil_step (pu ▸ ne 6 (by decide)) (step_of_fetch (fetchGC6 u _ mu pu))]
    generalize hu1 : (u.setX 11 (evalShift .slli 3 (u.getX 11))).next 2 = u1
    have m1 : u1.mem = loadCode base codeGC s.mem := by rw [← hu1]; simp [mu]
    have p1 : u1.pc = base + 8 := by rw [← hu1]; simp [pu]; bv_decide
    rw [runUntil_step (p1 ▸ ne 8 (by decide)) (step_of_fetch (fetchGC8 u1 _ m1 p1))]
    generalize hu2 : (u1.setX 10 (evalOp .add (u1.getX 10) (u1.getX 11))).next 2 = u2
    have m2 : u2.mem = loadCode base codeGC s.mem := by rw [← hu2]; simp [m1]
    have p2 : u2.pc = base + 10 := by rw [← hu2]; simp [p1]; bv_decide
    rw [runUntil_step (p2 ▸ ne 10 (by decide)) (step_of_fetch (fetchGC10 u2 _ m2 p2))]
    refine ⟨_, runUntil_stop ?_, ?_, ?_, ?_⟩ <;> subst hu2 hu1
    · simp <;> bv_decide
    · simp [evalOp, evalShift, RV64.add, RV64.slli] <;> bv_decide
    · intro r hr
      have := hcs r hr
      simp [calleeSaved] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all
    · simp [mu]
  have hcs0 : ∀ r ∈ calleeSaved, s0.getX r = s.getX r := by
    intro r hr; subst hs0; simp [calleeSaved] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [State.getX_callAt]
  have ra0 : s0.getX 1#5 = ra := by subst hs0; simp [State.getX_callAt]
  have x0 : s0.getX 10#5 = s.getX 10#5 ∧ s0.getX 11#5 = s.getX 11#5 := by
    subst hs0; simp [State.getX_callAt]
  by_cases hc : evalBranch .blt (s0.getX 11#5) (s0.getX 10#5) = true
  · -- y < x: branch taken to base + 6 with a0 = x
    have e0 : step s0 = .ok { s0 with pc := s0.pc + (6 : BitVec 13).signExtend 64 } := by
      rw [step_of_fetch (fetchGC0 s0 _ m0 p0)]; simp [exec, hc]; rfl
    rw [runUntil_step (p0 ▸ n0) e0]
    obtain ⟨t, ht, hv, hcs, hm⟩ :=
      tail { s0 with pc := s0.pc + (6 : BitVec 13).signExtend 64 } m0 (by simp [p0]) ra0 hcs0
    refine ⟨t, runUntil_mono (k := 1) ht, ?_, hcs, hm⟩
    rw [hv]
    simp only [State.getX_pc]
    simp only [evalBranch, x0.1, x0.2] at hc
    simp [spec, hc, x0.1, x0.2] <;> bv_decide
  · -- otherwise: c.mv a0, a1, then the tail
    have e0 : step s0 = .ok (s0.next 4) := by
      rw [step_of_fetch (fetchGC0 s0 _ m0 p0)]; simp [exec, hc]; rfl
    rw [runUntil_step (p0 ▸ n0) e0]
    have m1 : (s0.next 4).mem = loadCode base codeGC s.mem := by simp [m0]
    have p1 : (s0.next 4).pc = base + 4 := by simp [p0]
    rw [runUntil_step (p1 ▸ ne 4 (by decide)) (step_of_fetch (fetchGC4 _ _ m1 p1))]
    obtain ⟨t, ht, hv, hcs, hm⟩ := tail (((s0.next 4).setX 10 (evalOp .add ((s0.next 4).getX 0) ((s0.next 4).getX 11))).next 2)
      (by simp [m0]) (by simp [p0]; bv_decide) (by simp [ra0]) (by
        intro r hr; rw [← hcs0 r hr]; simp [calleeSaved] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    refine ⟨t, ht, ?_, hcs, hm⟩
    rw [hv]
    simp only [evalBranch, x0.1, x0.2] at hc
    simp [evalOp, RV64.add, spec, x0.2, hc] <;> bv_decide

/-! ## The equivalence -/

/-- **Equivalence.** Started from the same arbitrary state `s` (registers, memory, flags), with
either compilation of `f` loaded at `base` and called with return address `ra`, both return to `ra`
within 6 instructions, and the caller observes the same return value, callee-saved registers and
memory outside the code. -/
theorem equiv (s : State) (ra : BitVec 64) (hra : ValidRa ra) :
    ∃ tGC tZB,
      runUntil ra 6 (s.callAt base codeGC ra) = some tGC ∧
      runUntil ra 6 (s.callAt base codeZB ra) = some tZB ∧
      SameObservable base 12 tGC tZB := by
  obtain ⟨tA, hA, vA, cA, mA⟩ := gc_correct s ra hra
  obtain ⟨tB, hB, vB, cB, mB⟩ := zb_correct s ra hra
  refine ⟨tA, tB, hA, hB, vA.trans vB.symm, fun r hr => (cA r hr).trans (cB r hr).symm, ?_⟩
  intro a ha
  rw [mA, mB]
  have hA' : ¬ (a - base).toNat < codeGC.length := by rw [show codeGC.length = 12 from rfl]; omega
  have hB' : ¬ (a - base).toNat < codeZB.length := by rw [show codeZB.length = 10 from rfl]; omega
  simp only [loadCode, dif_neg hA', dif_neg hB']

end Examples.MaxAdd

import SoftFloat.Core

/-!
# Drop-in definitions for the floating-point axioms of the Sail RISC-V model

`sail-riscv-lean` declares its floating-point primitives (`riscv_f64Add`, …) as `axiom`s in
`LeanRV64D/RiscvExtras.lean`, because the C emulator implements them with Berkeley SoftFloat.
This file gives each of them a computable definition with exactly the same name and type, built on
`SoftFloat.Core`. The behaviour matches the C glue in `sail-riscv/c_emulator/riscv_softfloat.cpp`
(SoftFloat with `SPECIALIZE_TYPE=RISCV`, conversions to integers with `exact = true`).

-/

namespace SoftFloat.Sail

open SoftFloat

@[inline] private def rmOf (rm : BitVec 3) : RM := .fromNat rm.toNat

@[inline] private def pack (w : Nat) (r : Nat × Nat) : BitVec 5 × BitVec w :=
  (BitVec.ofNat 5 r.1, BitVec.ofNat w r.2)

@[inline] private def packB (r : Nat × Bool) : BitVec 5 × Bool :=
  (BitVec.ofNat 5 r.1, r.2)


def riscv_f16Add (rm : BitVec 3) (a b : BitVec 16) : BitVec 5 × BitVec 16 :=
  pack 16 (add .f16 (rmOf rm) a.toNat b.toNat)

def riscv_f16Sub (rm : BitVec 3) (a b : BitVec 16) : BitVec 5 × BitVec 16 :=
  pack 16 (sub .f16 (rmOf rm) a.toNat b.toNat)

def riscv_f16Mul (rm : BitVec 3) (a b : BitVec 16) : BitVec 5 × BitVec 16 :=
  pack 16 (mul .f16 (rmOf rm) a.toNat b.toNat)

def riscv_f16Div (rm : BitVec 3) (a b : BitVec 16) : BitVec 5 × BitVec 16 :=
  pack 16 (div .f16 (rmOf rm) a.toNat b.toNat)

def riscv_f32Add (rm : BitVec 3) (a b : BitVec 32) : BitVec 5 × BitVec 32 :=
  pack 32 (add .f32 (rmOf rm) a.toNat b.toNat)

def riscv_f32Sub (rm : BitVec 3) (a b : BitVec 32) : BitVec 5 × BitVec 32 :=
  pack 32 (sub .f32 (rmOf rm) a.toNat b.toNat)

def riscv_f32Mul (rm : BitVec 3) (a b : BitVec 32) : BitVec 5 × BitVec 32 :=
  pack 32 (mul .f32 (rmOf rm) a.toNat b.toNat)

def riscv_f32Div (rm : BitVec 3) (a b : BitVec 32) : BitVec 5 × BitVec 32 :=
  pack 32 (div .f32 (rmOf rm) a.toNat b.toNat)

def riscv_f64Add (rm : BitVec 3) (a b : BitVec 64) : BitVec 5 × BitVec 64 :=
  pack 64 (add .f64 (rmOf rm) a.toNat b.toNat)

def riscv_f64Sub (rm : BitVec 3) (a b : BitVec 64) : BitVec 5 × BitVec 64 :=
  pack 64 (sub .f64 (rmOf rm) a.toNat b.toNat)

def riscv_f64Mul (rm : BitVec 3) (a b : BitVec 64) : BitVec 5 × BitVec 64 :=
  pack 64 (mul .f64 (rmOf rm) a.toNat b.toNat)

def riscv_f64Div (rm : BitVec 3) (a b : BitVec 64) : BitVec 5 × BitVec 64 :=
  pack 64 (div .f64 (rmOf rm) a.toNat b.toNat)

def riscv_f16MulAdd (rm : BitVec 3) (a b c : BitVec 16) : BitVec 5 × BitVec 16 :=
  pack 16 (mulAdd .f16 (rmOf rm) a.toNat b.toNat c.toNat)

def riscv_f32MulAdd (rm : BitVec 3) (a b c : BitVec 32) : BitVec 5 × BitVec 32 :=
  pack 32 (mulAdd .f32 (rmOf rm) a.toNat b.toNat c.toNat)

def riscv_f64MulAdd (rm : BitVec 3) (a b c : BitVec 64) : BitVec 5 × BitVec 64 :=
  pack 64 (mulAdd .f64 (rmOf rm) a.toNat b.toNat c.toNat)

def riscv_f16Sqrt (rm : BitVec 3) (a : BitVec 16) : BitVec 5 × BitVec 16 :=
  pack 16 (sqrt .f16 (rmOf rm) a.toNat)

def riscv_f32Sqrt (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 32 :=
  pack 32 (sqrt .f32 (rmOf rm) a.toNat)

def riscv_f64Sqrt (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 64 :=
  pack 64 (sqrt .f64 (rmOf rm) a.toNat)

def riscv_f16ToI32 (rm : BitVec 3) (a : BitVec 16) : BitVec 5 × BitVec 32 :=
  pack 32 (toInt .f16 true 32 (rmOf rm) true a.toNat)

def riscv_i32ToF16 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 16 :=
  pack 16 (ofInt .f16 true 32 (rmOf rm) a.toNat)

def riscv_f16ToUi32 (rm : BitVec 3) (a : BitVec 16) : BitVec 5 × BitVec 32 :=
  pack 32 (toInt .f16 false 32 (rmOf rm) true a.toNat)

def riscv_ui32ToF16 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 16 :=
  pack 16 (ofInt .f16 false 32 (rmOf rm) a.toNat)

def riscv_f16ToI64 (rm : BitVec 3) (a : BitVec 16) : BitVec 5 × BitVec 64 :=
  pack 64 (toInt .f16 true 64 (rmOf rm) true a.toNat)

def riscv_i64ToF16 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 16 :=
  pack 16 (ofInt .f16 true 64 (rmOf rm) a.toNat)

def riscv_f16ToUi64 (rm : BitVec 3) (a : BitVec 16) : BitVec 5 × BitVec 64 :=
  pack 64 (toInt .f16 false 64 (rmOf rm) true a.toNat)

def riscv_ui64ToF16 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 16 :=
  pack 16 (ofInt .f16 false 64 (rmOf rm) a.toNat)

def riscv_f32ToI32 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 32 :=
  pack 32 (toInt .f32 true 32 (rmOf rm) true a.toNat)

def riscv_i32ToF32 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 32 :=
  pack 32 (ofInt .f32 true 32 (rmOf rm) a.toNat)

def riscv_f32ToUi32 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 32 :=
  pack 32 (toInt .f32 false 32 (rmOf rm) true a.toNat)

def riscv_ui32ToF32 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 32 :=
  pack 32 (ofInt .f32 false 32 (rmOf rm) a.toNat)

def riscv_f32ToI64 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 64 :=
  pack 64 (toInt .f32 true 64 (rmOf rm) true a.toNat)

def riscv_i64ToF32 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 32 :=
  pack 32 (ofInt .f32 true 64 (rmOf rm) a.toNat)

def riscv_f32ToUi64 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 64 :=
  pack 64 (toInt .f32 false 64 (rmOf rm) true a.toNat)

def riscv_ui64ToF32 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 32 :=
  pack 32 (ofInt .f32 false 64 (rmOf rm) a.toNat)

def riscv_f64ToI32 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 32 :=
  pack 32 (toInt .f64 true 32 (rmOf rm) true a.toNat)

def riscv_i32ToF64 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 64 :=
  pack 64 (ofInt .f64 true 32 (rmOf rm) a.toNat)

def riscv_f64ToUi32 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 32 :=
  pack 32 (toInt .f64 false 32 (rmOf rm) true a.toNat)

def riscv_ui32ToF64 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 64 :=
  pack 64 (ofInt .f64 false 32 (rmOf rm) a.toNat)

def riscv_f64ToI64 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 64 :=
  pack 64 (toInt .f64 true 64 (rmOf rm) true a.toNat)

def riscv_i64ToF64 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 64 :=
  pack 64 (ofInt .f64 true 64 (rmOf rm) a.toNat)

def riscv_f64ToUi64 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 64 :=
  pack 64 (toInt .f64 false 64 (rmOf rm) true a.toNat)

def riscv_ui64ToF64 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 64 :=
  pack 64 (ofInt .f64 false 64 (rmOf rm) a.toNat)

def riscv_f16ToF32 (rm : BitVec 3) (a : BitVec 16) : BitVec 5 × BitVec 32 :=
  pack 32 (convert .f16 .f32 (rmOf rm) a.toNat)

def riscv_f16ToF64 (rm : BitVec 3) (a : BitVec 16) : BitVec 5 × BitVec 64 :=
  pack 64 (convert .f16 .f64 (rmOf rm) a.toNat)

def riscv_f32ToF64 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 64 :=
  pack 64 (convert .f32 .f64 (rmOf rm) a.toNat)

def riscv_f32ToF16 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 16 :=
  pack 16 (convert .f32 .f16 (rmOf rm) a.toNat)

def riscv_f64ToF16 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 16 :=
  pack 16 (convert .f64 .f16 (rmOf rm) a.toNat)

def riscv_f64ToF32 (rm : BitVec 3) (a : BitVec 64) : BitVec 5 × BitVec 32 :=
  pack 32 (convert .f64 .f32 (rmOf rm) a.toNat)

def riscv_f32ToBF16 (rm : BitVec 3) (a : BitVec 32) : BitVec 5 × BitVec 16 :=
  pack 16 (convert .f32 .bf16 (rmOf rm) a.toNat)

def riscv_f16Lt (a b : BitVec 16) : BitVec 5 × Bool :=
  packB (lt .f16 a.toNat b.toNat)

def riscv_f16Lt_quiet (a b : BitVec 16) : BitVec 5 × Bool :=
  packB (ltQuiet .f16 a.toNat b.toNat)

def riscv_f16Le (a b : BitVec 16) : BitVec 5 × Bool :=
  packB (le .f16 a.toNat b.toNat)

def riscv_f16Le_quiet (a b : BitVec 16) : BitVec 5 × Bool :=
  packB (leQuiet .f16 a.toNat b.toNat)

def riscv_f16Eq (a b : BitVec 16) : BitVec 5 × Bool :=
  packB (eq .f16 a.toNat b.toNat)

def riscv_f32Lt (a b : BitVec 32) : BitVec 5 × Bool :=
  packB (lt .f32 a.toNat b.toNat)

def riscv_f32Lt_quiet (a b : BitVec 32) : BitVec 5 × Bool :=
  packB (ltQuiet .f32 a.toNat b.toNat)

def riscv_f32Le (a b : BitVec 32) : BitVec 5 × Bool :=
  packB (le .f32 a.toNat b.toNat)

def riscv_f32Le_quiet (a b : BitVec 32) : BitVec 5 × Bool :=
  packB (leQuiet .f32 a.toNat b.toNat)

def riscv_f32Eq (a b : BitVec 32) : BitVec 5 × Bool :=
  packB (eq .f32 a.toNat b.toNat)

def riscv_f64Lt (a b : BitVec 64) : BitVec 5 × Bool :=
  packB (lt .f64 a.toNat b.toNat)

def riscv_f64Lt_quiet (a b : BitVec 64) : BitVec 5 × Bool :=
  packB (ltQuiet .f64 a.toNat b.toNat)

def riscv_f64Le (a b : BitVec 64) : BitVec 5 × Bool :=
  packB (le .f64 a.toNat b.toNat)

def riscv_f64Le_quiet (a b : BitVec 64) : BitVec 5 × Bool :=
  packB (leQuiet .f64 a.toNat b.toNat)

def riscv_f64Eq (a b : BitVec 64) : BitVec 5 × Bool :=
  packB (eq .f64 a.toNat b.toNat)

def riscv_f16roundToInt (rm : BitVec 3) (a : BitVec 16) (exact : Bool) : BitVec 5 × BitVec 16 :=
  pack 16 (roundToInt .f16 (rmOf rm) exact a.toNat)

def riscv_f32roundToInt (rm : BitVec 3) (a : BitVec 32) (exact : Bool) : BitVec 5 × BitVec 32 :=
  pack 32 (roundToInt .f32 (rmOf rm) exact a.toNat)

def riscv_f64roundToInt (rm : BitVec 3) (a : BitVec 64) (exact : Bool) : BitVec 5 × BitVec 64 :=
  pack 64 (roundToInt .f64 (rmOf rm) exact a.toNat)

end SoftFloat.Sail

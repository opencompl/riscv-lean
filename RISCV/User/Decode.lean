import RISCV.User.Instr

/-!
# Decoder for the user-mode RV64 model

`decode32` decodes a 32-bit instruction word, `decode16` a 16-bit compressed one (expanding it to
the base instruction it abbreviates). Both return `none` for encodings that are illegal or outside
the supported extensions. Encodings follow the RISC-V unprivileged specification (20240411) and the
ratified bit-manipulation, Zbkb and Zicond specifications.
-/

namespace RV64.User

/-- Bits `hi..lo` of `w` (inclusive). -/
@[inline] def fld (w : Nat) (hi lo : Nat) : Nat := (w >>> lo) % 2 ^ (hi + 1 - lo)

@[inline] def reg (n : Nat) : Reg := BitVec.ofNat 5 n

def decodeLoad : Nat → Option LdOp
  | 0 => some .lb | 1 => some .lh | 2 => some .lw | 3 => some .ld
  | 4 => some .lbu | 5 => some .lhu | 6 => some .lwu | _ => none

def decodeStore : Nat → Option StOp
  | 0 => some .sb | 1 => some .sh | 2 => some .sw | 3 => some .sd | _ => none

def decodeBranch : Nat → Option BrOp
  | 0 => some .beq | 1 => some .bne | 4 => some .blt | 5 => some .bge
  | 6 => some .bltu | 7 => some .bgeu | _ => none

/-- `OP` (opcode `0x33`) by `(funct7, funct3)`. -/
def decodeOp : Nat → Nat → Option ROp
  | 0x00, 0 => some .add | 0x20, 0 => some .sub | 0x00, 1 => some .sll | 0x00, 2 => some .slt
  | 0x00, 3 => some .sltu | 0x00, 4 => some .xor | 0x00, 5 => some .srl | 0x20, 5 => some .sra
  | 0x00, 6 => some .or | 0x00, 7 => some .and
  | 0x01, 0 => some .mul | 0x01, 1 => some .mulh | 0x01, 2 => some .mulhsu
  | 0x01, 3 => some .mulhu | 0x01, 4 => some .div | 0x01, 5 => some .divu
  | 0x01, 6 => some .rem | 0x01, 7 => some .remu
  | 0x10, 2 => some .sh1add | 0x10, 4 => some .sh2add | 0x10, 6 => some .sh3add
  | 0x20, 7 => some .andn | 0x20, 6 => some .orn | 0x20, 4 => some .xnor
  | 0x05, 6 => some .max | 0x05, 7 => some .maxu | 0x05, 4 => some .min | 0x05, 5 => some .minu
  | 0x30, 1 => some .rol | 0x30, 5 => some .ror
  | 0x24, 1 => some .bclr | 0x24, 5 => some .bext | 0x34, 1 => some .binv | 0x14, 1 => some .bset
  | 0x04, 4 => some .pack | 0x04, 7 => some .packh
  | 0x07, 5 => some .czeroeqz | 0x07, 7 => some .czeronez
  | _, _ => none

/-- `OP-32` (opcode `0x3B`) by `(funct7, funct3)`. -/
def decodeOp32 : Nat → Nat → Option ROp
  | 0x00, 0 => some .addw | 0x20, 0 => some .subw | 0x00, 1 => some .sllw
  | 0x00, 5 => some .srlw | 0x20, 5 => some .sraw
  | 0x01, 0 => some .mulw | 0x01, 4 => some .divw | 0x01, 5 => some .divuw
  | 0x01, 6 => some .remw | 0x01, 7 => some .remuw
  | 0x04, 0 => some .adduw | 0x10, 2 => some .sh1adduw | 0x10, 4 => some .sh2adduw
  | 0x10, 6 => some .sh3adduw
  | 0x30, 1 => some .rolw | 0x30, 5 => some .rorw
  | 0x04, 4 => some .packw
  | _, _ => none

def decodeAmo : Nat → Option AmoOp
  | 0x01 => some .swap | 0x00 => some .add | 0x04 => some .xor | 0x0C => some .and
  | 0x08 => some .or | 0x10 => some .min | 0x14 => some .max | 0x18 => some .minu
  | 0x1C => some .maxu | _ => none

def decodeFFmt : Nat → Option FFmt
  | 0 => some .s | 1 => some .d | _ => none

def decodeWidth : Nat → Option Width
  | 2 => some .w | 3 => some .d | _ => none

/-- `OP-FP` (opcode `0x53`). -/
def decodeOpFp (funct5 fmt rm rd rs1 rs2 : Nat) : Option Instr := do
  let ft ← decodeFFmt fmt
  let rd := reg rd; let r1 := reg rs1; let r2 := reg rs2
  let rmb := BitVec.ofNat 3 rm
  match funct5 with
  | 0x00 => some (.fbin .add ft rd r1 r2 rmb)
  | 0x01 => some (.fbin .sub ft rd r1 r2 rmb)
  | 0x02 => some (.fbin .mul ft rd r1 r2 rmb)
  | 0x03 => some (.fbin .div ft rd r1 r2 rmb)
  | 0x0B => if rs2 == 0 then some (.fsqrt ft rd r1 rmb) else none
  | 0x04 => match rm with
    | 0 => some (.fsgnj .sgnj ft rd r1 r2)
    | 1 => some (.fsgnj .sgnjn ft rd r1 r2)
    | 2 => some (.fsgnj .sgnjx ft rd r1 r2)
    | _ => none
  | 0x05 => match rm with
    | 0 => some (.fminmax false ft rd r1 r2)
    | 1 => some (.fminmax true ft rd r1 r2)
    | _ => none
  | 0x08 => do
    let src ← decodeFFmt rs2
    if src == ft then none else some (.fcvtFF ft src rd r1 rmb)
  | 0x14 => match rm with
    | 2 => some (.fcmp .feq ft rd r1 r2)
    | 1 => some (.fcmp .flt ft rd r1 r2)
    | 0 => some (.fcmp .fle ft rd r1 r2)
    | _ => none
  | 0x18 => if rs2 < 4 then some (.fcvtToInt ft (rs2 % 2 == 0) (rs2 ≥ 2) rd r1 rmb) else none
  | 0x1A => if rs2 < 4 then some (.fcvtOfInt ft (rs2 % 2 == 0) (rs2 ≥ 2) rd r1 rmb) else none
  | 0x1C => match rs2, rm with
    | 0, 0 => some (.fmvToInt ft rd r1)
    | 0, 1 => some (.fclass ft rd r1)
    | _, _ => none
  | 0x1E => if rs2 == 0 && rm == 0 then some (.fmvOfInt ft rd r1) else none
  | _ => none

/-- Decode a 32-bit instruction (the low two bits must be `11`). -/
def decode32 (word : BitVec 32) : Option Instr :=
  let w := word.toNat
  let opc := fld w 6 0
  let rd := fld w 11 7
  let f3 := fld w 14 12
  let rs1 := fld w 19 15
  let rs2 := fld w 24 20
  let f7 := fld w 31 25
  let immI : BitVec 12 := .ofNat 12 (fld w 31 20)
  let immS : BitVec 12 := .ofNat 12 (fld w 31 25 * 32 + fld w 11 7)
  let immB : BitVec 13 := .ofNat 13 (fld w 31 31 <<< 12 ||| fld w 7 7 <<< 11 |||
    fld w 30 25 <<< 5 ||| fld w 11 8 <<< 1)
  let immU : BitVec 20 := .ofNat 20 (fld w 31 12)
  let immJ : BitVec 21 := .ofNat 21 (fld w 31 31 <<< 20 ||| fld w 19 12 <<< 12 |||
    fld w 20 20 <<< 11 ||| fld w 30 21 <<< 1)
  let shamt6 : BitVec 6 := .ofNat 6 (fld w 25 20)
  let f6 := fld w 31 26
  match opc with
  | 0x37 => some (.lui (reg rd) immU)
  | 0x17 => some (.auipc (reg rd) immU)
  | 0x6F => some (.jal (reg rd) immJ)
  | 0x67 => if f3 == 0 then some (.jalr (reg rd) (reg rs1) immI) else none
  | 0x63 => (decodeBranch f3).map fun op => .branch op (reg rs1) (reg rs2) immB
  | 0x03 => (decodeLoad f3).map fun op => .load op (reg rd) (reg rs1) immI
  | 0x23 => (decodeStore f3).map fun op => .store op (reg rs1) (reg rs2) immS
  | 0x13 => match f3 with
    | 0 => some (.opImm .addi (reg rd) (reg rs1) immI)
    | 2 => some (.opImm .slti (reg rd) (reg rs1) immI)
    | 3 => some (.opImm .sltiu (reg rd) (reg rs1) immI)
    | 4 => some (.opImm .xori (reg rd) (reg rs1) immI)
    | 6 => some (.opImm .ori (reg rd) (reg rs1) immI)
    | 7 => some (.opImm .andi (reg rd) (reg rs1) immI)
    | 1 => match f6 with
      | 0x00 => some (.shiftImm .slli (reg rd) (reg rs1) shamt6)
      | 0x12 => some (.shiftImm .bclri (reg rd) (reg rs1) shamt6)
      | 0x0A => some (.shiftImm .bseti (reg rd) (reg rs1) shamt6)
      | 0x1A => some (.shiftImm .binvi (reg rd) (reg rs1) shamt6)
      | 0x18 => match fld w 25 20 with
        | 0 => some (.unary .clz (reg rd) (reg rs1))
        | 1 => some (.unary .ctz (reg rd) (reg rs1))
        | 2 => some (.unary .cpop (reg rd) (reg rs1))
        | 4 => some (.unary .sextb (reg rd) (reg rs1))
        | 5 => some (.unary .sexth (reg rd) (reg rs1))
        | _ => none
      | _ => none
    | _ => match fld w 31 20 with  -- funct3 = 5
      | 0x287 => some (.unary .orcb (reg rd) (reg rs1))
      | 0x6B8 => some (.unary .rev8 (reg rd) (reg rs1))
      | 0x687 => some (.unary .brev8 (reg rd) (reg rs1))
      | _ => match f6 with
        | 0x00 => some (.shiftImm .srli (reg rd) (reg rs1) shamt6)
        | 0x10 => some (.shiftImm .srai (reg rd) (reg rs1) shamt6)
        | 0x18 => some (.shiftImm .rori (reg rd) (reg rs1) shamt6)
        | 0x12 => some (.shiftImm .bexti (reg rd) (reg rs1) shamt6)
        | _ => none
  | 0x1B =>
    let shamt5 : BitVec 5 := .ofNat 5 rs2
    match f3 with
    | 0 => some (.opImm .addiw (reg rd) (reg rs1) immI)
    | 1 =>
      if f7 == 0 then some (.shiftImmW .slliw (reg rd) (reg rs1) shamt5)
      else if f6 == 0x02 then some (.shiftImm .slliuw (reg rd) (reg rs1) shamt6)
      else if f7 == 0x30 then match rs2 with
        | 0 => some (.unary .clzw (reg rd) (reg rs1))
        | 1 => some (.unary .ctzw (reg rd) (reg rs1))
        | 2 => some (.unary .cpopw (reg rd) (reg rs1))
        | _ => none
      else none
    | 5 => match f7 with
      | 0x00 => some (.shiftImmW .srliw (reg rd) (reg rs1) shamt5)
      | 0x20 => some (.shiftImmW .sraiw (reg rd) (reg rs1) shamt5)
      | 0x30 => some (.shiftImmW .roriw (reg rd) (reg rs1) shamt5)
      | _ => none
    | _ => none
  | 0x33 => (decodeOp f7 f3).map fun op => .op op (reg rd) (reg rs1) (reg rs2)
  | 0x3B => (decodeOp32 f7 f3).map fun op => .op op (reg rd) (reg rs1) (reg rs2)
  | 0x0F => match f3 with
    | 0 => some .fence
    | 1 => some .fencei
    | _ => none
  | 0x73 => match f3 with
    | 0 =>
      if rd == 0 && rs1 == 0 && fld w 31 20 == 0 then some .ecall
      else if rd == 0 && rs1 == 0 && fld w 31 20 == 1 then some .ebreak
      else none
    | 1 => some (.csr .rw false (reg rd) (reg rs1) immI)
    | 2 => some (.csr .rs false (reg rd) (reg rs1) immI)
    | 3 => some (.csr .rc false (reg rd) (reg rs1) immI)
    | 5 => some (.csr .rw true (reg rd) (reg rs1) immI)
    | 6 => some (.csr .rs true (reg rd) (reg rs1) immI)
    | 7 => some (.csr .rc true (reg rd) (reg rs1) immI)
    | _ => none
  | 0x2F => do
    let wd ← decodeWidth f3
    match fld w 31 27 with
    | 0x02 => if rs2 == 0 then some (.lr wd (reg rd) (reg rs1)) else none
    | 0x03 => some (.sc wd (reg rd) (reg rs1) (reg rs2))
    | f5 => (decodeAmo f5).map fun op => .amo op wd (reg rd) (reg rs1) (reg rs2)
  | 0x07 => (decodeWidth f3).map fun wd => .fload wd (reg rd) (reg rs1) immI
  | 0x27 => (decodeWidth f3).map fun wd => .fstore wd (reg rs1) (reg rs2) immS
  | 0x43 | 0x47 | 0x4B | 0x4F => do
    let ft ← decodeFFmt (fld w 26 25)
    let op : FmaOp := match opc with
      | 0x43 => .fmadd | 0x47 => .fmsub | 0x4B => .fnmsub | _ => .fnmadd
    some (.fma op ft (reg rd) (reg rs1) (reg rs2) (reg (fld w 31 27)) (.ofNat 3 f3))
  | 0x53 => decodeOpFp (fld w 31 27) (fld w 26 25) f3 rd rs1 rs2
  | _ => none

/-- Sign-extend the low `n` bits of `v` to a `w`-bit vector. -/
@[inline] def sext (n w : Nat) (v : Nat) : BitVec w := (BitVec.ofNat n v).signExtend w

/-- Decode a 16-bit compressed instruction (RV64C) into the base instruction it expands to. -/
def decode16 (half : BitVec 16) : Option Instr :=
  let h := half.toNat
  let f3 := fld h 15 13
  let b12 := fld h 12 12
  let rdF := fld h 11 7          -- full rd / rs1
  let rs2F := fld h 6 2          -- full rs2
  let r1' := reg (fld h 9 7 + 8) -- rd' / rs1'
  let r2' := reg (fld h 4 2 + 8) -- rd' / rs2'
  let imm6 := b12 <<< 5 ||| fld h 6 2
  let x0 := reg 0; let sp := reg 2
  match fld h 1 0, f3 with
  -- quadrant 0
  | 0, 0 =>
    let nz := fld h 12 11 <<< 4 ||| fld h 10 7 <<< 6 ||| fld h 6 6 <<< 2 ||| fld h 5 5 <<< 3
    if nz == 0 then none else some (.opImm .addi r2' sp (.ofNat 12 nz))
  | 0, 1 => some (.fload .d r2' r1' (.ofNat 12 (fld h 12 10 <<< 3 ||| fld h 6 5 <<< 6)))
  | 0, 2 => some (.load .lw r2' r1'
      (.ofNat 12 (fld h 12 10 <<< 3 ||| fld h 6 6 <<< 2 ||| fld h 5 5 <<< 6)))
  | 0, 3 => some (.load .ld r2' r1' (.ofNat 12 (fld h 12 10 <<< 3 ||| fld h 6 5 <<< 6)))
  | 0, 5 => some (.fstore .d r1' r2' (.ofNat 12 (fld h 12 10 <<< 3 ||| fld h 6 5 <<< 6)))
  | 0, 6 => some (.store .sw r1' r2'
      (.ofNat 12 (fld h 12 10 <<< 3 ||| fld h 6 6 <<< 2 ||| fld h 5 5 <<< 6)))
  | 0, 7 => some (.store .sd r1' r2' (.ofNat 12 (fld h 12 10 <<< 3 ||| fld h 6 5 <<< 6)))
  -- quadrant 1
  | 1, 0 => some (.opImm .addi (reg rdF) (reg rdF) (sext 6 12 imm6))
  | 1, 1 => if rdF == 0 then none else some (.opImm .addiw (reg rdF) (reg rdF) (sext 6 12 imm6))
  | 1, 2 => some (.opImm .addi (reg rdF) x0 (sext 6 12 imm6))
  | 1, 3 =>
    if rdF == 2 then
      let nz := b12 <<< 9 ||| fld h 6 6 <<< 4 ||| fld h 5 5 <<< 6 ||| fld h 4 3 <<< 7 |||
        fld h 2 2 <<< 5
      if nz == 0 then none else some (.opImm .addi sp sp (sext 10 12 nz))
    else if imm6 == 0 then none
    else some (.lui (reg rdF) (sext 6 20 imm6))
  | 1, 4 => match fld h 11 10 with
    | 0 => some (.shiftImm .srli r1' r1' (.ofNat 6 imm6))
    | 1 => some (.shiftImm .srai r1' r1' (.ofNat 6 imm6))
    | 2 => some (.opImm .andi r1' r1' (sext 6 12 imm6))
    | _ => match b12, fld h 6 5 with
      | 0, 0 => some (.op .sub r1' r1' r2')
      | 0, 1 => some (.op .xor r1' r1' r2')
      | 0, 2 => some (.op .or r1' r1' r2')
      | 0, 3 => some (.op .and r1' r1' r2')
      | 1, 0 => some (.op .subw r1' r1' r2')
      | 1, 1 => some (.op .addw r1' r1' r2')
      | _, _ => none
  | 1, 5 =>
    let off := fld h 12 12 <<< 11 ||| fld h 11 11 <<< 4 ||| fld h 10 9 <<< 8 |||
      fld h 8 8 <<< 10 ||| fld h 7 7 <<< 6 ||| fld h 6 6 <<< 7 ||| fld h 5 3 <<< 1 |||
      fld h 2 2 <<< 5
    some (.jal x0 (sext 12 21 off))
  | 1, 6 | 1, 7 =>
    let off := fld h 12 12 <<< 8 ||| fld h 11 10 <<< 3 ||| fld h 6 5 <<< 6 |||
      fld h 4 3 <<< 1 ||| fld h 2 2 <<< 5
    some (.branch (if f3 == 6 then .beq else .bne) r1' x0 (sext 9 13 off))
  -- quadrant 2
  | 2, 0 => some (.shiftImm .slli (reg rdF) (reg rdF) (.ofNat 6 imm6))
  | 2, 1 => some (.fload .d (reg rdF) sp
      (.ofNat 12 (b12 <<< 5 ||| fld h 6 5 <<< 3 ||| fld h 4 2 <<< 6)))
  | 2, 2 => if rdF == 0 then none else some (.load .lw (reg rdF) sp
      (.ofNat 12 (b12 <<< 5 ||| fld h 6 4 <<< 2 ||| fld h 3 2 <<< 6)))
  | 2, 3 => if rdF == 0 then none else some (.load .ld (reg rdF) sp
      (.ofNat 12 (b12 <<< 5 ||| fld h 6 5 <<< 3 ||| fld h 4 2 <<< 6)))
  | 2, 4 =>
    if b12 == 0 then
      if rs2F == 0 then (if rdF == 0 then none else some (.jalr x0 (reg rdF) 0))
      else some (.op .add (reg rdF) x0 (reg rs2F))
    else
      if rs2F == 0 then
        if rdF == 0 then some .ebreak else some (.jalr (reg 1) (reg rdF) 0)
      else some (.op .add (reg rdF) (reg rdF) (reg rs2F))
  | 2, 5 => some (.fstore .d sp (reg rs2F) (.ofNat 12 (fld h 12 10 <<< 3 ||| fld h 9 7 <<< 6)))
  | 2, 6 => some (.store .sw sp (reg rs2F) (.ofNat 12 (fld h 12 9 <<< 2 ||| fld h 8 7 <<< 6)))
  | 2, 7 => some (.store .sd sp (reg rs2F) (.ofNat 12 (fld h 12 10 <<< 3 ||| fld h 9 7 <<< 6)))
  | _, _ => none

end RV64.User

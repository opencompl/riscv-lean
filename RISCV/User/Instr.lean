/-!
# Decoded instructions of the user-mode RV64 model

One constructor per instruction *shape*; the operation within a shape is an enumeration. Compressed
(C) instructions do not appear here: the decoder expands them to the base instruction they abbreviate.

Covered: RV64I, M, A, F, D, C, Zicsr (only `fflags`, `frm`, `fcsr`), Zifencei, Zba, Zbb, Zbs, Zbkb,
Zicond.
-/

namespace RV64.User

abbrev Reg := BitVec 5

inductive BrOp | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq, Repr

inductive LdOp | lb | lh | lw | ld | lbu | lhu | lwu
  deriving DecidableEq, Repr

inductive StOp | sb | sh | sw | sd
  deriving DecidableEq, Repr

/-- Register-immediate operations with a 12-bit immediate. -/
inductive IOp | addi | slti | sltiu | xori | ori | andi | addiw
  deriving DecidableEq, Repr

/-- Operations with a 6-bit shift amount / bit index. -/
inductive ShOp | slli | srli | srai | rori | bclri | bexti | binvi | bseti | slliuw
  deriving DecidableEq, Repr

/-- 32-bit operations with a 5-bit shift amount. -/
inductive ShWOp | slliw | srliw | sraiw | roriw
  deriving DecidableEq, Repr

/-- Register-register operations. -/
inductive ROp
  -- RV64I
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  | addw | subw | sllw | srlw | sraw
  -- M
  | mul | mulh | mulhsu | mulhu | div | divu | rem | remu
  | mulw | divw | divuw | remw | remuw
  -- Zba
  | adduw | sh1add | sh2add | sh3add | sh1adduw | sh2adduw | sh3adduw
  -- Zbb
  | andn | orn | xnor | max | maxu | min | minu | rol | ror | rolw | rorw
  -- Zbs
  | bclr | bext | binv | bset
  -- Zbkb (`zext.h` is `packw rd, rs1, x0`)
  | pack | packh | packw
  -- Zicond
  | czeroeqz | czeronez
  deriving DecidableEq, Repr

/-- Unary operations (Zbb, Zbkb). -/
inductive UOp | clz | clzw | ctz | ctzw | cpop | cpopw | sextb | sexth | orcb | rev8 | brev8
  deriving DecidableEq, Repr

/-- Access width of atomics and floating-point loads/stores. -/
inductive Width | w | d
  deriving DecidableEq, Repr

inductive AmoOp | swap | add | xor | and | or | min | max | minu | maxu
  deriving DecidableEq, Repr

/-- Floating-point format of an F/D instruction. -/
inductive FFmt | s | d
  deriving DecidableEq, Repr

inductive FBinOp | add | sub | mul | div
  deriving DecidableEq, Repr

/-- `fmadd` = `rs1*rs2+rs3`, `fmsub` = `rs1*rs2-rs3`, `fnmsub` = `-(rs1*rs2)+rs3`,
`fnmadd` = `-(rs1*rs2)-rs3`. -/
inductive FmaOp | fmadd | fmsub | fnmsub | fnmadd
  deriving DecidableEq, Repr

inductive SgnOp | sgnj | sgnjn | sgnjx
  deriving DecidableEq, Repr

inductive FCmpOp | feq | flt | fle
  deriving DecidableEq, Repr

inductive CsrOp | rw | rs | rc
  deriving DecidableEq, Repr

inductive Instr
  | lui (rd : Reg) (imm : BitVec 20)
  | auipc (rd : Reg) (imm : BitVec 20)
  /-- `off` is the byte offset (bit 0 always zero). -/
  | jal (rd : Reg) (off : BitVec 21)
  | jalr (rd rs1 : Reg) (imm : BitVec 12)
  | branch (op : BrOp) (rs1 rs2 : Reg) (off : BitVec 13)
  | load (op : LdOp) (rd rs1 : Reg) (imm : BitVec 12)
  | store (op : StOp) (rs1 rs2 : Reg) (imm : BitVec 12)
  | opImm (op : IOp) (rd rs1 : Reg) (imm : BitVec 12)
  | shiftImm (op : ShOp) (rd rs1 : Reg) (shamt : BitVec 6)
  | shiftImmW (op : ShWOp) (rd rs1 : Reg) (shamt : BitVec 5)
  | op (op : ROp) (rd rs1 rs2 : Reg)
  | unary (op : UOp) (rd rs1 : Reg)
  | fence
  | fencei
  | ecall
  | ebreak
  -- A
  | lr (width : Width) (rd rs1 : Reg)
  | sc (width : Width) (rd rs1 rs2 : Reg)
  | amo (op : AmoOp) (width : Width) (rd rs1 rs2 : Reg)
  -- Zicsr: `src` is a register (`imm = false`) or a 5-bit zero-extended immediate (`imm = true`)
  | csr (op : CsrOp) (imm : Bool) (rd : Reg) (src : BitVec 5) (csr : BitVec 12)
  -- F / D
  | fload (width : Width) (rd rs1 : Reg) (imm : BitVec 12)
  | fstore (width : Width) (rs1 rs2 : Reg) (imm : BitVec 12)
  | fma (op : FmaOp) (fmt : FFmt) (rd rs1 rs2 rs3 : Reg) (rm : BitVec 3)
  | fbin (op : FBinOp) (fmt : FFmt) (rd rs1 rs2 : Reg) (rm : BitVec 3)
  | fsqrt (fmt : FFmt) (rd rs1 : Reg) (rm : BitVec 3)
  | fsgnj (op : SgnOp) (fmt : FFmt) (rd rs1 rs2 : Reg)
  | fminmax (isMax : Bool) (fmt : FFmt) (rd rs1 rs2 : Reg)
  | fcmp (op : FCmpOp) (fmt : FFmt) (rd rs1 rs2 : Reg)
  | fclass (fmt : FFmt) (rd rs1 : Reg)
  /-- `fcvt.<dst>.<src>` between single and double. -/
  | fcvtFF (dst src : FFmt) (rd rs1 : Reg) (rm : BitVec 3)
  /-- `fcvt.{w,wu,l,lu}.<fmt>`: float to integer; `long` selects 64-bit. -/
  | fcvtToInt (fmt : FFmt) (signed long : Bool) (rd rs1 : Reg) (rm : BitVec 3)
  /-- `fcvt.<fmt>.{w,wu,l,lu}`: integer to float. -/
  | fcvtOfInt (fmt : FFmt) (signed long : Bool) (rd rs1 : Reg) (rm : BitVec 3)
  /-- `fmv.x.w` / `fmv.x.d` -/
  | fmvToInt (fmt : FFmt) (rd rs1 : Reg)
  /-- `fmv.w.x` / `fmv.d.x` -/
  | fmvOfInt (fmt : FFmt) (rd rs1 : Reg)
  deriving DecidableEq, Repr

end RV64.User

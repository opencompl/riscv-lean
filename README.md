# riscv-lean

Hand-polished, bitblastable semantics for RISC-V (RV64) in Lean 4, proven equivalent to the auto-generated authoritative semantics of the [Sail RISC-V model](https://github.com/opencompl/sail-riscv-lean).

## Supported Extensions

| Extension | Description | Status |
|-----------|-------------|--------|
| **RV64I** | Base Integer Instruction Set | ✅ |
| **M** | Integer Multiplication and Division | ✅ |
| **B - Zba** | Address generation | ✅ |
| **B - Zbb** | Basic bit-manipulation | ✅ |
| **B - Zbs** | Single-bit instructions | ✅ |
| **B - Zbkb** | Bit-manipulation for Cryptography | ✅ |
| **B - Zbc** | Carry-less multiplication | 🚧 |
| **B - Zbkc** | Carry-less multiplication for Cryptography | 🚧 |
| **B - Zbkx** | Crossbar permutations for Cryptography | 🚧 |

The per-instruction functions above are proven equal to Sail. In addition, `RISCV/User` is an
executable user-mode RV64GC model that covers A, F, D and C as well (tested against Spike, not yet
proven equal to Sail).

## Project Structure

Core files are in the `RISCV/` directory:

| File | Description |
|------|-------------|
| `ForLean.lean` | Theorems to be upstreamed to Lean |
| `Instructions.lean` | Bitblastable RISC-V semantics |
| `SailPure.lean` | Purified (i.e., monad-free) Sail specifications |
| `SailPureToInstructions.lean` | Equivalence proofs between monad-free Sail specification and bitblastable RISC-V semantics |
| `SailToRV64.lean` | Equivalence proofs between monadic and monad-free Sail Specifications |
| `Skeleton.lean` | Monadic wrappers and proving infrastructure |
| `User/` | Executable user-mode RV64GC machine model (see below) |

`SoftFloat/` is a separate library (no dependencies) with computable IEEE 754 floating point.

## User-mode RV64GC model (`RISCV/User`)

A complete, executable model of one hart running user-level code, intended for reasoning about
compiled programs (e.g. proving two compilations of the same C code equivalent):

| Extension | Status |
|-----------|--------|
| RV64I, M | ✅ (ALU operations reuse `Instructions.lean`) |
| A | ✅ single hart: `lr`/`sc` with one reservation, AMOs are read-modify-write |
| F, D | ✅ via `SoftFloat` (all rounding modes, exception flags, NaN boxing) |
| C | ✅ decoded by expansion to the base instruction |
| Zicsr | `fflags`, `frm`, `fcsr` only (other CSRs are illegal) |
| Zifencei, fences | no-ops (single hart) |
| Zba, Zbb, Zbs, Zbkb, Zicond | ✅ |

| File | Description |
|------|-------------|
| `User/Instr.lean` | Decoded instructions (one constructor per instruction shape) |
| `User/Decode.lean` | `decode32`, `decode16` (compressed → base instruction) |
| `User/State.lean` | Registers, `pc`, `fflags`/`frm`, byte memory, reservation |
| `User/Exec.lean` | `exec`, `fetch`, `step`, `run` |

`scripts/deaxiomatize_sail.py` patches a sail-riscv-lean checkout to use these definitions instead
of its floating-point axioms.

```lean
import RISCV.User
open RV64.User

-- one instruction: either the next state, or why execution stopped
#check (step : State → Except Exit State)   -- Exit = ecall | ebreak | illegal | misalignedAtomic
```

Execution stops at `ecall`/`ebreak` with the state *before* the instruction, so a caller can model
system calls or library functions and resume. Memory is a total function `BitVec 64 → BitVec 8`
(no access faults, no MMU, no privilege levels); misaligned loads/stores are allowed, as user-mode
Linux provides them. `run n s` executes up to `n` instructions; it is meant for testing — the memory
representation is chosen for proofs, not speed.

## Computable floating point (`SoftFloat`)

The Sail model declares its floating-point primitives (`riscv_f64Add`, …, 67 in total) as `axiom`s.
`SoftFloat/Sail.lean` defines every one of them, with the same name and type, on top of
`SoftFloat/Core.lean`: an exact-arithmetic IEEE 754 implementation (generic over the format; f16,
bf16, f32, f64) with a single `round` function, specialised as RISC-V and Berkeley SoftFloat's
`RISCV` build do it (canonical NaNs, tininess after rounding, saturating integer conversions).

## Example: two compilations proven equivalent

`Examples/MaxAdd.lean` takes `long f(long x, long y) { long m = x > y ? x : y; return m + y * 8; }`
(`Examples/MaxAdd/f.c`), compiled by clang `-O2` once for `rv64gc` (a branch, `slli`, `add`) and
once for `rv64gc_zba_zbb` (`max`, `sh3add`), and proves

```lean
theorem equiv (s : State) (ra : BitVec 64) (hra : ValidRa ra) :
    ∃ tGC tZB,
      runUntil ra 6 (s.callAt base codeGC ra) = some tGC ∧
      runUntil ra 6 (s.callAt base codeZB ra) = some tZB ∧
      SameObservable base 12 tGC tZB
```

i.e. from any state, both return to the caller and agree on the return value, the callee-saved
registers and all memory outside the code. The generic pieces (`State.callAt`, `runUntil`,
`SameObservable`, stepping lemmas) are in `RISCV/User/Call.lean`. The proof steps through the code
with per-address fetch lemmas and closes bit-vector goals with `bv_decide`.

## Testing

All tests compare against independent reference implementations:

| Test | Reference | Command |
|------|-----------|---------|
| floating point | Berkeley TestFloat 3e (SoftFloat `RISCV` specialisation), every operation × rounding mode × format (runs in parallel, `JOBS=n`) | `Test/testfloat.sh [1\|2]` |
| user-mode model | Spike, random RV64GC programs, every commit's register/CSR/memory writes | `Test/spike/difftest.py --seeds 0:100` |
| decoder | LLVM disassembler, random encodings | `Test/decode_fuzz.py` |

Setup (macOS; Linux is similar):

```bash
mkdir -p .testdeps && cd .testdeps
git clone https://github.com/ucb-bar/berkeley-softfloat-3 && git clone https://github.com/ucb-bar/berkeley-testfloat-3
make -C berkeley-softfloat-3/build/Linux-x86_64-GCC SPECIALIZE_TYPE=RISCV
make -C berkeley-testfloat-3/build/Linux-x86_64-GCC TESTFLOAT_OPTS='-DFLOAT16 -DBFLOAT16 -DFLOAT64 -DEXTFLOAT80 -DFLOAT128 -DFLOAT_ROUND_ODD' testfloat_gen
cd ..
brew tap riscv-software-src/riscv && brew install riscv-isa-sim llvm   # spike, llvm-mc
uv run --with ziglang python -I Test/spike/difftest.py --seeds 0:100   # ziglang provides ld.lld
```

## Building

```bash
# Clone the repository
git clone https://github.com/opencompl/riscv-lean.git
cd riscv-lean

# Build the project
lake build
```

## Usage

Add `riscv-lean` as a dependency in your `lakefile.toml`:

```toml
[[require]]
name = "SailRV64"
git = "https://github.com/opencompl/riscv-lean"
rev = "main"
```

Then import the library in your Lean files:

```lean
import RISCV
```

## Development & Support
This project is developed and maintained by [Tobias Grosser](https://grosser.science), [Luisa Cicolini](https://github.com/luisacicolini), [Sarah Kuhn](https://www.linkedin.com/in/sarah-l-kuhn-9b64b1226/), and [Osman Yasar](https://www.linkedin.com/in/osman-yasar-577083162/) at the [University of Cambridge](https://cam.ac.uk/). 


## Related Projects

- [sail-riscv](https://github.com/riscv/sail-riscv) — Official Sail RISC-V specification
- [sail-riscv-lean](https://github.com/opencompl/sail-riscv-lean) — Semantics of Sail RISC-V specification in Lean 4


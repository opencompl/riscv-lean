#!/usr/bin/env python3
"""Differential test of the user-mode RV64 model (RISCV/User) against Spike.

For each seed: generate a random RV64GC(+Zba/Zbb/Zbs/Zbkb/Zicond) program, assemble it with
llvm-mc, link it with ld.lld (from the `ziglang` PyPI package), run it in Spike with
`--log-commits`, and write a trace (memory image, register state at `test_start`, then every
commit with its register/CSR/memory writes). `lake exe usertest` replays the trace through
`RV64.User.step` and checks every commit.

    Test/spike/difftest.py --seeds 0:100 --length 400
"""
import argparse
import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HERE = os.path.dirname(os.path.abspath(__file__))
MATTR = "+m,+a,+f,+d,+c,+zicsr,+zifencei,+zba,+zbb,+zbs,+zbkb,+zicond"
ISA = "rv64imafdc_zicsr_zifencei_zba_zbb_zbs_zbkb_zicond"
LLVM_MC = shutil.which("llvm-mc") or "/opt/homebrew/opt/llvm/bin/llvm-mc"

DATA_SIZE = 8192
# x2 (sp) and x8 (s0) hold data pointers and are never written by random instructions.
FREE = [r for r in range(1, 32) if r not in (2, 8)]
CREG = [r for r in range(9, 16)]  # x9..x15: compressed registers other than s0

R_OPS = ("add sub sll slt sltu xor srl sra or and addw subw sllw srlw sraw "
         "mul mulh mulhsu mulhu div divu rem remu mulw divw divuw remw remuw "
         "add.uw sh1add sh2add sh3add sh1add.uw sh2add.uw sh3add.uw "
         "andn orn xnor max maxu min minu rol ror rolw rorw bclr bext binv bset "
         "pack packh packw czero.eqz czero.nez").split()
I_OPS = "addi slti sltiu xori ori andi addiw".split()
SH6 = "slli srli srai rori bclri bexti binvi bseti slli.uw".split()
SH5 = "slliw srliw sraiw roriw".split()
UN = "clz clzw ctz ctzw cpop cpopw sext.b sext.h zext.h orc.b rev8 brev8".split()
LOADS = [("lb", 1), ("lh", 2), ("lw", 4), ("ld", 8), ("lbu", 1), ("lhu", 2), ("lwu", 4)]
STORES = [("sb", 1), ("sh", 2), ("sw", 4), ("sd", 8)]
BRANCH = "beq bne blt bge bltu bgeu".split()
RMS = ["rne", "rtz", "rdn", "rup", "rmm", "dyn"]
AMOS = "amoswap amoadd amoxor amoand amoor amomin amomax amominu amomaxu".split()

SPECIAL64 = [0, 1, 2, 0xFFFFFFFFFFFFFFFF, 0x8000000000000000, 0x7FFFFFFFFFFFFFFF,
             0x80000000, 0x7FFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF80000000, 0x100000000]
FSPECIAL_D = [0x0, 0x8000000000000000, 0x7FF0000000000000, 0xFFF0000000000000,
              0x7FF8000000000000, 0x7FF4000000000000, 0xFFF8000000000001, 0x0000000000000001,
              0x000FFFFFFFFFFFFF, 0x0010000000000000, 0x7FEFFFFFFFFFFFFF, 0x3FF0000000000000,
              0xBFF8000000000000, 0x41E0000000000000, 0xC3E0000000000000, 0x43E0000000000000,
              0x3FE0000000000000, 0x4330000000000000]
FSPECIAL_S = [0x0, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7FA00000, 0x00000001,
              0x007FFFFF, 0x00800000, 0x7F7FFFFF, 0x3F800000, 0xBFC00000, 0x4F000000,
              0xCF000000, 0x5F000000, 0x3F000000, 0x4B000000]


def rand64(rng):
    k = rng.random()
    if k < 0.3:
        return rng.choice(SPECIAL64)
    if k < 0.45:
        return rng.choice(FSPECIAL_D)
    if k < 0.6:
        return 0xFFFFFFFF00000000 | rng.choice(FSPECIAL_S)
    if k < 0.7:
        return rng.getrandbits(12)
    return rng.getrandbits(64)


def x(r):
    return f"x{r}"


def f(r):
    return f"f{r}"


class Gen:
    def __init__(self, rng, n):
        self.rng = rng
        self.n = n
        self.lines = []

    def reg(self):
        return self.rng.choice(FREE)

    def emit(self, i, s):
        self.lines.append(f"L{i}: {s}")

    def fwd(self, i):
        return f"L{min(self.n, i + self.rng.randint(1, 8))}"

    def instr(self, i):
        rng = self.rng
        k = rng.random()
        rd, r1, r2 = self.reg(), self.reg(), self.reg()
        if k < 0.20:
            return f"{rng.choice(R_OPS)} {x(rd)}, {x(r1)}, {x(r2)}"
        if k < 0.27:
            return f"{rng.choice(I_OPS)} {x(rd)}, {x(r1)}, {rng.randint(-2048, 2047)}"
        if k < 0.32:
            return f"{rng.choice(SH6)} {x(rd)}, {x(r1)}, {rng.randint(0, 63)}"
        if k < 0.35:
            return f"{rng.choice(SH5)} {x(rd)}, {x(r1)}, {rng.randint(0, 31)}"
        if k < 0.38:
            return f"{rng.choice(UN)} {x(rd)}, {x(r1)}"
        if k < 0.40:
            return f"{rng.choice(['lui', 'auipc'])} {x(rd)}, {rng.randint(0, 0xFFFFF)}"
        if k < 0.47:
            op, sz = rng.choice(LOADS)
            base = rng.choice([2, 8])
            return f"{op} {x(rd)}, {rng.randrange(0, 2048 - 8, sz)}({x(base)})"
        if k < 0.53:
            op, sz = rng.choice(STORES)
            base = rng.choice([2, 8])
            return f"{op} {x(r2)}, {rng.randrange(0, 2048 - 8, sz)}({x(base)})"
        if k < 0.58:
            return self.compressed(i)
        if k < 0.62:
            return f"{rng.choice(BRANCH)} {x(r1)}, {x(r2)}, {self.fwd(i)}"
        if k < 0.63:
            return f"jal {x(rd)}, {self.fwd(i)}"
        if k < 0.64:
            # computed jump: load the target address, then jalr through it
            return f"la {x(r1)}, {self.fwd(i)}\n  jalr {x(rd)}, {rng.choice([0, 1])}({x(r1)})"
        if k < 0.67:
            return self.atomic()
        if k < 0.70:
            return self.csr()
        return self.fp()

    def compressed(self, i):
        rng = self.rng
        c1, c2 = rng.choice(CREG), rng.choice(CREG)
        rd = self.reg()
        imm6 = rng.randint(-32, 31)
        opts = [
            f"c.addi {x(rd)}, {imm6 or 1}",
            f"c.li {x(rd)}, {imm6}",
            f"c.lui {x(rd if rd != 2 else 1)}, {rng.choice([1, 31, 0xfffe0, 0xfffff])}",
            f"c.addiw {x(rd)}, {imm6}",
            f"c.slli {x(rd)}, {rng.randint(1, 63)}",
            f"c.srli {x(c1)}, {rng.randint(1, 63)}",
            f"c.srai {x(c1)}, {rng.randint(1, 63)}",
            f"c.andi {x(c1)}, {imm6}",
            f"c.mv {x(rd)}, {x(self.reg())}",
            f"c.add {x(rd)}, {x(self.reg())}",
            f"c.{rng.choice(['sub', 'xor', 'or', 'and', 'subw', 'addw'])} {x(c1)}, {x(c2)}",
            f"c.ld {x(c1)}, {rng.randrange(0, 256, 8)}(x8)",
            f"c.lw {x(c1)}, {rng.randrange(0, 128, 4)}(x8)",
            f"c.sd {x(c1)}, {rng.randrange(0, 256, 8)}(x8)",
            f"c.sw {x(c1)}, {rng.randrange(0, 128, 4)}(x8)",
            f"c.ldsp {x(rd)}, {rng.randrange(0, 512, 8)}(sp)",
            f"c.lwsp {x(rd)}, {rng.randrange(0, 256, 4)}(sp)",
            f"c.sdsp {x(rd)}, {rng.randrange(0, 512, 8)}(sp)",
            f"c.swsp {x(rd)}, {rng.randrange(0, 256, 4)}(sp)",
            f"c.fld f{c1}, {rng.randrange(0, 256, 8)}(x8)",
            f"c.fsd f{c1}, {rng.randrange(0, 256, 8)}(x8)",
            f"c.fldsp f{rng.randint(0, 31)}, {rng.randrange(0, 512, 8)}(sp)",
            f"c.fsdsp f{rng.randint(0, 31)}, {rng.randrange(0, 512, 8)}(sp)",
            f"c.addi4spn {x(c1)}, sp, {rng.randrange(4, 1024, 4)}",
            "c.addi16sp sp, 32\n  c.addi16sp sp, -32",
            f"c.beqz {x(c1)}, {self.fwd(i)}",
            f"c.bnez {x(c1)}, {self.fwd(i)}",
            f"c.j {self.fwd(i)}",
            f"la {x(c1)}, {self.fwd(i)}\n  c.jr {x(c1)}",
            f"la {x(c1)}, {self.fwd(i)}\n  c.jalr {x(c1)}",
        ]
        return rng.choice(opts)

    def atomic(self):
        rng = self.rng
        a, rd, r2 = self.reg(), self.reg(), self.reg()
        while rd == a:  # the lr/sc pair below needs the address to survive the lr
            rd = self.reg()
        w = rng.choice(["w", "d"])
        off = rng.randrange(0, 2040, 8 if w == "d" else 4)
        pre = f"addi {x(a)}, x8, {off}\n  "
        k = rng.random()
        if k < 0.2:
            return pre + f"lr.{w} {x(rd)}, ({x(a)})"
        if k < 0.4:
            return pre + f"sc.{w} {x(rd)}, {x(r2)}, ({x(a)})"
        if k < 0.5:
            # a matching lr/sc pair (likely succeeds)
            return pre + f"lr.{w} {x(rd)}, ({x(a)})\n  sc.{w} {x(rd)}, {x(r2)}, ({x(a)})"
        return pre + f"{rng.choice(AMOS)}.{w} {x(rd)}, {x(r2)}, ({x(a)})"

    def csr(self):
        rng = self.rng
        rd, r1 = self.reg(), self.reg()
        return rng.choice([
            f"csrr {x(rd)}, fflags", f"csrr {x(rd)}, frm", f"csrr {x(rd)}, fcsr",
            f"csrrw {x(rd)}, fflags, {x(r1)}", f"csrrs {x(rd)}, fflags, {x(r1)}",
            f"csrrc {x(rd)}, fflags, {x(r1)}", f"csrrwi {x(rd)}, fflags, {rng.randint(0, 31)}",
            f"csrrsi {x(rd)}, fflags, {rng.randint(0, 31)}",
            f"csrrci {x(rd)}, fflags, {rng.randint(0, 31)}",
            f"csrrwi {x(rd)}, frm, {rng.randint(0, 4)}", f"csrrwi {x(rd)}, fcsr, {rng.randint(0, 31)}",
            f"csrrs {x(rd)}, fcsr, x0", f"csrrc {x(rd)}, frm, x0",
        ])

    def fp(self):
        rng = self.rng
        fd, f1, f2, f3 = (rng.randint(0, 31) for _ in range(4))
        xd, x1 = self.reg(), self.reg()
        t = rng.choice(["s", "d"])
        rm = rng.choice(RMS)
        k = rng.random()
        if k < 0.25:
            return f"{rng.choice(['fadd', 'fsub', 'fmul', 'fdiv'])}.{t} {f(fd)}, {f(f1)}, {f(f2)}, {rm}"
        if k < 0.35:
            return (f"{rng.choice(['fmadd', 'fmsub', 'fnmsub', 'fnmadd'])}.{t} "
                    f"{f(fd)}, {f(f1)}, {f(f2)}, {f(f3)}, {rm}")
        if k < 0.39:
            return f"fsqrt.{t} {f(fd)}, {f(f1)}, {rm}"
        if k < 0.45:
            return f"{rng.choice(['fsgnj', 'fsgnjn', 'fsgnjx'])}.{t} {f(fd)}, {f(f1)}, {f(f2)}"
        if k < 0.50:
            return f"{rng.choice(['fmin', 'fmax'])}.{t} {f(fd)}, {f(f1)}, {f(f2)}"
        if k < 0.56:
            return f"{rng.choice(['feq', 'flt', 'fle'])}.{t} {x(xd)}, {f(f1)}, {f(f2)}"
        if k < 0.58:
            return f"fclass.{t} {x(xd)}, {f(f1)}"
        if k < 0.61:
            return f"fcvt.s.d {f(fd)}, {f(f1)}, {rm}" if t == "s" else f"fcvt.d.s {f(fd)}, {f(f1)}"
        if k < 0.70:
            it = rng.choice(["w", "wu", "l", "lu"])
            return f"fcvt.{it}.{t} {x(xd)}, {f(f1)}, {rm}"
        if k < 0.77:
            it = rng.choice(["w", "wu", "l", "lu"])
            return f"fcvt.{t}.{it} {f(fd)}, {x(x1)}, {rm}"
        if k < 0.85:
            return rng.choice([f"fmv.x.w {x(xd)}, {f(f1)}", f"fmv.x.d {x(xd)}, {f(f1)}",
                               f"fmv.w.x {f(fd)}, {x(x1)}", f"fmv.d.x {f(fd)}, {x(x1)}"])
        base = rng.choice([2, 8])
        if k < 0.92:
            w, sz = rng.choice([("flw", 4), ("fld", 8)])
            return f"{w} {f(fd)}, {rng.randrange(0, 2040, sz)}({x(base)})"
        w, sz = rng.choice([("fsw", 4), ("fsd", 8)])
        return f"{w} {f(f1)}, {rng.randrange(0, 2040, sz)}({x(base)})"

    def program(self):
        rng = self.rng
        out = [".section .text.init", ".globl _start", "_start:",
               "  li t0, 0x6000", "  csrs mstatus, t0", "  la s0, data", "  li t0, 4096",
               "  add sp, s0, t0"]
        for r in FREE:
            out.append(f"  li {x(r)}, {rand64(rng)}")
        for r in range(32):
            # load f registers through t0 (t0 is re-initialised below)
            out.append(f"  li t0, {rand64(rng)}")
            out.append(f"  fmv.d.x {f(r)}, t0")
        out.append(f"  li t0, {rand64(rng)}")
        out.append("  csrw fflags, zero")
        out.append(f"  csrwi frm, {rng.randint(0, 4)}")
        out.append(".globl test_start")
        out.append("test_start:")
        for i in range(self.n):
            self.emit(i, self.instr(i))
        out += ["  " + l for l in self.lines]
        out += [f"L{self.n}:", ".globl test_end", "test_end:", "  li t0, 1", "  la t1, tohost",
                "  sd t0, 0(t1)", "1: j 1b"]
        data = " ".join(f"0x{rng.getrandbits(64):x}," for _ in range(DATA_SIZE // 8)).rstrip(",")
        out += [".data", ".align 6", "data:", f"  .dword {data}",
                '.section .tohost,"aw",@progbits', ".align 6", ".globl tohost", "tohost: .dword 0",
                ".globl fromhost", "fromhost: .dword 0"]
        return "\n".join(out) + "\n"


def run(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        sys.exit(f"command failed: {' '.join(cmd)}\n{r.stdout}\n{r.stderr}")
    return r.stdout


def elf_segments(path):
    """PT_LOAD segments of a 64-bit little-endian ELF as (vaddr, bytes)."""
    b = open(path, "rb").read()
    phoff, = struct.unpack_from("<Q", b, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", b, 0x36)
    segs = []
    for k in range(phnum):
        p_type, _, p_offset, p_vaddr, _, p_filesz, p_memsz, _ = struct.unpack_from(
            "<IIQQQQQQ", b, phoff + k * phentsize)
        if p_type == 1:
            segs.append((p_vaddr, b[p_offset:p_offset + p_filesz] + bytes(p_memsz - p_filesz)))
    return segs


def symbols(path):
    out = run(["/opt/homebrew/opt/llvm/bin/llvm-nm", path] if os.path.exists(
        "/opt/homebrew/opt/llvm/bin/llvm-nm") else ["nm", path])
    return {l.split()[2]: int(l.split()[0], 16) for l in out.splitlines() if len(l.split()) == 3}


def spike_commits(elf, end_pc, limit):
    """Run Spike for at most `limit` steps and parse its commit log up to (excluding) the first
    commit at `end_pc`. Returns the commits and whether `end_pc` was reached (it is not when the
    program traps: traps produce no commit lines)."""
    log = subprocess.run(["spike", f"--isa={ISA}", f"--instructions={limit}", "--log-commits", elf],
                         capture_output=True, text=True, timeout=120).stderr
    commits = []
    for line in log.splitlines():
        t = line.split()
        if len(t) < 5 or t[0] != "core":
            continue
        pc = int(t[3], 16)
        if pc == end_pc:
            return commits, True
        insn = int(t[4].strip("()"), 16)
        writes = []
        j = 5
        while j < len(t):
            name = t[j]
            if name == "mem":
                addr = t[j + 1]
                if j + 2 < len(t) and t[j + 2].startswith("0x"):
                    writes.append(("st", int(addr, 16), (len(t[j + 2]) - 2) // 2, int(t[j + 2], 16)))
                    j += 3
                else:
                    j += 2
            else:
                writes.append((name, int(t[j + 1], 16)))
                j += 2
        commits.append((pc, insn, writes))
    return commits, False


def trace(seed, length, workdir):
    rng = random.Random(seed)
    src = Gen(rng, length).program()
    s, o, e = (os.path.join(workdir, f"t{seed}.{ext}") for ext in ("S", "o", "elf"))
    open(s, "w").write(src)
    run([LLVM_MC, "-triple=riscv64", f"-mattr={MATTR}", "-filetype=obj", s, "-o", o])
    run([sys.executable, "-m", "ziglang", "ld.lld", "-T", os.path.join(HERE, "link.ld"), o, "-o", e])
    sym = symbols(e)
    commits, reached = spike_commits(e, sym["test_end"], 400 + 4 * length)
    start = next(k for k, c in enumerate(commits) if c[0] == sym["test_start"])
    # register state at test_start: replay all writes before it
    xs, fs, csr = [0] * 32, [0] * 32, {"fflags": 0, "frm": 0}
    for _, _, ws in commits[:start]:
        for w in ws:
            if w[0].startswith("x"):
                xs[int(w[0][1:])] = w[1]
            elif w[0].startswith("f"):
                fs[int(w[0][1:])] = w[1]
            elif w[0] == "c1_fflags":
                csr["fflags"] = w[1]
            elif w[0] == "c2_frm":
                csr["frm"] = w[1]
            elif w[0] == "c3_fcsr":
                csr["fflags"], csr["frm"] = w[1] & 31, (w[1] >> 5) & 7
    lines = []
    for addr, data in elf_segments(e):
        lines.append(f"mem {addr:x} {data.hex()}")
    lines += [f"x {k} {v:x}" for k, v in enumerate(xs)]
    lines += [f"f {k} {v:x}" for k, v in enumerate(fs)]
    lines.append(f"fcsr {csr['fflags']:x} {csr['frm']:x}")
    lines.append(f"start {sym['test_start']:x}")
    for pc, insn, ws in commits[start:]:
        parts = [f"commit {pc:x} {insn:x}"]
        for w in ws:
            if w[0] == "st":
                parts.append(f"st {w[1]:x} {w[2]} {w[3]:x}")
            elif w[0][0] in "xf" and w[0][1:].isdigit():
                parts.append(f"{w[0][0]} {w[0][1:]} {w[1]:x}")
            elif w[0] in ("c1_fflags", "c2_frm", "c3_fcsr"):
                parts.append(f"{w[0][3:]} {w[1]:x}")
        lines.append(" ".join(parts))
    # without `end`, the checker only compares the commits before the trap
    if reached:
        lines.append(f"end {sym['test_end']:x}")
    path = os.path.join(workdir, f"t{seed}.trace")
    open(path, "w").write("\n".join(lines) + "\n")
    return path, len(commits) - start, reached


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", default="0:20", help="range a:b")
    ap.add_argument("--length", type=int, default=300)
    ap.add_argument("--keep", help="directory to keep generated files in")
    args = ap.parse_args()
    a, b = map(int, args.seeds.split(":"))
    run(["lake", "build", "usertest"], cwd=ROOT)
    exe = os.path.join(ROOT, ".lake", "build", "bin", "usertest")
    workdir = args.keep or tempfile.mkdtemp(prefix="rv64diff-")
    os.makedirs(workdir, exist_ok=True)
    print(f"difftest: seeds {a}..{b - 1}, {args.length} random instructions each, files in {workdir}",
          flush=True)
    bad, total, traps = 0, 0, 0
    for seed in range(a, b):
        path, n, reached = trace(seed, args.length, workdir)
        r = subprocess.run([exe, path], capture_output=True, text=True)
        total += n
        traps += not reached
        status = ("ok" if reached else "ok-before-spike-trap") if r.returncode == 0 else "MISMATCH"
        print(f"[{seed - a + 1}/{b - a}] seed {seed}: {n} commits {status} {r.stdout.strip().splitlines()[-1] if r.stdout.strip() else ''}",
              flush=True)
        if r.returncode != 0:
            bad += 1
            print(r.stdout[-3000:], r.stderr[-2000:], flush=True)
    print(f"difftest summary: {b - a} programs, {total} commits, {bad} failing, "
          f"{traps} programs trapped in Spike (prefix checked)", flush=True)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()

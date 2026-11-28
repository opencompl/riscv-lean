#!/usr/bin/env python3
"""Compare which encodings RV64.User's decoder accepts with LLVM's RISC-V disassembler.

Random 32-bit words (random fields under every major opcode) and random 16-bit words are decoded by
`lake exe decodetest` and by `llvm-mc --disassemble`. Disagreements are grouped by
(opcode, funct3) and printed with examples. Encodings LLVM accepts that are outside a user-mode
model (privileged instructions, CSRs other than fflags/frm/fcsr) are expected differences and listed
separately.

    Test/decode_fuzz.py [count]
"""
import collections
import os
import random
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MATTR = "+m,+a,+f,+d,+c,+zicsr,+zifencei,+zba,+zbb,+zbs,+zbkb,+zicond"
LLVM_MC = shutil.which("llvm-mc") or "/opt/homebrew/opt/llvm/bin/llvm-mc"
OPCODES = [0x37, 0x17, 0x6F, 0x67, 0x63, 0x03, 0x23, 0x13, 0x1B, 0x33, 0x3B, 0x0F, 0x73, 0x2F,
           0x07, 0x27, 0x43, 0x47, 0x4B, 0x4F, 0x53]


def words(n, rng):
    out = []
    for _ in range(n):
        if rng.random() < 0.3:
            h = rng.getrandbits(16)
            if h & 3 == 3:
                h &= ~1
            out.append(f"{h:04x}")
        else:
            w = rng.getrandbits(32) & ~0x7F | rng.choice(OPCODES)
            # bias funct7 towards values that are used, so that valid encodings are common
            if rng.random() < 0.7:
                f7 = rng.choice([0x00, 0x01, 0x20, 0x05, 0x04, 0x07, 0x10, 0x14, 0x24, 0x30, 0x34,
                                 0x2C, 0x2D, 0x0C, 0x0D, 0x50, 0x51, 0x60, 0x61, 0x68, 0x69, 0x70,
                                 0x71, 0x78, 0x79, 0x20, 0x21, 0x10, 0x11, 0x14, 0x15, 0x08, 0x09])
                w = (w & 0x01FFFFFF) | f7 << 25
            out.append(f"{w:08x}")
    return out


def llvm_valid(ws):
    lines = []
    for w in ws:
        b = bytes.fromhex(w)[::-1]
        lines.append(" ".join(f"0x{c:02x}" for c in b))
    r = subprocess.run([LLVM_MC, "--disassemble", "-triple=riscv64", f"-mattr={MATTR}"],
                       input="\n".join(lines) + "\n", capture_output=True, text=True)
    bad = {int(m.group(1)) - 1 for m in re.finditer(r"<stdin>:(\d+):\d+: warning: invalid instruction",
                                                   r.stderr)}
    asm = [l.strip() for l in r.stdout.splitlines() if l.startswith("\t")]
    valid = [k not in bad for k in range(len(ws))]
    text, it = [], iter(asm)
    for v in valid:
        text.append(next(it) if v else "")
    return valid, text


def expected(asm):
    """LLVM-valid encodings that a user-mode model legitimately rejects."""
    m = asm.split()[0] if asm else ""
    if m in ("mret", "sret", "wfi", "sfence.vma", "dret", "uret", "hfence.gvma", "hfence.vvma",
             "unimp", "c.unimp"):
        return True
    return False


def model_expected(w):
    """Encodings the model decodes but LLVM rejects, deliberately: fences with nonzero reserved
    fields (Sail decodes and ignores them) and floating-point instructions with the reserved rounding
    modes 5/6 (decoded, then illegal at execution, as in Sail)."""
    if len(w) != 8:
        return None
    x = int(w, 16)
    op, f3 = x & 0x7F, x >> 12 & 7
    if op == 0x0F:
        return "fence-reserved-fields"
    if op in (0x43, 0x47, 0x4B, 0x4F, 0x53) and f3 in (5, 6):
        return "fp-reserved-rm"
    return None


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    rng = random.Random(0)
    subprocess.run(["lake", "build", "decodetest"], cwd=ROOT, check=True, capture_output=True)
    ws = words(n, rng)
    ours = subprocess.run([os.path.join(ROOT, ".lake/build/bin/decodetest")], capture_output=True,
                          text=True, input="\n".join(ws) + "\n").stdout.splitlines()
    valid, text = llvm_valid(ws)
    groups = collections.defaultdict(list)
    exp = collections.Counter()
    agree = 0
    for w, o, v, t in zip(ws, ours, valid, text):
        mine = o.startswith("1")
        if mine == v:
            agree += 1
            continue
        if v and not mine and expected(t):
            exp[t.split()[0]] += 1
            continue
        if mine and not v and model_expected(w):
            exp[model_expected(w)] += 1
            continue
        x = int(w, 16)
        key = ("c" + str(x & 3) + "." + str(x >> 13 & 7)) if len(w) == 4 else \
            f"op={x & 0x7F:#04x} f3={x >> 12 & 7}"
        groups[(key, "llvm-only" if v else "model-only")].append((w, t or o))
    print(f"decode_fuzz: {n} words, {agree} agree, {sum(exp.values())} expected "
          f"differences {dict(exp)}, {sum(len(g) for g in groups.values())} unexplained")
    for (key, side), ex in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        print(f"  {side:10} {key:16} {len(ex):6}  e.g. " + "; ".join(f"{w}: {t[:60]}" for w, t in ex[:3]))


if __name__ == "__main__":
    main()

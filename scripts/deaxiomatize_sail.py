#!/usr/bin/env python3
"""Patch a checkout of sail-riscv-lean so that its floating-point primitives are definitions
instead of axioms.

Copies `SoftFloat/Core.lean` and `SoftFloat/Sail.lean` into the checkout (as
`LeanRV64D/SoftFloatCore.lean` / `LeanRV64D/SoftFloatSail.lean`, so the package needs no new
dependency) and replaces every `axiom riscv_… : T` in `LeanRV64D/RiscvExtras.lean` by
`def riscv_… : T := SoftFloat.Sail.riscv_…`.

    scripts/deaxiomatize_sail.py <sail-riscv-lean checkout> [--stub-platform] [--computable]

--stub-platform  also define the remaining 8 platform axioms (terminal I/O, LR/SC reservation,
                 random bits, experimental extensions) with trivial stubs; note that the
                 reservation stubs make every `sc` fail.
--computable     also remove the generated `noncomputable` markers. As of sail-riscv-lean
                 11d8fa21 with Lean 4.32.2, all modules then compile except `InstsEnd` (and what
                 depends on it): the `instruction` type has 353 constructors with fields, more
                 than the Lean runtime's constructor-tag limit (`LeanMaxCtorTag` = 243).
"""
import argparse
import glob
import os
import re
import shutil

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

STUBS = {
    "axiom plat_term_write {α} : α → SailM Unit":
        "def plat_term_write {α} : α → SailM Unit := fun _ => pure ()",
    "axiom plat_term_read : Unit → SailM String":
        'def plat_term_read : Unit → SailM String := fun _ => pure ""',
    "axiom load_reservation : Arch.pa → Nat → SailM Unit":
        "def load_reservation : Arch.pa → Nat → SailM Unit := fun _ _ => pure ()",
    "axiom match_reservation : Arch.pa → Bool":
        "def match_reservation : Arch.pa → Bool := fun _ => false",
    "axiom cancel_reservation : Unit → SailM Unit":
        "def cancel_reservation : Unit → SailM Unit := fun _ => pure ()",
    "axiom valid_reservation : Unit → Bool":
        "def valid_reservation : Unit → Bool := fun _ => false",
    "axiom get_16_random_bits : Unit → SailM (BitVec 16)":
        "def get_16_random_bits : Unit → SailM (BitVec 16) := fun _ => pure 0",
    "axiom sys_enable_experimental_extensions : Unit → Bool":
        "def sys_enable_experimental_extensions : Unit → Bool := fun _ => false",
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("checkout")
    ap.add_argument("--stub-platform", action="store_true")
    ap.add_argument("--computable", action="store_true")
    args = ap.parse_args()
    pkg = os.path.join(args.checkout, "LeanRV64D")
    shutil.copyfile(os.path.join(ROOT, "SoftFloat/Core.lean"), os.path.join(pkg, "SoftFloatCore.lean"))
    sail = open(os.path.join(ROOT, "SoftFloat/Sail.lean")).read()
    open(os.path.join(pkg, "SoftFloatSail.lean"), "w").write(
        sail.replace("import SoftFloat.Core", "import LeanRV64D.SoftFloatCore"))

    p = os.path.join(pkg, "RiscvExtras.lean")
    s = open(p).read()
    s = s.replace("import LeanRV64D.Defs", "import LeanRV64D.Defs\nimport LeanRV64D.SoftFloatSail", 1)
    s, n = re.subn(r"^axiom (riscv_\w+) : (.*)$",
                   lambda m: f"def {m.group(1)} : {m.group(2)} := SoftFloat.Sail.{m.group(1)}", s,
                   flags=re.M)
    print(f"floating-point axioms replaced: {n}")
    if args.stub_platform:
        for a, b in STUBS.items():
            assert a in s, f"not found: {a}"
            s = s.replace(a, b)
        print(f"platform axioms stubbed: {len(STUBS)}")
    open(p, "w").write(s)
    left = re.findall(r"^axiom (\S+)", s, flags=re.M)
    print(f"axioms left in RiscvExtras.lean: {left}")

    if args.computable:
        n = 0
        for f in glob.glob(os.path.join(pkg, "**/*.lean"), recursive=True):
            t = open(f).read()
            u = t
            for kw in ("section", "def", "instance", "abbrev"):
                u = u.replace(f"noncomputable {kw}", kw)
            if u != t:
                n += 1
                open(f, "w").write(u)
        print(f"files with noncomputable removed: {n}")


if __name__ == "__main__":
    main()

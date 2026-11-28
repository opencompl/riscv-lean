#!/usr/bin/env bash
# Regenerate the machine code used in Examples/MaxAdd.lean (needs Homebrew LLVM).
set -eu
cd "$(dirname "$0")"
CLANG=${CLANG:-/opt/homebrew/opt/llvm/bin/clang}
for v in "gc rv64gc" "zb rv64gc_zba_zbb"; do
  read -r name march <<<"$v"
  "$CLANG" --target=riscv64-unknown-elf -march="$march" -mno-relax -O2 -c f.c -o "f_$name.o"
  llvm-objdump -d -M no-aliases "f_$name.o" | sed -n '/<f>:/,$p'
  llvm-objcopy -O binary --only-section=.text "f_$name.o" "f_$name.bin"
  python3 -c "import sys; print('code' + sys.argv[1].upper(), ': [' + ', '.join(f'0x{c:02x}' for c in open(sys.argv[2], 'rb').read()) + ']')" "$name" "f_$name.bin"
  rm -f "f_$name.o" "f_$name.bin"
done

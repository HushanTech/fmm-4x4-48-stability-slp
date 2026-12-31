#!/usr/bin/env bash
set -euo pipefail
cd r10_codex
python3 -B build.py init
sed '/^int main/,$d' ../r07_pi/slp_flip.cpp >work/pool.hpp
g++ -march=native -O3 -std=c++17 basis.cpp -o work/basis
work/basis 101 64 < work/start > work/shear.out 2>work/shear.log
cat work/shear.log

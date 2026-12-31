set -euo pipefail
python3 -B r10_codex/lean_src.py trial
cd r10_codex/work
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
lean --version | cut -d, -f1
time timeout 45 lean -j1 -s32768 Example.lean > trial.log

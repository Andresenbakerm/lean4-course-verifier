#!/usr/bin/env bash
set -euo pipefail

# One-time initializer: populates /cache/elan and /cache/repo (Terence Tao's Analysis I + Mathlib `.olean`s)
# on a local SSD/NVMe host mount (e.g. /var/cache/lean4-course-verifier/tao-cache).

mkdir -p /cache/elan /cache/repo

if [[ ! -x /cache/elan/bin/elan ]]; then
  echo "=== Installing elan into /cache/elan ==="
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | ELAN_HOME=/cache/elan sh -s -- -y --default-toolchain none --no-modify-path
fi

export ELAN_HOME=/cache/elan
export PATH="/cache/elan/bin:${PATH}"

if [[ ! -d /cache/repo/.git ]]; then
  echo "=== Cloning teorth/analysis (UCLA) into /cache/repo ==="
  git clone --depth 1 https://github.com/teorth/analysis.git /cache/repo
fi

cd /cache/repo
TOOLCHAIN=$(tr -d '\r\n' < lean-toolchain)
echo "=== Installing Lean toolchain: ${TOOLCHAIN} ==="
elan toolchain install "$TOOLCHAIN"

echo "=== Fetching prebuilt Mathlib .olean cache (lake exe cache get!) ==="
lake exe cache get!

echo "=== Building Analysis base modules (lake build Analysis.Section_2_1) ==="
lake build Analysis.Section_2_1

chmod -R a+rX /cache/elan /cache/repo

echo "=== TAO ANALYSIS CACHE READY ==="
du -sh /cache/elan /cache/repo

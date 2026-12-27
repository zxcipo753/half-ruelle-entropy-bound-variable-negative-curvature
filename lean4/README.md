# The half-Ruelle entropy bound for quantum limits in variable negative curvature

Qian Peng and Peiwei Wu  
Sole corresponding author Qian Peng <qianpeng@student.unimelb.edu.au>

[Manuscript](https://doi.org/10.5281/zenodo.25679154) · L272 · `paper_complete: false`

## What is proved

[fixedOperatorKS](Ruelle/EndToEnd.lean) proves two conclusions for specified operators on a complete complex inner product space. For every admissible score the observed word occupations converge to a nonpositive mean. The supremum of finite-partition entropy rates satisfies

> ENNReal.ofReal ((∫ x, j 1 x ∂μ) / 2) ≤ ks μ f.

The proof uses a common unitary evolution, cutoff, state and symbol map across alphabets. It assumes a word bound, exterior estimates, one-letter limits and smoothing data. The analytic construction of those inputs from geometric quasimodes remains open in this formalization. See [SCOPE.md](SCOPE.md) for the differences from the manuscript.

[Hilbert](Ruelle/Hilbert.lean) gives the fixed-operator strip, interpolation and score theorems. [Separation](Ruelle/Separation.lean) shows that even the entire family of score conclusions can hold when dispersion fails for the same operators. [Reset](Ruelle/Reset.lean) tests the rank-one reset directly in complex ℓ¹. [Example](Ruelle/Example.lean) supplies a positive-entropy instance of the forward proof.

## Verification

The [receipt](verification.json) records the Lean version, Mathlib revision, inputs, per-theorem dependencies, export hashes, stage commands and results. [Audit.lean](Audit.lean) queries every theorem. [Statements.lean](Statements.lean) checks the signatures and prints key definitions. The [statement log](evidence/statements.log) records the elaborated types. The project has a Linux-only verification script.

On a copy placed at the indicated worker directory, use the configured SSH alias `WORKER_HOST`. The worker needs the pinned toolchain, Mathlib cache, leanchecker, lean4export, leanchecker-paranoid, nanoda_bin, Python 3 and xz. Ensure the toolchain is on the worker's PATH.

```sh
ssh WORKER_HOST 'cd /root/lean_work/L272_PUB94_P0FIX && CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=4 LAKE_JOBS=4 RAYON_NUM_THREADS=4 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 taskset -c 4-11 nice -n 15 bash verify.sh'
```

The script moves existing project output to a temporary backup and keeps the dependency cache. It checks the build options of every module, runs the two strict drivers, replays every local module, exports every named theorem and definition, and checks the same stream with the default kernel and Nanoda. The hard allowlist contains only `propext`, `Classical.choice` and `Quot.sound`. The finite Python suite is a separate diagnostic.

For a read-only integrity check, run `shasum -a 256 -c SHA256SUMS` in the bundle. The uncompressed stream digest is in `evidence/export.sha256`. The four external manuscript digests in `manuscript.sha256` refer to the separate source tree.

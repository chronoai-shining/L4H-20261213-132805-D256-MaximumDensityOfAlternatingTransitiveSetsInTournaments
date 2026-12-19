# Sign minors of alternating transitive six-sets

For three sign columns, the two signs relative to each column’s first entry encode its type up to complementation. Lean verifies that the squared integer determinant is 16 when all three types differ and zero otherwise. The proof expands the determinant and checks all nine-bit assignments in the Lean kernel. [Written counting argument](https://github.com/lean4human/L4H-20261213-132805-D256-MaximumDensityOfAlternatingTransitiveSetsInTournaments/issues/4#issuecomment-7683979682)

For lists of length six satisfying the frozen predicate, the even and odd positions in the witness order enumerate the two colour classes. The cross-arc sign matrix in those orders has ones on and above the diagonal and negative ones below it. Its determinant is 4. Permutations within either class and interchange of the two classes preserve the squared determinant. The unrestricted six-vertex density upper bound remains open. [Sikora and Kuc, Question 9.2(b)](https://arxiv.org/pdf/2612.14000v1#page=14)

## Replay

Run from this repository’s root after setting up the pinned Lean environment.

```sh
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH)
build_dir=$(mktemp -d)
cp lean/targets/proposition/Target.lean research/six-vertex-minors/SixVertexMinors.lean "$build_dir/"
cd "$build_dir"
export LEAN_PATH="$PWD:$mathlib_path"
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true -o Target.olean Target.lean &&
  lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true SixVertexMinors.lean
```

Codex formalized the determinant criterion and its application to the frozen predicate. The mathematical reduction is credited to the discussion linked above. Original additions are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)

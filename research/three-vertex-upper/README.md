# The three-vertex case of Sikora and Kuc’s density question

Lean verifies both asymptotic bounds for the three-vertex specialization of the frozen statement. For n vertices and any two-coloured tournament, its alternating transitive triple count A satisfies 24A ≤ n³−n for odd n and 24A ≤ n³−4n for even n. For the asymptotic upper bound in the target, the proof takes N=k+3. The earlier fair-colouring formalization supplies the lower bound. [Sikora and Kuc, Question 9.2(b)](https://arxiv.org/pdf/2612.14000v1#page=14) · [Earlier Lean proof of approachability](https://github.com/lean4human/L4H-20261213-132805-D256-MaximumDensityOfAlternatingTransitiveSetsInTournaments/issues/4#issuecomment-7794424485)

The upper bound formalizes AlyciaBHZ’s written argument. Sort the opposite-colour degrees for each colour separately. For same-colour endpoints, the tournament orientation selects one of the two ordered differences of their neighbourhoods. The sum of their sizes counts each opposite-colour vertex by the product of its cross-degree and its complementary cross-degree. After sorting, the difference of their sizes is the degree difference. Summing the resulting bound and completing squares gives the leading expression. For even n the doubled square centres are odd, so each squared residual is at least one. [Written upper bound](https://github.com/lean4human/L4H-20261213-132805-D256-MaximumDensityOfAlternatingTransitiveSetsInTournaments/issues/2)

The proof connects the matrix count to the frozen sorted-list definition by choosing a transitive order for each counted list and preserving its three vertices under the colour partition. The upper bound for all lengths remains open.

## Replay

Use the repository’s pinned Mathlib environment and run from its root.

```sh
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH)
build_dir=$(mktemp -d)
cp lean/targets/proposition/Target.lean research/three-vertex-upper/*.lean "$build_dir/"
cd "$build_dir"
export LEAN_PATH="$PWD:$mathlib_path"
for module in Target Approachability ThreeVertexBoundArithmetic ThreeVertexPairCounts ThreeVertexFrozenBridge; do
  lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
done
lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true ThreeVertexSpecialization.lean
```

Codex formalized and verified the upper bound, its finite counting bridge and the target specialization. Original additions are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)

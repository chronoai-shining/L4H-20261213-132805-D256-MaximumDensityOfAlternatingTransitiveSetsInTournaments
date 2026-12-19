# Moments for alternating sets in ordered tournaments

Fix a transitive tournament profile. Sample m independent uniform positions in [0,1] and orient each pair from the lower position to the higher one. Given its position x, assign a vertex red with probability (1+t u(x))/2, independently of the other colours. Assume u is bounded and |t|‖u‖∞≤1. Let Pₘ(t) be the probability that the sampled transitive order alternates.

For a cut c define h_c(x)=1 when x≤c and −1 otherwise. With independent uniform cuts C₁,…,Cᵣ, put

‖Zᵣ‖ₚᵖ = E[(∫₀¹ u(x) ∏ⱼ h_(Cⱼ)(x) dx)ᵖ]

for even p, including the empty product when r=0. The exact finite expansion is

2^(m−1) Pₘ(t) = 1 + Σ_{k=1}^{⌊m/2⌋} (−1)^k binom(m,2k) t^(2k) ‖Z_(m−2k)‖_(2k)^(2k).

To see this, expand the products for the two choices of starting colour and average. A subset of size 2k of the labelled vertices survives. Write their sorted positions z₁<⋯<z_(2k). Their successive ranks among the selected positions contribute parity k, since (2k)(2k−1)/2 is congruent to k modulo two. Each other vertex at c contributes once for every selected position to its right, producing ∏ᵢ h_c(zᵢ). The cuts are the unselected vertices. Condition on them and integrate the selected positions independently. Since the integrand is symmetric in those positions, the contribution factors into the displayed even moment. There are binom(m,2k) choices of the subset.

Thus the second derivative of the normalized probability at zero is −m(m−1) E[Z_(m−2)²]. For m≥3 it is strictly negative for each bounded perturbation u that is nonzero almost everywhere on some set of positive measure. Indeed (c₁,…,cᵣ)↦Zᵣ is continuous, by bounding the changed integrand over the intervals between old and new cuts. If the second moment vanishes, Zᵣ vanishes everywhere by continuity and full support of the independent cuts. Taking all but one of the cuts at 1 then shows that every indefinite integral of u from 0 vanishes. For m=2 the expansion reduces to 1−t²(∫u)².

Lean checks the finite moment factorization, including nonnegativity of the unsigned coefficients for any finite set of positions and independently sampled cuts. The continuous probability expansion and its local consequence are the written argument above. The global inequality for arbitrary tournaments and the upper bound at length six remain open here. The earlier thread proves a global bound for even lengths with acyclic cross arcs and a more general class of switched matrices. [Sikora and Kuc, Question 9.2(b)](https://arxiv.org/abs/2612.14000v1) · [Earlier even-length theorem](https://github.com/lean4human/L4H-20261213-132805-D256-MaximumDensityOfAlternatingTransitiveSetsInTournaments/issues/4#issuecomment-7683979682)

## Replay

With the repository’s pinned Mathlib environment installed, run this from the repository root.

```sh
mathlib_path=$(cd lean/environment && lake env printenv LEAN_PATH)
LEAN_PATH="$mathlib_path" lean +leanprover/lean4:v4.35.0 --trust=0 -DwarningAsError=true \
  research/alternating-profile-moments/AlternatingMoments.lean
```

Codex developed and checked the calculation. Original additions are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)

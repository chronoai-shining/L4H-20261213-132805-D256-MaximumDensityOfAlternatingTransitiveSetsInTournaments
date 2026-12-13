# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximum density of alternating transitive sets in two-coloured tournaments

## Original statement

    Let $(T,c)$ be a tournament on $n$ vertices with a vertex colouring $c:V(T)\to\{B,R\}$. A set of $m$ vertices is transitive if it admits an order $x_1,\ldots,x_m$ in which $x_i\to x_j$ whenever $i<j$. The arcs determine this order uniquely. The set is alternating if $c(x_i)\ne c(x_{i+1})$ for every $1\le i<m$. Either colour may come first.
    
    Write $\operatorname{alt}_m(T,c)$ for the number of these sets and, for $n\ge m$, let
    $$
    \delta_m(T,c)=\frac{\operatorname{alt}_m(T,c)}{\binom{n}{m}}.
    $$
    
    **Question 9.2(b).** Is the maximum limiting density of alternating transitive $m$-sets in 2-coloured tournaments equal to $2^{1-m}$ for every $m$?
    
    Equivalently, for each fixed integer $m\ge 1$ and each $\varepsilon>0$, the question asks whether both of the following hold.
    
    - **Upper bound.** For all sufficiently large $n$, every such $(T,c)$ on $n$ vertices satisfies $\delta_m(T,c)\le 2^{1-m}+\varepsilon$.
    - **Approachability.** For all sufficiently large $n$, some such $(T,c)$ on $n$ vertices satisfies $\delta_m(T,c)\ge 2^{1-m}-\varepsilon$.
    
    For approachability, take a transitive tournament and give each vertex an independent fair colour. Each fixed $m$-set has two alternating colour words out of $2^m$, so the expected density is $2^{1-m}$. At least one colouring attains density at least this large for every $n\ge m$.

## Source or original work

    Witold Sikora and Piotr Kuc, A Parity Identity for Tournaments and the Inducibility of Carousels, arXiv:2612.14000v1, 8 December 2026. Question 9.2(b) appears in Section 9.3 on PDF page 14. The definitions are in Section 1.4 on PDF page 3, with the counting notation on page 4.

## Definitions and assumptions

    Fix a positive integer $m$ before letting the number of vertices $n$ tend to infinity. The density is defined for $n\ge m$.

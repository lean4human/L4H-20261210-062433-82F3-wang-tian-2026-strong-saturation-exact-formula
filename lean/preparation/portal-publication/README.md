# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wang–Tian Conjecture 1 on the exact saturation extremum for strongly connected digraphs

## Original statement

    For a positive integer $k$, let $\mathcal D_k$ be the family of $k$-strongly connected digraphs. A digraph is $\mathcal D_k$-saturated if it contains no member of $\mathcal D_k$ as a subdigraph and adding any one missing arc creates such a subdigraph. Let $\operatorname{ex}(n,\mathcal D_k)$ be the maximum number of arcs attained by an $n$-vertex $\mathcal D_k$-saturated digraph.
    
    Is it true that for every positive integer $k$ there is a threshold $N=N(k)\in\mathbb N$ such that for every $n\in\mathbb N$ with $n\ge N$ the following exact equality holds?
    
    $$\operatorname{ex}(n,\mathcal D_k)=\frac{3}{2}\left(k-\frac{4}{3}\right)(n-k+1)+\binom{n}{2}.$$

## Source or original work

    Qinglin Wang and Yingzhi Tian, Extremal Problems for the Family of k-Strongly Connected Digraphs, arXiv:2605.01269v1, 2 May 2026. DOI 10.48550/arXiv.2605.01269. §4, Conjecture 1, printed and PDF p. 13 (“For sufficiently large n”). Restated in the abstract (p. 1) and at the close of §1 (p. 3). The digraph conventions, vertex-strong connectivity and saturation are defined in §1, pp. 2–3.

## Definitions and assumptions

    Digraphs are finite, with no loops or parallel arcs. Two opposite arcs between distinct vertices may both be present. A subdigraph may use any vertex subset and any subset of arcs on those vertices. A separator is a set of vertices whose deletion leaves a digraph that is not strongly connected or has exactly one vertex. A nonempty digraph is $k$-strongly connected when the minimum separator size is at least $k$. The equality is evaluated in $\mathbb Q$, with no rounding or congruence condition on $n$.

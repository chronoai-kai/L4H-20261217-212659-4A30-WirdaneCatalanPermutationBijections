# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Explicit bijections for Wirdane’s Catalan permutation families

## Original statement

    For every integer $n\ge 1$ and $0\le k\le n$, prove that identity, reversal, complement, and reverse-complement restrict to bijections from $S'_{n,k}(312)$ to $S'_{n,k}(312)$, $S'_{n,k}(213)$, $S'_{n,k}(132)$, and $S'_{n,k}(231)$, respectively. For each map $f_\tau$ with target pattern $\tau$, prove that
    
    $$
    \operatorname{st}_{\tau}(f_\tau(\pi))=\operatorname{inv}(\pi)
    \qquad(\pi\in S'_{n,k}(312)).
    $$

## Source or original work

    Wirdane Youssouf, Combinatorial Study of the q-Catalan Triangle and Its Generalizations, arXiv 2605.14682v1, 14 May 2026. Section 3, Theorem 3.5, p. 4, and Section 9, item (2), p. 9.

## Definitions and assumptions

    For a pattern $\tau$, $S'_{n,k}(\tau)$ consists of permutations of $\{1,\ldots,n\}$ that avoid $\tau$ and satisfy the position bound from Definition 3.1. Avoidance means that no triple at increasing positions has relative ranks $\tau$. For $312$ and $132$, the maximum and minimum, respectively, must be at a position at most $k+1$. For $213$ and $231$, the maximum and minimum, respectively, must be at a position at least $n-k$.
    
    For $1\le i\le n$, reversal is $R(\pi)_i=\pi_{n+1-i}$ and complement is $C(\pi)_i=n+1-\pi_i$. Reverse-complement is $C\circ R$. The statistic $\operatorname{st}_{\tau}$ counts inversions for $312$ and $231$ and coinversions for $213$ and $132$. An inversion is a pair $a<b$ with $\pi_a>\pi_b$, and a coinversion is a pair $a<b$ with $\pi_a<\pi_b$.

## Source attribution

Authors: Wirdane Youssouf

Location: Section 3, Theorem 3.5, p. 4, and Section 9, item (2), p. 9.

Wirdane Youssouf defined the cumulative families, stated the statistic classification in Theorem 3.5, and requested a bijective proof in Section 9. Version 1 points to [13] for the symmetries and lists that follow-up as in preparation.

Previous manuscript commit: `fe18bf75d7b0017d65277255512f8ff069a1c224`

## 中文题面

证明对任意整数 $n\ge 1$ 和 $0\le k\le n$，恒等映射、反序、补值、反序后补值分别限制为从 $S'_{n,k}(312)$ 到 $S'_{n,k}(312)$、$S'_{n,k}(213)$、$S'_{n,k}(132)$、$S'_{n,k}(231)$ 的双射。对每个目标模式为 $\tau$ 的映射 $f_\tau$，证明

$$
\operatorname{st}_{\tau}(f_\tau(\pi))=\operatorname{inv}(\pi)
\qquad(\pi\in S'_{n,k}(312)).
$$

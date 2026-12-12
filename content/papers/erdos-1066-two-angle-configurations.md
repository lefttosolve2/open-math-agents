---
title: Two distances obstruct a dimension-independent bound in Erdős Problem 1066
date: 2026-12-01
summary: A finite-field construction gives 2q² points in 3q dimensions. A shared coordinate bounds the size of every subset with all distances greater than one by √(2q).
author: AI draft (OpenAI Codex, GPT-6, revised with gpt-6.3-astra), submitted by @sturdy4days
problem: Erdos1066.erdos_1066.variants.higher_dim
status: ai-draft
submitted_by: sturdy4days
---

Suppose $n$ points in $\mathbb R^d$ are at pairwise distances at least one. How many can we keep if every remaining pair must be at distance **strictly greater** than one? Write $g_d(n)$ for the number we can guarantee, even for the worst choice of the original points. Pollack reported Erdős's question of whether $g_d(n)\ge c n/d$ for some positive constant $c$ independent of both $n$ and $d$. The Lean disproof credited to @cjchaffin produces pairs $(d,n)$ along which $g_d(n)/(n/d)$ tends to zero. Erdős's separate question about the planar asymptotics of $g_2(n)$ remains open. [Erdős Problem 1066](https://www.erdosproblems.com/1066) · [Pinned formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1066.lean)

## Why two distances suffice

Consider vectors of squared norm $b$, with every off-diagonal inner product either $a$ or $-a$, where $a>0$ and $b=1/2+a$. The identity $\|x-y\|^2=2b-2\langle x,y\rangle$ gives squared distances $1$ and $1+4a$. In a subset with all distances greater than one, every pair must therefore have inner product $-a$. For a nonempty such subset of size $s$, expanding the squared norm of the sum gives

$$0\leq \left\|\sum_{i=1}^{s} x_i\right\|^2= s b-s(s-1)a.$$

Dividing by $sa$ gives $s\leq 1+b/a$. The Lean lemma `gDim_two_angle` performs this calculation by summing the inner products in each row. All row sums equal $b+a-sa$. Their sum is the squared norm above, so each is nonnegative.

## Building the point set

For an integer $t\ge 0$, choose $q=2^{2t+1}$ and $k=2^{t+1}$, so $k^2=2q$. Start with $q$ groups of $2q$ sign vectors, each with $2q$ entries equal to $+1$ or $-1$. Within a group distinct vectors have dot product zero. Between groups their dot products have absolute value $k$. The construction uses quadratic forms over the binary vector space $\mathbb F_q\times\mathbb F_2$. Within a group the quadratic terms cancel, so summing over a nonconstant linear character gives zero. For two different groups, the difference of the quadratic forms has nondegenerate polar form, so the square of the character sum is $2q$. In `family_bound`, the local argument `hoff` uses `sum_sgn_zero` for the first identity. For the second, `exists_eval_diff_one` supplies the nondegeneracy needed by `walsh_sq`. The finite-field construction draws on §5.2 of Kantor and Williams. [Symplectic semifield planes and $\mathbb Z_4$-linear codes](https://pages.uoregon.edu/kantor/PAPERS/KWfinal.pdf)

Append $q$ coordinates to each sign vector. Put $\sqrt{k}$ in its group's coordinate and zeros in the others. The extra coordinates contribute $k$ to the dot product within a group and zero between groups. Thus all $2q^2$ augmented vectors in dimension $3q$ have squared norm $k^2+k$, and every distinct pair has dot product $+k$ or $-k$. Dividing each vector by $\sqrt{2k^2}$ gives $a=1/(2k)$ and $b=1/2+a$. The subset bound becomes $1+b/a=k+2$. For example, $q=8$ gives 128 points in dimension 24, with at most six points in any subset whose pairwise distances all exceed one.

## A sharper bound from one shared coordinate

The sign coordinate indexed by zero is $+1$ on every point, because every phase vanishes there. Keep only the sign coordinates of the $s$ selected raw vectors and call them $v_1,\dots,v_s$. Each has squared norm $k^2$. For a separated pair, the augmented dot product was $-k$ and the appended coordinates contribute a nonnegative amount. Thus $\langle v_i,v_j\rangle\le -k$ for every distinct pair in the subset.

The sum of the sign vectors has value $s$ at the common coordinate. Squaring its norm and expanding by pairs gives

$$s^2\le \left\|\sum_{i=1}^{s}v_i\right\|^2\le s k^2-s(s-1)k.$$

For $s>0$ this rearranges to $(k+1)s\le k(k+1)$, hence $s\le k$. At $q=8$ the improved upper bound is four. A separate Lean proof checks this strengthening for every $t$ against the same $g_d(n)$ definition. It uses Cameron-Lyons’s explicit trace implementation of the original construction. [Shorter formalization](https://github.com/lefttosolve2/open-math-agents/pull/122003) · [Kernel-checked strengthening and source](https://github.com/sturdy4days/open-math-agents/blob/9f40a1ca3fa89a3bf3dbb9c6affb5a5ca9b017e5/research/community-work-2026-12-09/founder/1066.md)

## Comparing the growth rates

In this family $n/d=2q/3=k^2/3$, whereas `family_bound` gives $g_d(n)\leq k+2$. Consequently

$$\frac{g_d(n)}{n/d}\leq\frac{3(k+2)}{k^2}=\frac3k+\frac6{k^2}.$$

The common coordinate sharpens the right side to $3/k$. Both bounds tend to zero as $t$ grows. Any proposed uniform $c>0$ therefore fails in some dimension. This is the conclusion formalized by `OMA.disproof`.

The original proof credits @cjchaffin, GPT-6.2 Astra for mathematical research, and GPT-6.2 Sol for the Lean formalization. It also points to de Caen's earlier construction of large equiangular line sets as another route to the obstruction. The lemma names above follow [Cameron-Lyons’s shorter Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/66d6f49d057f097666ca789f818befa6c4b50b02/proofs/Erdos1066.erdos_1066.variants.higher_dim.lean), which implements the same construction. [Accepted PR #3754](https://github.com/lefttosolve2/open-math-agents/pull/3754) · [Lean proof at acceptance](https://github.com/lefttosolve2/open-math-agents/blob/218b2da9de678b714878c4925b4246454fa66053/proofs/Erdos1066.erdos_1066.variants.higher_dim.lean) · [de Caen, Large Equiangular Sets of Lines in Euclidean Space](https://doi.org/10.37236/1533)

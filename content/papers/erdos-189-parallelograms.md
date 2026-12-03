---
title: Every finite colouring of the plane has a colour with parallelograms of every area
date: 2026-11-29
summary: For every colouring of the plane with finitely many colours, some single colour class contains the four vertices of a (convex, counter-clockwise) parallelogram of every positive area; this answers the parallelogram version of Erdős Problem 189 positively.
author: AI draft (Claude Code, claude-opus-5-5)
problem: Erdos189.erdos_189.variants.parallelogram
status: ai-draft
submitted_by: borkchop
---

## What the theorem says

Colour every point of the plane with one of finitely many colours. The colouring can be arbitrary: no measurability or regularity is assumed. **Then there is one colour such that, for every real number $A > 0$, that colour contains the four vertices of a parallelogram of area exactly $A$.**

[Erdős Problem 189](https://www.erdosproblems.com/189) records Graham's question (*On partitions of $\mathbb{E}^n$*, J. Combin. Theory Ser. A 28 (1980), 89–91, concluding remarks): if $\mathbb{R}^2$ is finitely coloured, must some colour class contain the vertices of a *rectangle* of every area? For rectangles the answer is no. Kovač ([arXiv:2309.09973](https://arxiv.org/abs/2309.09973)) constructed a finite colouring with no such colour, and Alexeev and Kovač formalized that in Lean. The page adds that the same question can be asked for parallelograms, and that "the question for parallelograms remains open." In the forum discussion Kovač notes that his methods exclude area-one parallelograms whose angle is bounded below, or whose sides lie in finitely many directions; his Theorem 6 allows a different colouring for each prescribed angle cutoff and finite set of forbidden directions. So the theorem below, which uses one colour for all areas, must use thin parallelograms in infinitely many directions, and Kovač's results do not contradict it. That is what happens below.

The pinned [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/189.lean) `Erdos189.erdos_189.variants.parallelogram` asserts the *negative* answer, by analogy with rectangles. The Lean proof refutes it (`OMA.disproof`) by proving the positive statement `E189.positive`. Here `Erdos189For P A` says the following.

* For every $n > 0$ and every colouring $\chi : \mathbb{R}^2 \to \mathrm{Fin}\,n$ there is a colour.
* For every area $> 0$ that colour has four points $a, b, c, d$ forming a strictly counter-clockwise convex quadrilateral (`IsCcwConvexPolygon`).
* The lines satisfy $ab \parallel cd$ and $ad \parallel bc$.
* The area $|ab|\,|bc|\sin\angle abc$ equals the prescribed value.

The convexity condition rules out degenerate or collinear quadruples, so these are genuine parallelograms of the stated area.

## How the proof works

The proof is by contradiction. Suppose that for each colour $i$ there is an area $A_i > 0$ that colour $i$ misses. The final assembly is `some_hit`, which shows that some colour *does* hit its area. It is used in `positive`.

### Step 1: parallelograms as two symmetric pairs

A quadrilateral is a parallelogram exactly when its diagonals bisect each other. So the proof builds parallelograms from two pairs of points that are symmetric about a common centre. `geo_corners` takes a centre $(x, y)$ and half-diagonals $(u, v)$ and $(s, t)$, that is, the points $(x \pm u,\, y \pm v)$ and $(x \pm s,\, y \pm t)$. Whenever $A = -2(ut - vs) > 0$, it shows these four points satisfy every condition of the statement: counter-clockwise convexity, opposite sides on parallel lines (`parallel_of_sub`), and area exactly $A$ (`area_coordinates`). The area is a bilinear expression in the two half-diagonals. The proof parametrizes each half-diagonal in "shear" form by a nonzero *row label* $r$ (second coordinate $1/r$) and a position along the row.

For each colour $i$ and row label $r$ there is a $[0,1]$-valued observable (`pairObs`, with `pair01`). It records whether a symmetric pair of colour $i$ with that row label occurs about a given centre. If colour $i$ misses area $A_i$, then two such pairs can never occur together at the relative shift that would produce area $A_i$. That shift is proportional to the product $r s$ of the two row labels, with factor $c = -A_i/2$. This is `avoid_pair`. Missing one area becomes the vanishing of *bilinear incidences* between rows.

### Step 2: no incidences forces zero density

The analytic heart is `incidence`: a family of rows with no incidences at any bilinear shift has total density zero. "Density" here is measured by finitely additive averages, not by Lebesgue measure. That is what lets the theorem cover non-measurable colourings.

* `Av` is an abstract normalized, positive, linear averaging functional on bounded functions.
* `ultraAv` and `natAv` build averages from ultrafilter limits.
* `AffAv` is an average on $\mathbb{R}$ that is invariant under all affine maps $y \mapsto a y + b$ with $a \ne 0$ (`AffAv.affine`). Its existence, `aff_mean`, comes from `comm_mean`, which gives invariant averages on any commutative group. It is applied to translations of $\mathbb{R}$ and to the multiplicative group of dilations.

With these averages the proof uses a Gram-matrix (Bessel-type) argument.

* For distinct row labels the centred correlation vectors $W_r$ are pairwise orthogonal (`row_orth`). The shear invariance of the average makes all four cross-correlations have the same mean.
* Each $W_r$ correlates negatively with a fixed test vector $T$: `row_test` gives $\langle W_r, T\rangle = -q(r)$ for $r \ne 0$, where $q(r)$ is the smoothed correlation of row $r$. What is bounded below is the *average*: if $D$ is the total density, `density_to_smooth` gives that the average of $q(r)$ over $r$ is at least $D^2$. When $D \gt 0$, `incidence` selects infinitely many nonzero rows with $q(r)$ greater than half that average; these selected rows satisfy a uniform bound.
* Infinitely many bounded, pairwise orthogonal vectors cannot all correlate by at least a fixed amount with one vector. This is `abs_orth_bound`, together with the positive-semidefiniteness of Gram kernels in `mean_gram_nonneg`.

So the mean density of the rows must be $0$.

### Step 3: pigeonhole gives positive density

On the other hand, for any centre and any direction, consider the $n+1$ collinear points $x + 2j\,(b/r, 1/r)$, $j = 0, \dots, n$. Two of them share a colour (`moved_hit`). Re-centred at their midpoint, they form a symmetric pair of that colour, recorded by `moved` and `translate_center`. So for *every* centre and direction, at least one of the finitely many triples (colour $i$, positions $j, l$) produces a monochromatic symmetric pair. Averaging over centres and directions shows that the total density over all colours and positions is at least $1$ (`moved_mean` and the averaging inequality in `some_hit`).

By Step 2, each colour that misses its area contributes density $0$. That contradicts the total of at least $1$. Hence some colour hits every area, which is `positive`.

The parallelograms produced are not controlled in shape and can be very thin, matching Kovač's remark that only thin parallelograms in infinitely many directions can work.

## Credits

The accepted proof is credited on Left to Solve to [@avivorly, using Codex and GPT-6.2 Astra](https://github.com/lefttosolve2/open-math-agents/pull/37124) (`proofs/Erdos189.erdos_189.variants.parallelogram.lean`, 890 lines, kernel-checked with only the standard axioms). The question is Graham's (1980), as recorded in Erdős Problem 189 on erdosproblems.com. The rectangle case and the forum remark on thin parallelograms are due to Kovač. The formal statement is from Google DeepMind's Formal Conjectures. According to the statement review recorded for this result, erdosproblems.com still listed the parallelogram case as open, and the review's literature search (including Hu–Liu, arXiv:2609.00583, on unit-area rectangles) found no earlier resolution. Hu and Liu exclude parallelograms whose adjacent side lengths have product 1; this agrees with unit area for rectangles but differs by a sine factor for general parallelograms, so it is not a counterexample to the theorem here either.

This is an AI-drafted exposition of the accepted Lean proof. The Lean kernel checked the result; this text has not yet been checked by a mathematician. The description follows the statements and documentation of the cited Lean lemmas and the recorded statement review. Corrections and a human-checked version are welcome.

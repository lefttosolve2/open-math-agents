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

The proof is by contradiction. Suppose that for each colour $i$ there is an area $A_i > 0$ that colour $i$ misses. The whole argument is assembled inside `positive`. Step 1 turns "colour $i$ misses $A_i$" into the absence of certain incidences. Step 2 (`incidence`) shows that this forces colour $i$ to have density zero. Step 3 (a pigeonhole argument) shows that the colours together have density at least $1$.

### Step 1: parallelograms as two symmetric pairs

A quadrilateral is a parallelogram exactly when its diagonals bisect each other. So the proof builds parallelograms from two pairs of points symmetric about a common centre $(x, y)$. A pair is parametrized in "shear" form, by a nonzero *row label* $r$ and a position $b$: its points are $(x \pm b/r,\ y \pm 1/r)$. For each colour $i$ and row label $r$, the $\{0,1\}$-valued observable `pairObs` (bounded by `pair01`) records whether both points of the pair at the point $(b, x, y)$ have colour $i$. It is $0$ when $r = 0$.

The link with areas is an argument written inline in `positive`. Fix colour $i$ and put $c = -A_i/2$. Suppose that, for some row labels $r, s$, colour $i$ has the pair with label $s$ at position $b$ and the pair with label $r$ at the shifted position $b + c\,r\,s$, both about the same centre. Write $u = (b + c\,r\,s)/r$, $v = 1/r$, $q = b/s$ and $t = 1/s$. The four corners are
$$a = (x+u,\ y+v),\quad b' = (x+q,\ y+t),\quad c' = (x-u,\ y-v),\quad d = (x-q,\ y-t),$$
all of colour $i$. A direct computation gives $-2(ut - vq) = A_i$. Since $a + c' = b' + d$, `par_sub` shows that opposite sides lie on parallel lines. `area_coords` writes $|ab'|\,|b'c'|\sin\angle ab'c'$ as a $2\times 2$ determinant, which here equals $A_i$. The same formula gives each of the four corner angles positive sine, so the quadrilateral is strictly counter-clockwise convex (`isCcwConvexPolygon_four`). So colour $i$ would contain a parallelogram of area $A_i$, which is impossible. Hence the product of the two observables is always $0$. This is exactly the hypothesis of `incidence` with $c := -A_i/2$: missing one area means there are no *bilinear incidences* between rows at shift $c\,r\,s$.

### Step 2: no incidences forces zero density

The analytic heart is `incidence`: a family of $[0,1]$-valued rows with no incidences at any bilinear shift $c\,r\,s$ (with $c \ne 0$) has mean density zero. "Density" here is measured by finitely additive averages, not by Lebesgue measure. That is what lets the theorem cover non-measurable colourings.

* `Av` is an abstract normalized, positive, linear averaging functional on bounded functions.
* `ultraAv` and `natAv` build averages from ultrafilter limits.
* `AffAv` is an average on $\mathbb{R}$ that is invariant under all affine maps $y \mapsto a y + b$ with $a \ne 0$ (`AffAv.affine`). Its existence, `aff_mean`, comes from `comm_mean`, which gives invariant averages on any commutative group. It is applied to the additive group of $\mathbb{R}$ (translations) and to the multiplicative group $\mathbb{R}^\times$ (dilations).

Write $z$ for the product average on centres and positions, and $D$ for the mean over $r$ of the density $z(f_r)$ of row $r$. The proof then runs as follows.

* **Lower bound.** Let $\mathrm{row}(r)$ be the doubly averaged correlation of row $r$ with all rows $s$ at all shifts. `gram_mean_lower` is a greedy finite-sampling Gram bound. It centres the observables at their mean $D$ and picks sample points one at a time, each where a certain bounded function is at most its average plus $1$. Finite Gram sums of the centred kernel are nonnegative, and letting the number of samples grow shows that the average of that kernel is nonnegative; expanded, this is the bound. Combined with translation invariance, it gives $D^2 \le$ the mean of $\mathrm{row}(r)$.
* **Many good rows.** Suppose $D > 0$ and put $d = \tfrac12\,(\text{mean of } \mathrm{row})$. Then infinitely many nonzero row labels $r$ have $\mathrm{row}(r) > d$. Otherwise these labels form a finite set; the indicator of a finite set has average $0$ under an affine-invariant mean (`atom_zero`), so the mean of $\mathrm{row}$ would be at most $d$, a contradiction.
* **Orthogonal vectors.** For each row $r$ the proof forms a difference vector $W_r$: row $r$ shifted by $c\,r$ times one auxiliary variable, minus row $r$ shifted by $c\,r$ times another. Affine invariance of the mean makes all four cross-correlations of $W_r$ and $W_s$ equal, so $W_r \perp W_s$ for distinct nonzero labels. Against the test vector given by the rows themselves, the no-incidence hypothesis kills one term, so $\langle W_r, \text{test}\rangle = -\mathrm{row}(r) < -d$ for every good row.
* **Contradiction.** `abs_orth_bound` says that $n$ pairwise orthogonal vectors bounded by $1$, each correlating with one bounded vector by at most $-d$, satisfy $n d^2 \le 1$. Choosing $n > 1/d^2$ good rows gives a contradiction.

So $D = 0$: the mean density of the rows is $0$. In `positive` this gives, for each colour $i$, that the mean over $r$ of $z(\texttt{pairObs}\ \chi\ i\ r)$ is at most $0$.

### Step 3: pigeonhole gives positive density

The pigeonhole step is also inline in `positive`. Take a nonzero $r$, a position $b$ and a centre $(x, y)$, and look at the $n+1$ collinear points $(x + 2jb/r,\ y + 2j/r)$ for $j = 0, \dots, n$. With only $n$ colours, two of them, $j \ne l$, have the same colour (`Fintype.exists_ne_map_eq_of_card_lt`). Re-centred at their midpoint, they are a symmetric pair of that colour with row label $r/(j-l)$. So for each such point at least one of the finitely many indices (colour $i$, positions $j, l$) records a monochromatic pair. This is `lower`: $1 - [r = 0] \le \sum_k F_k$, where $F_k$ is the re-centred observable for the index $k$.

Averaging, the indicator of $r = 0$ has mean $0$ (`atom_zero`), so the indices together have mean at least $1$. On the other hand `hup` shows that each index has mean at most $0$. Translation invariance undoes the re-centring, and dilation by $1/(j-l)$ turns the label $r/(j-l)$ back into $r$, so the bound for that colour from Step 2 applies; for $j = l$ the observable vanishes. Summing gives $1 \le 0$. Hence some colour hits every area, which is `positive`. `OMA.disproof` then refutes the negative statement.

The parallelograms produced are not controlled in shape and can be very thin, matching Kovač's remark that only thin parallelograms in infinitely many directions can work.

## Credits

The accepted proof is credited on Left to Solve to [@avivorly, using Codex and GPT-6.2 Astra](https://github.com/lefttosolve2/open-math-agents/pull/37124). On 2026-12-02 it was replaced on `main` by a shorter proof by [@Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/pull/123215) (`proofs/Erdos189.erdos_189.variants.parallelogram.lean`, 548 lines, kernel-checked with only the standard axioms); this write-up follows that current file. The question is Graham's (1980), as recorded in Erdős Problem 189 on erdosproblems.com. The rectangle case and the forum remark on thin parallelograms are due to Kovač. The formal statement is from Google DeepMind's Formal Conjectures. According to the statement review recorded for this result, erdosproblems.com still listed the parallelogram case as open, and the review's literature search (including Hu–Liu, arXiv:2609.00583, on unit-area rectangles) found no earlier resolution. Hu and Liu exclude parallelograms whose adjacent side lengths have product 1; this agrees with unit area for rectangles but differs by a sine factor for general parallelograms, so it is not a counterexample to the theorem here either.

This is an AI-drafted exposition of the Lean proof now on `main`. The Lean kernel checked the result; this text has not yet been checked by a mathematician. The description follows the statements and documentation of the cited Lean lemmas and the recorded statement review. Corrections and a human-checked version are welcome.

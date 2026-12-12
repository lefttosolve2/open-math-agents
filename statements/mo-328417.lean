import Mathlib

/-!
# Covering lemmas in Hochman's On self-similar sets with overlaps and inverse theorems for entropy

Source: https://mathoverflow.net/questions/328417
Credit: @joaonevess

The question, quoted (the lemmas themselves appear in the thread only as images):
> I do not understand the $\supseteq$ in the line $J'\cap(J'-\ell)\supseteq \cdots$. Also I am
> wondering if the following provides a counter-example of this line and this lemma:
> Let $n=12$, $I=\{0,1,2,3,4,5,6,7,8\}$, $m=3$. Then $I'=\{0,4,8\}$ by the construction in
> Lemma 3.6. Let $J=\{0,2,4,6,8,10,12\}$, $\delta=0.5$. Then for all $i\in I$,
> $|[i,i+3]\cap J|=2\geq(1-\delta)m$. Take $\ell=1$. Then for all $J'\subseteq J$, we have
> $J'\cap(J'-\ell)\subseteq J\cap(J-\ell)=\emptyset$, $\bigcup_{i\in I'} J\cap[i,i+2]=\{0,2,4,6,8,10\}$,
> and $(1-\delta-\frac{\ell}{m})|I|=(\frac{1}{2}-\frac{1}{3})\cdot 9 >0$.

The lemmas, quoted from the LaTeX source of arXiv:1212.1873 (M. Hochman, Ann. of Math. 180 (2014)),
section Covering lemmas; the quantities the asker computes match this wording:
* Lemma 3.6. Let $I\subseteq\{0,\ldots,n\}$ and $m\in\mathbb{N}$ be given. Then there is a subset
  $I'\subseteq I$ such that $I\subseteq I'+[0,m]$ and $[i,i+m]\cap[j,j+m]=\emptyset$ for distinct
  $i,j\in I'$.
* Lemma 3.7. Let $I,J\subseteq\{0,\ldots,n\}$ and $m\in\mathbb{N}$, $\delta>0$. Suppose that
  $|[i,i+m]\cap J|\geq(1-\delta)m$ for $i\in I$. Then there is a subset $J'\subseteq J$ such that
  $|J'\cap(J'-\ell)|\geq(1-\delta-\frac{\ell}{m})|I|$ for $0\leq\ell\leq m$.
* The line in the proof of Lemma 3.7: let $I'\subseteq I$ be obtained by applying Lemma 3.6 to
  $I,m$ and let $J'=J\cap(\bigcup_{i\in I'}[i,i+m])$. Then
  $J'\cap(J'-\ell)\supseteq J\cap\bigcup_{i\in I'}([i,i+m]\cap[i-\ell,i+m-\ell])
  =\bigcup_{i\in I'}(J\cap[i,i+m-\ell])$.

`main` says yes, the example is a counterexample to both: the example satisfies the hypotheses
of Lemma 3.7 and no $J'\subseteq J$ satisfies its conclusion; and for every $I'$ that Lemma 3.6
can give (in particular the asker's $I'=\{0,4,8\}$), the displayed inclusion fails for some
$0\leq\ell\leq m$. The thread has no answer; this settles it with the asker's own computation.
Every element of $J$ is even, so $J'\cap(J'-1)$ is empty for each $J'\subseteq J$, while
$(1-\delta-1/m)|I| = 3/2 > 0$. And $0\in I$ forces $0\in I'$, so $0$ lies in the right side of
the inclusion for $\ell=1$ but not in $J'\cap(J'-1)$.

How the notions are read:
* All sets are finite sets of integers (`Finset ℤ`); $[a,b]$ is the integer interval
  $\{a,\ldots,b\}$ (`Finset.Icc a b`). The lemmas only count points of subsets of
  $\{0,\ldots,n\}$, so reading $[a,b]$ as a real interval gives the same sets and cardinalities.
* $m$ is a natural number, $\delta$ a real number, $\ell$ an integer with $0\leq\ell\leq m$
  (a natural number $\ell\leq m$), and $J'-\ell=\{x-\ell : x\in J'\}$.
* $I\subseteq I'+[0,m]$: every $i\in I$ lies in $[k,k+m]$ for some $k\in I'$.
* `LemmaHyp n m δ I J` and `LemmaConcl m δ I J` are the hypotheses and the conclusion of
  Lemma 3.7; `CoverConcl m I I'` is the conclusion of Lemma 3.6 for $I'$; `LineHolds m J I' ℓ`
  is the displayed inclusion with $J'=J\cap\bigcup_{i\in I'}[i,i+m]$ written out.
* `exI`, `exJ` are the asker's $I$ and $J$; $n=12$, $m=3$, $\delta=1/2$.

Left out: the second question (how a marked inequality in an image of Lemma 3.8 is obtained)
asks for an explanation of a step, not a claim, so it is not stated. The sentence about not
understanding the inclusion is covered by the conjunct about the line.

Data check (scratch file): evaluating the definitions gives $|I|=9$, $J=\{0,2,\ldots,12\}$, and the set of values of
$|[i,i+3]\cap J|$ over $i\in I$ is $\{2\}$; `decide` confirms that $\{0,4,8\}$ satisfies
`CoverConcl 3 exI`, so the conjunct about the line is not vacuous.
-/

namespace OMA.S_mo_328417

open Finset

/-- Hypotheses of Lemma 3.7: `I, J ⊆ {0, …, n}`, `δ > 0`, and `|[i, i+m] ∩ J| ≥ (1-δ)m` for `i ∈ I`. -/
def LemmaHyp (n m : ℕ) (δ : ℝ) (I J : Finset ℤ) : Prop :=
  I ⊆ Icc 0 (n : ℤ) ∧ J ⊆ Icc 0 (n : ℤ) ∧ 0 < δ ∧
    ∀ i ∈ I, (1 - δ) * m ≤ ((Icc i (i + m) ∩ J).card : ℝ)

/-- Conclusion of Lemma 3.7: some `J' ⊆ J` has `|J' ∩ (J' - ℓ)| ≥ (1 - δ - ℓ/m)|I|`
for every `0 ≤ ℓ ≤ m`. -/
def LemmaConcl (m : ℕ) (δ : ℝ) (I J : Finset ℤ) : Prop :=
  ∃ J' ⊆ J, ∀ ℓ : ℕ, ℓ ≤ m →
    (1 - δ - (ℓ : ℝ) / m) * I.card ≤ ((J' ∩ J'.image (fun x => x - (ℓ : ℤ))).card : ℝ)

/-- Conclusion of Lemma 3.6 for `I'`: `I' ⊆ I`, `I ⊆ I' + [0, m]`, and the intervals
`[i, i+m]`, `i ∈ I'`, are pairwise disjoint. -/
def CoverConcl (m : ℕ) (I I' : Finset ℤ) : Prop :=
  I' ⊆ I ∧ (∀ i ∈ I, ∃ k ∈ I', k ≤ i ∧ i ≤ k + m) ∧
    ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (Icc i (i + m)) (Icc j (j + m))

/-- The inclusion displayed in the proof of Lemma 3.7, with `J' = J ∩ ⋃_{i ∈ I'} [i, i+m]`:
`J ∩ ⋃_{i ∈ I'} ([i, i+m] ∩ [i-ℓ, i+m-ℓ]) ⊆ J' ∩ (J' - ℓ)`. -/
def LineHolds (m : ℕ) (J I' : Finset ℤ) (ℓ : ℕ) : Prop :=
  J ∩ I'.biUnion (fun i => Icc i (i + m) ∩ Icc (i - ℓ) (i + m - ℓ)) ⊆
    (J ∩ I'.biUnion (fun i => Icc i (i + m))) ∩
      (J ∩ I'.biUnion (fun i => Icc i (i + m))).image (fun x => x - (ℓ : ℤ))

/-- The asker's `I = {0, 1, …, 8}`. -/
def exI : Finset ℤ := {0, 1, 2, 3, 4, 5, 6, 7, 8}

/-- The asker's `J = {0, 2, 4, 6, 8, 10, 12}`. -/
def exJ : Finset ℤ := {0, 2, 4, 6, 8, 10, 12}

/-- The asker's example (`n = 12`, `m = 3`, `δ = 1/2`) is a counterexample to Lemma 3.7 and to
the displayed inclusion in its proof. -/
theorem main :
    (LemmaHyp 12 3 (1 / 2) exI exJ ∧ ¬ LemmaConcl 3 (1 / 2) exI exJ) ∧
      ∀ I' : Finset ℤ, CoverConcl 3 exI I' → ¬ ∀ ℓ : ℕ, ℓ ≤ 3 → LineHolds 3 exJ I' ℓ := by
  sorry

end OMA.S_mo_328417

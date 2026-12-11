import Mathlib

/-!
# Intersection of a Weyl divisor with a join curve

Maria Chiara Brambilla, Olivia Dumitrescu, Elisa Postinghel, and Luis José
Santana Sánchez, *Birational geometry of blowups via Weyl chamber
decompositions and actions on curves*, Lemma 4.4.
https://arxiv.org/abs/2410.18008

In coordinates (2.7) and (3.1), the negative intersection of the divisor
indexed by J and τ with the curve sweeping out the join indexed by I and t
is τ − t + 1 − |I ∖ J|. The equality gives the intersection-zero criterion.
When fewer than n + 3 points are blown up, the joins are linear.
-/

namespace OMA.S_arxiv_2410_18008

open scoped BigOperators

def multiplicity {s : ℕ} (I : Finset (Fin s)) (t : ℕ) (i : Fin s) : ℤ :=
  (t : ℤ) + if i ∈ I then 1 else 0

def negativeIntersection {s : ℕ} (n : ℕ) (I J : Finset (Fin s)) (t τ : ℕ) : ℤ :=
  -((τ : ℤ) + 1) * ((I.card : ℤ) + ((n : ℤ) + 1) * t - 1) +
    ∑ i : Fin s, multiplicity J τ i * multiplicity I t i

theorem main : ∀ (n s : ℕ) (_hs : n + 1 ≤ s ∧ s ≤ n + 3)
    (I J : Finset (Fin s)) (t τ : ℕ)
    (_hI : I.card + 2 * t ≤ n) (hJ : J.card + 2 * τ = n)
    (hLinear : s < n + 3 → t = 0 ∧ τ = 0),
    negativeIntersection n I J t τ = (τ : ℤ) - t + 1 - ((I \ J).card : ℤ) ∧
    (negativeIntersection n I J t τ = 0 ↔ ((I \ J).card : ℤ) = (τ : ℤ) + 1 - t) := by
  sorry

end OMA.S_arxiv_2410_18008

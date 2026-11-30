import Mathlib

/-!
# The first pointwise inequality in Bourgain's decoupling proof

Mark Lewko, Decoupling lemma for the Lambda(p) problem, MathOverflow 3901.
https://mathoverflow.net/questions/3901/decoupling-lemma-for-the-lambdap-problem

This is the first displayed estimate in the proof of Lemma 4 on page 235 of
Bourgain's Bounded orthogonal systems and the Lambda(p)-set problem.
For each fixed selector outcome it follows from (3.2), using the sum centered
at one third of the total. The constant is unchanged when p ≥ δ.
-/

open scoped BigOperators

namespace OMA.S_mo_3901

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ) (selected : Finset (Fin n))
    (φ : ℝ → ℝ) (p δ C : ℝ) (hC : 0 ≤ C)
    (hmodulus : ∀ u v : ℝ,
      |φ u - φ v| ≤ C * (1 + |u| + |v|) ^ (p - δ) * |u - v| ^ δ),
    let total := ∑ i, x i
    let partialSum := ∑ i ∈ selected, x i
    let centered := ∑ i, ((if i ∈ selected then 1 else 0) - (1 : ℝ) / 3) * x i
    |φ (total / 3) - φ partialSum| ≤
      (C * (4 : ℝ) ^ max (δ - p) 0) *
        (1 + |total| + |centered|) ^ (p - δ) * |centered| ^ δ := by
  sorry

end OMA.S_mo_3901

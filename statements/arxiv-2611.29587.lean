import Mathlib

/-!
# Uniqueness from finite power sums

Source: https://arxiv.org/abs/2611.29587, Lemma 1, by Alexandre Popoff.

Positive distinct nodes can be separated by positive-order power
sums. A finitely supported measure is represented by its weights
at the individual real points. Its nonnegative integer moments
determine all the weights.
-/

namespace OMA.S_arxiv_2611_29587

noncomputable def moment (μ : ℝ →₀ ℝ) (p : ℕ) : ℝ :=
  μ.sum (fun x c => c * x ^ p)

theorem main :
    (∀ (r : ℕ) (d c : Fin r → ℝ), Function.Injective d → (∀ i, 0 < d i) →
      (∀ p : ℕ, 1 ≤ p → (∑ i, c i * d i ^ p) = 0) → ∀ i, c i = 0) ∧
    (∀ μ ν : ℝ →₀ ℝ, (∀ p : ℕ, moment μ p = moment ν p) → μ = ν) := by
  sorry

end OMA.S_arxiv_2611_29587
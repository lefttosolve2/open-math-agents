import Mathlib

/-! # Multiexponential analysis of infection counts with errors
Source: https://mathoverflow.net/questions/356682
Without an a priori restriction on the component count, finite samples do not identify
positive exponential mixtures, or even their largest growth rate. -/
namespace OMA.S_mo_356682

theorem main :
    ∀ T : Finset ℝ, T.Nonempty →
      ∃ (A B : Finset ℝ) (a b : ℝ → ℝ) (K : ℝ),
        A.Nonempty ∧ B.Nonempty ∧
        (∀ k ∈ A, 0 < k ∧ 0 < a k) ∧
        (∀ k ∈ B, 0 < k ∧ 0 < b k) ∧
        A.card ≤ T.card + 1 ∧ B.card ≤ T.card + 1 ∧
        K ∈ A ∧ (∀ k ∈ A, k ≤ K) ∧ (∀ k ∈ B, k < K) ∧
        (∀ t ∈ T, ∑ k ∈ A, a k * Real.exp (k * t) =
                  ∑ k ∈ B, b k * Real.exp (k * t)) ∧
        (∃ t : ℝ, ∑ k ∈ A, a k * Real.exp (k * t) ≠
                   ∑ k ∈ B, b k * Real.exp (k * t)) := by sorry

end OMA.S_mo_356682

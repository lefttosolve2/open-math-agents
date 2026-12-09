import Mathlib

theorem main (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x) (xbar : Fin n → ℝ)
    (h : ∀ i, xbar i = ∏ j ∈ Finset.univ.erase i, x j / (x j - x i)) :
    ∀ k < n, ∑ i, xbar i * x i ^ k = if k = 0 then 1 else 0 := by
  sorry
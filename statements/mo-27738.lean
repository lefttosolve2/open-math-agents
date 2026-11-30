import Mathlib

namespace OMA.S_mo_27738

def solutions (n : ℕ) (x₀ : ℤ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.Icc (-|x₀|) |x₀|).filter
    fun x => 1 + ∑ i, (x i)^2 = x₀^2

theorem main : ∀ (n : ℕ) (x₀ : ℤ) (x : Fin n → ℤ),
    x ∈ solutions n x₀ ↔ x₀^2 = 1 + ∑ i, (x i)^2 := by
  sorry

end OMA.S_mo_27738

import Mathlib

open scoped BigOperators

namespace OMA.S_mo_17712

/-- The quartic associated to its coefficient array. -/
def quartic {n : ℕ} (Q : Fin n → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l * (x i * x j * x k * x l)

/-- A rational linear inequality criterion on the coefficients for a
homogeneous quartic to be bounded below. It also applies to arrays that
have not been symmetrized. -/
theorem main : ∀ (n : ℕ) (Q : Fin n → Fin n → Fin n → Fin n → ℝ),
    BddBelow (Set.range (quartic Q)) ↔
      ∀ z : Fin n → ℚ,
        0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, Q i j k l * ((z i * z j * z k * z l : ℚ) : ℝ) := by
  sorry

end OMA.S_mo_17712

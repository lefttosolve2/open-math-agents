import Mathlib

/-!
# Permutation-invariant matrix representation

Source: https://mathoverflow.net/questions/204074
Credit: @marcusbuffett
-/

namespace OMA.S_mo_204074

open scoped BigOperators

/-- A canonical Gram matrix for an unordered configuration determines the
configuration up to an orthogonal transformation and a permutation. -/
theorem main : ∀ n d : ℕ,
    ∃ normal : (Fin n → EuclideanSpace ℝ (Fin d)) → Matrix (Fin n) (Fin n) ℝ,
      (∀ x, ∃ p : Equiv.Perm (Fin n), normal x = Matrix.gram ℝ (x ∘ p)) ∧
      ∀ x y, normal x = normal y ↔
        ∃ (p : Equiv.Perm (Fin n))
          (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
          ∀ i, U (x (p i)) = y i := by sorry

end OMA.S_mo_204074

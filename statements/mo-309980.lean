import Mathlib

/-!
# When the all-one vector lies in the column cone
Source: https://mathoverflow.net/questions/309980

The condition is that each determinant obtained by replacing one column
with the all-one vector is either zero or has the sign of the original
determinant. Requiring each replacement determinant to have the same strict
sign answers the version with strictly positive coefficients. We also check the proposed diagonal-matrix test: it is not
equivalent to membership in the cone.
-/

open scoped Matrix
namespace OMA.S_mo_309980

def InColumnCone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ A *ᵥ x = fun _ => 1

def NonnegativeZeroDiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, A i i = 0

theorem main :
    (∀ n (A : Matrix (Fin n) (Fin n) ℝ), NonnegativeZeroDiagonal A → A.det ≠ 0 →
      (InColumnCone A ↔ ∀ i, 0 ≤ A.det * (A.updateCol i (fun _ => 1)).det) ∧
      ((∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = fun _ => 1) ↔
        ∀ i, 0 < A.det * (A.updateCol i (fun _ => 1)).det)) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, NonnegativeZeroDiagonal A ∧ A.det ≠ 0 ∧
      InColumnCone A ∧ ∃ d : Fin 2 → ℝ, (∑ i, d i) = 1 ∧
        ∃ i, ((A * Matrix.diagonal d) *ᵥ (fun _ => 1)) i ≤ 0) := by
  sorry

end OMA.S_mo_309980

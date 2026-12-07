import OMAStatements.S_mo_410216
import Mathlib

/-!
# Proof of MO 410216: Reducible sum of squares of coprime polynomials

Bézout witness `(-1/2) * (X^2 - 2) + (1/4 * X) * (2 * X) = 1` proves coprimality of `X^2 - 2`
and `2 * X`, Sophie Germain's identity factors `X^4 + 4`, and `natDegree = 2` rules out units.
-/

theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  dsimp only
  set X : Polynomial ℚ := Polynomial.X
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨-Polynomial.C (1 / 2 : ℚ), Polynomial.C (1 / 4 : ℚ) * X, ?_⟩
    have h12 : Polynomial.C (1 / 2 : ℚ) * 2 = (1 : Polynomial ℚ) := by
      rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]
      norm_num
    have h14 : Polynomial.C (1 / 4 : ℚ) * 2 = Polynomial.C (1 / 2 : ℚ) := by
      rw [← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]
      norm_num
    calc
      (-Polynomial.C (1 / 2 : ℚ)) * (X ^ 2 - 2) + (Polynomial.C (1 / 4 : ℚ) * X) * (2 * X)
          = -(Polynomial.C (1 / 2 : ℚ) * X ^ 2) + Polynomial.C (1 / 2 : ℚ) * 2 +
              (Polynomial.C (1 / 4 : ℚ) * 2) * X ^ 2 := by ring
      _ = -(Polynomial.C (1 / 2 : ℚ) * X ^ 2) + 1 + Polynomial.C (1 / 2 : ℚ) * X ^ 2 := by
        rw [h12, h14]
      _ = 1 := by ring
  · ring
  · intro hu
    have h0 : (X ^ 2 - 2 * X + 2).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : (X ^ 2 - 2 * X + 2).natDegree = 2 := by
      dsimp [X]
      compute_degree!
    omega
  · intro hu
    have h0 : (X ^ 2 + 2 * X + 2).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : (X ^ 2 + 2 * X + 2).natDegree = 2 := by
      dsimp [X]
      compute_degree!
    omega

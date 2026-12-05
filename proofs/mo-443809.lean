import OMAStatements.S_mo_443809
import Mathlib

/-!
# Disproof for mo-443809: Rescaling invertible matrices into the open unit disk around 1

We disprove `OMA.S_mo_443809.main` using `n = 2` and `A = !![1, 0; 0, -1]`.
For any `c : ℂ`, both `1 - c` and `1 + c` lie in `spectrum ℂ (1 - c • A)` since
`(1 - c) • 1 - (1 - c • A)` and `(1 + c) • 1 - (1 - c • A)` have zero determinant.
This would force `‖1 - c‖ < 1` and `‖1 + c‖ < 1`, contradicting
`2 = ‖(1 - c) + (1 + c)‖ ≤ ‖1 - c‖ + ‖1 + c‖ < 2`.
-/

open OMA.S_mo_443809

/-- Disproof of `OMA.S_mo_443809.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro hmain
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hunit : IsUnit A := by
    refine ⟨⟨A, A, ?_, ?_⟩, rfl⟩ <;>
      · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  obtain ⟨c, hc⟩ := hmain 2 A hunit
  have hspec1 : 1 - c ∈ spectrum ℂ (1 - c • A) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    have hdet_unit : IsUnit ((1 - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 - c • A)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hdet : ((1 - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 - c • A)).det = 0 := by
      rw [Matrix.det_fin_two]
      simp [A]
    rw [hdet] at hdet_unit
    exact not_isUnit_zero hdet_unit
  have hspec2 : 1 + c ∈ spectrum ℂ (1 - c • A) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    have hdet_unit : IsUnit ((1 + c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 - c • A)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hu
    have hdet : ((1 + c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 - c • A)).det = 0 := by
      rw [Matrix.det_fin_two]
      simp [A]
    rw [hdet] at hdet_unit
    exact not_isUnit_zero hdet_unit
  have h1 : ‖1 - c‖ < 1 := hc (1 - c) hspec1
  have h2 : ‖1 + c‖ < 1 := hc (1 + c) hspec2
  have htri : (2 : ℝ) ≤ ‖1 - c‖ + ‖1 + c‖ := by
    calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
      _ = ‖(1 - c) + (1 + c)‖ := by ring_nf
      _ ≤ ‖1 - c‖ + ‖1 + c‖ := norm_add_le _ _
  linarith

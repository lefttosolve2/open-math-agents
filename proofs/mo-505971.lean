import OMAStatements.S_mo_505971
import Mathlib

open OMA.S_mo_505971 in
theorem OMA.solution : type_of% @OMA.S_mo_505971.main := by
  intro S
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨h1, fun A hA => ?_, h3⟩
    obtain ⟨J, hJ⟩ : ∃ J : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        (J : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] :=
      ⟨⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, rfl⟩
    refine ⟨J * A⁻¹ * J⁻¹, h3 _ (h1 A hA) J, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.SpecialLinearGroup.coe_inv, hJ, Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

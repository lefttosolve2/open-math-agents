import OMAStatements.S_mo_362948
import Mathlib

open scoped Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362948.main) := by
  intro h
  let d : Fin 6 → ℝ := fun i => if i.val < 3 then 1 else -1
  have hd : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    simp only [d]
    split_ifs <;> norm_num
  let A : OMA.S_mo_362948.GL6 := ⟨Matrix.diagonal d, Matrix.diagonal d, hd, hd⟩
  have hA : ∀ v, OMA.S_mo_362948.q (A.val *ᵥ v) = - OMA.S_mo_362948.q v := by
    intro v
    simp [A, OMA.S_mo_362948.q, Matrix.mulVec_diagonal, d]
    ring
  have hAp : A ∈ OMA.S_mo_362948.preserves := by
    intro v
    rw [hA]
    exact neg_eq_zero
  have hmem : Matrix.ProjGenLinGroup.mk A ∈ Matrix.ProjGenLinGroup.mk '' OMA.S_mo_362948.G := by
    rw [← h]
    exact ⟨A, hAp, rfl⟩
  obtain ⟨B, hB, hBA⟩ := hmem
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hBA
  let v : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 1]
  have h1 : A.val *ᵥ v = B.val *ᵥ ((u : ℝ) • v) := by
    rw [← hu]
    simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar]
    rw [← Matrix.mulVec_mulVec]
    congr 1
    ext i
    simp [Matrix.mulVec_diagonal]
  have h2 := hA v
  rw [h1, hB] at h2
  simp [OMA.S_mo_362948.q, v] at h2
  nlinarith [sq_nonneg (u : ℝ)]

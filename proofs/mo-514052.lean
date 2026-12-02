import OMAStatements.S_mo_514052

open Matrix

namespace OMA.P_mo_514052
open OMA.S_mo_514052

noncomputable def V (x y r : Fin 4 → ℝ) : Mat :=
  fun a i => ![x i / r i, y i / r i, 1 / r i, (x i ^ 2 + y i ^ 2 - r i ^ 2) / r i] a

noncomputable def J : Mat := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1/2; 0, 0, -1/2, 0]

lemma weight_eq (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) :
    weight x y r = (V x y r)ᵀ * J * V x y r := by
  ext i j
  have hi := (hr i).ne'
  have hj := (hr j).ne'
  simp [weight, V, J, Matrix.mul_apply, Fin.sum_univ_four]
  field_simp
  ring

lemma detJ : J.det = -1/4 := by
  simp [J, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  norm_num

lemma key (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) (hW : (weight x y r).det ≠ 0) :
    ∃ z : Fin 4 → ℝ, weight x y r *ᵥ z = curvature r ∧ curvature r ⬝ᵥ z = 0 := by
  set Vm := V x y r with hVm
  have hV : Vm.det ≠ 0 := by
    intro h
    apply hW
    rw [weight_eq x y r hr, det_mul, det_mul, ← hVm, h]
    simp
  have hu : IsUnit Vm.det := isUnit_iff_ne_zero.mpr hV
  let w : Fin 4 → ℝ := ![0, 0, 0, -2]
  let u : Fin 4 → ℝ := ![0, 0, 1, 0]
  have hk : curvature r = Vmᵀ *ᵥ u := by
    ext i
    simp [curvature, Vm, V, u, mulVec, dotProduct, Fin.sum_univ_four]
  have hJw : J *ᵥ w = u := by
    ext a
    fin_cases a <;> simp [J, w, u, mulVec, dotProduct, Fin.sum_univ_four]
  have hVz : Vm *ᵥ (Vm⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  refine ⟨Vm⁻¹ *ᵥ w, ?_, ?_⟩
  · rw [weight_eq x y r hr, ← hVm, ← mulVec_mulVec, ← mulVec_mulVec, hVz, hJw, hk]
  · rw [hk, mulVec_transpose, ← dotProduct_mulVec, hVz]
    simp [u, w, dotProduct, Fin.sum_univ_four]

end OMA.P_mo_514052

open OMA.P_mo_514052 OMA.S_mo_514052 in
theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr
  simp only []
  have hDL : degree (weight x y r) - laplacian (weight x y r) = weight x y r := by
    simp [OMA.S_mo_514052.laplacian]
  refine ⟨fun hW => ?_, fun ht => ?_⟩
  · obtain ⟨z, hz, hkz⟩ := key x y r hr hW
    have hu : IsUnit (weight x y r).det := isUnit_iff_ne_zero.mpr hW
    have hinv : (weight x y r)⁻¹ *ᵥ curvature r = z := by
      rw [← hz, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    rw [hDL, hinv, hkz]
  · have hWM : weight x y r = completeLaplacian - (2 : ℝ) • (1 : Mat) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hi := (hr i).ne'
        simp [weight, completeLaplacian]
        field_simp
        norm_num
      · have hi := (hr i).ne'
        have hj := (hr j).ne'
        simp [weight, completeLaplacian, hij, ht i j hij]
        field_simp
        ring
    have hM2 : (completeLaplacian - (2 : ℝ) • (1 : Mat)) * (completeLaplacian - (2 : ℝ) • (1 : Mat))
        = (4 : ℝ) • (1 : Mat) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [completeLaplacian, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num
    have hdet : (weight x y r).det ≠ 0 := by
      intro h
      have := congrArg Matrix.det hM2
      rw [det_mul, ← hWM, h] at this
      norm_num at this
    obtain ⟨z, hz, hkz⟩ := key x y r hr hdet
    have hMk : (completeLaplacian - (2 : ℝ) • (1 : Mat)) *ᵥ curvature r = (4 : ℝ) • z := by
      rw [← hz, hWM, mulVec_mulVec, hM2]
      ext i
      simp [mulVec, dotProduct, Matrix.one_apply]
    rw [hMk, dotProduct_smul, hkz]
    simp

import OMAStatements.S_mo_514052

-- Problem: mo-514052, a weighted Descartes relation for four circles.
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- Idea: circle i is the vector v i = (x/r, y/r, 1/r, (x²+y²-r²)/r) in a Lorentzian space with form J;
-- then W = V J Vᵀ, the curvature vector is V J w for the null vector w = (0,0,0,-2), and
-- k ⬝ W⁻¹ k = w ⬝ J w = 0. In the tangent case W = 2I - (all ones), whose square is 4I.

open Matrix

namespace OMA.P_mo_514052

open OMA.S_mo_514052

noncomputable def V (x y r : Fin 4 → ℝ) : Mat :=
  fun i j => ![x i / r i, y i / r i, 1 / r i, (x i ^ 2 + y i ^ 2 - r i ^ 2) / r i] j

noncomputable def J : Mat := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1/2; 0, 0, -1/2, 0]

def w : Fin 4 → ℝ := ![0, 0, 0, -2]

theorem J_transpose : Jᵀ = J := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J]

theorem W_eq (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) :
    weight x y r = V x y r * J * (V x y r)ᵀ := by
  ext i j
  have hi := (hr i).ne'
  have hj := (hr j).ne'
  simp only [weight, V, J, mul_apply, transpose_apply, Fin.sum_univ_four]
  simp [Matrix.cons_val', Matrix.of_apply]
  field_simp
  ring

theorem k_eq (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) :
    curvature r = V x y r *ᵥ (J *ᵥ w) := by
  ext i
  simp [curvature, V, J, w, mulVec, dotProduct, Fin.sum_univ_four]

theorem wJw : w ⬝ᵥ (J *ᵥ w) = 0 := by
  simp [w, J, mulVec, dotProduct, Fin.sum_univ_four]

theorem part1 (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) (hdet : (weight x y r).det ≠ 0) :
    curvature r ⬝ᵥ ((weight x y r)⁻¹ *ᵥ curvature r) = 0 := by
  set W := weight x y r
  set M := V x y r
  have hW : W = M * J * Mᵀ := W_eq x y r hr
  have hk : curvature r = M *ᵥ (J *ᵥ w) := k_eq x y r hr
  have hdetM : M.det ≠ 0 := by
    intro h; apply hdet; rw [hW, det_mul, det_mul, h]; simp
  set u := W⁻¹ *ᵥ curvature r
  have hWu : W *ᵥ u = curvature r := by
    simp only [u, mulVec_mulVec, mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  have hinj : J *ᵥ (Mᵀ *ᵥ u) = J *ᵥ w := by
    have h1 : M *ᵥ (J *ᵥ (Mᵀ *ᵥ u)) = M *ᵥ (J *ᵥ w) := by
      rw [← hk, ← hWu, hW, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have h2 := congrArg (fun z => M⁻¹ *ᵥ z) h1
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdetM),
      Matrix.one_mul] at h2
    rw [mulVec_mulVec]; exact h2
  calc curvature r ⬝ᵥ u = (M *ᵥ (J *ᵥ w)) ⬝ᵥ u := by rw [hk]
    _ = (J *ᵥ w) ⬝ᵥ (Mᵀ *ᵥ u) := by
        rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
    _ = w ⬝ᵥ (J *ᵥ (Mᵀ *ᵥ u)) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, J_transpose, dotProduct_comm]
    _ = 0 := by rw [hinj, wJw]

theorem L2_sq : (completeLaplacian - (2 : ℝ) • (1 : Mat)) * (completeLaplacian - (2 : ℝ) • (1 : Mat))
    = (4 : ℝ) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [completeLaplacian, mul_apply, Fin.sum_univ_four, one_apply] <;> norm_num

theorem W_tangent (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) :
    weight x y r = completeLaplacian - (2 : ℝ) • (1 : Mat) := by
  ext i j
  have hi := (hr i).ne'
  have hj := (hr j).ne'
  by_cases hij : i = j
  · subst hij
    simp [weight, completeLaplacian]
    field_simp
    ring
  · simp [weight, completeLaplacian, Matrix.one_apply, hij, ht i j hij]
    field_simp
    ring

end OMA.P_mo_514052

open OMA.P_mo_514052 in
theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr
  simp only
  refine ⟨fun hdet => ?_, fun ht => ?_⟩
  · have e : OMA.S_mo_514052.degree (OMA.S_mo_514052.weight x y r)
        - OMA.S_mo_514052.laplacian (OMA.S_mo_514052.weight x y r) = OMA.S_mo_514052.weight x y r := by
      simp [OMA.S_mo_514052.laplacian]
    rw [e]
    exact part1 x y r hr hdet
  · set L := OMA.S_mo_514052.completeLaplacian - (2 : ℝ) • (1 : OMA.S_mo_514052.Mat)
    have hWL := W_tangent x y r hr ht
    have hdetL : L.det ≠ 0 := by
      intro h
      have := congrArg Matrix.det L2_sq
      rw [det_mul, h] at this
      norm_num at this
    have hinv : L⁻¹ = (1/4 : ℝ) • L := by
      apply inv_eq_left_inv
      rw [smul_mul_assoc, L2_sq, smul_smul]; norm_num
    have h1 := part1 x y r hr (by rw [hWL]; exact hdetL)
    have hsm : ((1/4 : ℝ) • L) *ᵥ OMA.S_mo_514052.curvature r
        = (1/4 : ℝ) • (L *ᵥ OMA.S_mo_514052.curvature r) := by
      ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hWL, hinv, hsm, dotProduct_smul] at h1
    have : (1/4 : ℝ) * (OMA.S_mo_514052.curvature r ⬝ᵥ (L *ᵥ OMA.S_mo_514052.curvature r)) = 0 := by
      simpa [smul_eq_mul] using h1
    linarith

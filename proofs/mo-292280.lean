import OMAStatements.S_mo_292280
open OMA.S_mo_292280
open scoped InnerProductSpace

lemma oma292280_resolvent (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (z : ℂ) (hz : 0 < z.im) :
    (M - z • (1 : H →L[ℂ] H)) * (-resolvent M z) = 1 := by
  have hn : z ∉ spectrum ℂ M := by
    intro hs
    exact (ne_of_gt hz) (hM.im_eq_zero_of_mem_spectrum hs)
  have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - M) := by
    by_contra h
    exact hn h
  rw [← Algebra.algebraMap_eq_smul_one, mul_neg, ← neg_mul, neg_sub]
  exact Ring.mul_inverse_cancel _ hunit

lemma oma292280_inner_im (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : H →L[ℂ] H) (hM : IsSelfAdjoint M)
    (x : H) : (⟪M x, x⟫_ℂ).im = 0 := by
  have hM' : M.adjoint = M := hM
  have hinner := M.adjoint_inner_left x x
  rw [hM'] at hinner
  have hconj := (inner_conj_symm x (M x)).trans hinner.symm
  have him := congrArg Complex.im hconj
  change -(⟪M x, x⟫_ℂ).im = (⟪M x, x⟫_ℂ).im at him
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_292280.main := by
  intro H _ _ _ M P hM hPM f g hg hPf z hz
  dsimp only
  let u := (-resolvent M z) f
  change (M - z • (1 : H →L[ℂ] H)) u = f ∧
    (⟪g, u⟫_ℂ).im = z.im * ‖P u‖ ^ 2 ∧ 0 < (⟪g, u⟫_ℂ).im
  have hu : (M - z • (1 : H →L[ℂ] H)) u = f := by
    change ((M - z • (1 : H →L[ℂ] H)) * (-resolvent M z)) f = f
    rw [oma292280_resolvent H M hM z hz, one_apply_eq_self]
  have hueq : M u - z • u = f := by
    simpa using hu
  have hPMu : P (M u) = M (P u) := congrArg (fun T : H →L[ℂ] H => T u) hPM.eq
  have hPu : M (P u) - z • P u = P f := by
    rw [← hPMu, ← P.map_smul, ← P.map_sub, hueq]
  have hne : P u ≠ 0 := by
    intro he
    apply hPf
    rw [← hPu, he, map_zero, smul_zero, sub_zero]
  have hinner : ⟪g, u⟫_ℂ = ⟪P f, P u⟫_ℂ := by
    rw [hg, ContinuousLinearMap.adjoint_inner_left]
  have hval : (⟪g, u⟫_ℂ).im = z.im * ‖P u‖ ^ 2 := by
    rw [hinner, ← hPu, inner_sub_left, inner_smul_left, Complex.sub_im,
      oma292280_inner_im H M hM, inner_self_eq_norm_sq_to_K]
    simp [pow_two, Complex.mul_im, Complex.mul_re]
  refine ⟨hu, hval, ?_⟩
  rw [hval]
  exact mul_pos hz (sq_pos_of_pos (norm_pos_iff.mpr hne))

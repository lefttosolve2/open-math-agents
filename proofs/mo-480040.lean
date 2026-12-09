import OMAStatements.S_mo_480040

open OMA.S_mo_480040 MeasureTheory

namespace MO480040

/-- `A x = 1 + |x|²/3`. -/
noncomputable def A (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 + (1 / 3) * ‖x‖ ^ 2

/-- The Aubin-Talenti ground state `W = A^(-1/2)`. -/
noncomputable def W (x : EuclideanSpace ℝ (Fin 3)) : ℝ := A x ^ (-(1 : ℝ) / 2)

theorem A_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < A x := by
  unfold A; positivity

theorem W_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < W x :=
  Real.rpow_pos_of_pos (A_pos x) _

theorem W_sq_mul_A (x : EuclideanSpace ℝ (Fin 3)) : W x ^ 2 * A x = 1 := by
  unfold W
  rw [← Real.rpow_natCast, ← Real.rpow_mul (A_pos x).le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_cancel₀ (A_pos x).ne']

theorem A_rpow (x : EuclideanSpace ℝ (Fin 3)) : A x ^ (-(1 : ℝ) / 2 - 1) = W x ^ 3 := by
  unfold W
  rw [← Real.rpow_natCast, ← Real.rpow_mul (A_pos x).le]
  norm_num

theorem hasFDerivAt_A (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt A ((1 / 3 : ℝ) • (2 • innerSL ℝ x)) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 3 : ℝ)).const_add 1

theorem contDiff_A : ContDiff ℝ 2 A :=
  contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))

theorem contDiff_W : ContDiff ℝ 2 W :=
  contDiff_A.rpow_const_of_ne (fun x => (A_pos x).ne')

theorem fderiv_W (y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ W y = (-(1 / 3) * W y ^ 3) • innerSL ℝ y := by
  have h := (hasFDerivAt_A y).rpow_const (p := -(1 : ℝ) / 2) (Or.inl (A_pos y).ne')
  rw [show (fun x => A x ^ (-(1 : ℝ) / 2)) = W from rfl] at h
  rw [h.fderiv, A_rpow]
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem hasFDerivAt_W (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt W ((-(1 / 3) * W y ^ 3) • innerSL ℝ y) y := by
  rw [← fderiv_W]
  exact (contDiff_W.differentiable (by norm_num) y).hasFDerivAt

theorem iteratedFDeriv_W (x v : EuclideanSpace ℝ (Fin 3)) :
    iteratedFDeriv ℝ 2 W x ![v, v] =
      -(1 / 3) * W x ^ 3 * inner ℝ v v + (1 / 3) * W x ^ 5 * inner ℝ x v ^ 2 := by
  have hc := ((hasFDerivAt_W x).pow 3).const_mul (-(1 / 3 : ℝ))
  have hg := hc.smul (innerSL ℝ).hasFDerivAt
  have hfd : fderiv ℝ W = fun y => (-(1 / 3) * W y ^ 3) • innerSL ℝ y := funext fderiv_W
  rw [iteratedFDeriv_two_apply, hfd]
  have hg' : HasFDerivAt (fun y => (-(1 / 3) * W y ^ 3) • innerSL ℝ y) _ x := hg
  rw [hg'.fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul]
  erw [innerSL_apply_apply, innerSL_apply_apply]
  push_cast
  ring

theorem laplacian_W (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian W x = -(W x ^ 5) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis W
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_W, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
    Fin.sum_univ_three]
  have hn := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hn
  have hWA := W_sq_mul_A x
  unfold A at hWA
  simp
  linear_combination (W x) ^ 3 * hWA - (1 / 3) * (W x) ^ 5 * hn

theorem norm_fderiv_W_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ W x‖ ^ 2 = (1 / 9) * (W x ^ 2) ^ 3 * ‖x‖ ^ 2 := by
  rw [fderiv_W, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem bound_aux (w s : ℝ) (hw : 0 ≤ w) (h : w * (1 + (1 / 3) * s) = 1) :
    w * (1 + s) ≤ 3 ∧ w * s ≤ 3 := by
  constructor <;> nlinarith

theorem integrable_grad : Integrable (fun x : EuclideanSpace ℝ (Fin 3) => ‖fderiv ℝ W x‖ ^ 2) := by
  have hint := (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 3))
    (μ := volume) (r := 4) (by simp; norm_num)).const_mul 3
  refine hint.mono' ((contDiff_W.continuous_fderiv (by norm_num)).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hb : (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
    rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  rw [norm_pow, norm_norm, norm_fderiv_W_sq, hb, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hWA := W_sq_mul_A x
  unfold A at hWA
  set w := W x ^ 2
  set s := ‖x‖ ^ 2
  have hw0 : 0 ≤ w := by positivity
  have hs0 : 0 ≤ s := by positivity
  obtain ⟨h1, h2⟩ := bound_aux w s hw0 hWA
  have h3 : (w * (1 + s)) ^ 2 ≤ 9 := by
    have h0' : 0 ≤ w * (1 + s) := by positivity
    have := pow_le_pow_left₀ h0' h1 2
    norm_num at this
    exact this
  calc 1 / 9 * w ^ 3 * s * (1 + s) ^ 2 = (1 / 9) * ((w * s) * (w * (1 + s)) ^ 2) := by ring
    _ ≤ (1 / 9) * (3 * 9) := by gcongr
    _ = 3 := by norm_num

theorem memLp_W : MemLp W 6 := by
  rw [← integrable_norm_rpow_iff contDiff_W.continuous.aestronglyMeasurable (by norm_num)
    (by norm_num)]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 3) => ‖W x‖ ^ (6 : ENNReal).toReal) =
      fun x => (W x ^ 2) ^ 3 := by
    ext x
    rw [Real.norm_eq_abs, abs_of_pos (W_pos x), ← pow_mul]
    norm_num
  rw [hfun]
  have hint := (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 3))
    (μ := volume) (r := 6) (by simp; norm_num)).const_mul 27
  refine hint.mono' ((contDiff_W.continuous.pow 2).pow 3).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hb : (1 + ‖x‖ ^ 2) ^ (-(6 : ℝ) / 2) = ((1 + ‖x‖ ^ 2) ^ 3)⁻¹ := by
    rw [show -(6 : ℝ) / 2 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  rw [hb, ← div_eq_mul_inv, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    le_div_iff₀ (by positivity)]
  have hWA := W_sq_mul_A x
  unfold A at hWA
  set w := W x ^ 2
  set s := ‖x‖ ^ 2
  have hw0 : 0 ≤ w := by positivity
  have hs0 : 0 ≤ s := by positivity
  obtain ⟨h1, -⟩ := bound_aux w s hw0 hWA
  calc w ^ 3 * (1 + s) ^ 3 = (w * (1 + s)) ^ 3 := by ring
    _ ≤ 3 ^ 3 := by gcongr
    _ = 27 := by norm_num

theorem lintegral_top (t : ℝ) :
    ∫⁻ _ in Set.Ioi t, ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (|W x| ^ 10) = ⊤ := by
  have hC : (∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (|W x| ^ 10)) ≠ 0 := by
    intro h0
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => |W x| ^ 10) :=
      (continuous_abs.comp contDiff_W.continuous).pow 10
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (|W x| ^ 10)) :=
      (ENNReal.continuous_ofReal.comp hc).measurable
    rw [lintegral_eq_zero_iff hm] at h0
    obtain ⟨x, hx⟩ := h0.exists
    have hpos : 0 < ENNReal.ofReal (|W x| ^ 10) := by
      rw [ENNReal.ofReal_pos]
      have := W_pos x
      positivity
    exact hpos.ne' hx
  rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top hC]

end MO480040

theorem OMA.solution : type_of% @OMA.S_mo_480040.main := by
  refine ⟨fun _ => MO480040.W, fun _ => MO480040.contDiff_W, ?_, MO480040.integrable_grad,
    MO480040.memLp_W, ?_⟩
  · intro t x
    show HasDerivAt (fun _ => MO480040.W x)
      (Laplacian.laplacian MO480040.W x + |MO480040.W x| ^ 4 * MO480040.W x) t
    rw [MO480040.laplacian_W, abs_of_pos (MO480040.W_pos x)]
    have h0 : -MO480040.W x ^ 5 + MO480040.W x ^ 4 * MO480040.W x = 0 := by ring
    rw [h0]
    exact hasDerivAt_const t (MO480040.W x)
  · intro t _
    exact MO480040.lintegral_top t

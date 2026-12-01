import OMAStatements.S_mo_284015
import Mathlib
open scoped BoundedContinuousFunction
open MeasureTheory BoundedContinuousFunction

theorem OMA.solution : type_of% @OMA.S_mo_284015.main := by
  intro G X B _ _ _ _ _ _ μ _ _ _ _ _ _ q _ _ _ _ _ S hS
  have peak (x : X) (p : B →ᵇ ℂ) (M : ℝ) (hM : 0 ≤ M) (hp : ‖p‖ ≤ M) (hx : p (q x) = (M : ℂ)) : S p x = (M : ℂ) := by
    let F : G → ℂ := fun t => S p (t • x)
    have hc : Continuous F := (S p).continuous.comp (continuous_id.smul continuous_const)
    have hi : Integrable F μ := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hb (t : G) : ‖F t‖ ≤ M := (norm_coe_le_norm (S p) _).trans ((S.norm_map p).le.trans hp)
    have ha : ∫ t, F t ∂μ = (M : ℂ) := (hS p x).trans hx
    have hr : ∫ t, (F t).re ∂μ = M := by
      change (∫ t, Complex.reCLM (F t) ∂μ) = M
      rw [Complex.reCLM.integral_comp_comm hi, ha]
      rfl
    have hd : Continuous (fun t => M - (F t).re) := continuous_const.sub (Complex.continuous_re.comp hc)
    have hz : ∫ t, M - (F t).re ∂μ = 0 := by
      calc
        (∫ t, M - (F t).re ∂μ) = (∫ t, M ∂μ) - (∫ t, (F t).re ∂μ) := by
          apply integral_sub
          · exact integrable_const _
          · exact (Complex.continuous_re.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)
        _ = 0 := by rw [integral_const, hr]; simp
    have hae := (integral_eq_zero_iff_of_nonneg (f := fun t => M - (F t).re) (fun t => sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb t))) (hd.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hz
    have he := congrFun ((hd.ae_eq_iff_eq μ continuous_const).mp hae) (1 : G)
    change M - (F 1).re = 0 at he
    have hn := Complex.sq_norm (F 1)
    rw [Complex.normSq_apply] at hn
    have hh : F 1 = (M : ℂ) := by
      apply Complex.ext
      · simpa using (show (F 1).re = M by linarith)
      · change (F 1).im = 0
        have hh' : ‖F 1‖ ^ 2 ≤ M ^ 2 := by gcongr; exact hb 1
        have hreal : (F 1).re = M := by linarith
        rw [hreal] at hn
        nlinarith [sq_nonneg (F 1).im]
    simpa [F] using hh
  have van (x : X) (f : B →ᵇ ℂ) (hf : f (q x) = 0) : S f x = 0 := by
    let M := ‖f‖
    have hM : 0 ≤ M := norm_nonneg _
    have hb (b : B) : 0 ≤ M - ‖f b‖ := sub_nonneg.mpr (norm_coe_le_norm f b)
    let p : B →ᵇ ℂ := ofNormedAddCommGroup (fun b => ((M - ‖f b‖ : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (continuous_const.sub f.continuous.norm)) M (fun b => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb b)]; exact sub_le_self _ (norm_nonneg _))
    have hpb (b : B) : ‖p b‖ = M - ‖f b‖ := by change ‖((M - ‖f b‖ : ℝ) : ℂ)‖ = _; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb b)]
    have hpx : p (q x) = (M : ℂ) := by change ((M - ‖f (q x)‖ : ℝ) : ℂ) = _; simp [hf]
    have h1 := peak x p M hM ((norm_le hM).mpr (fun b => by rw [hpb]; exact sub_le_self _ (norm_nonneg _))) hpx
    have h2 := peak x (p + f) M hM ((norm_le hM).mpr (fun b => by
      change ‖p b + f b‖ ≤ M
      calc _ ≤ ‖p b‖ + ‖f b‖ := norm_add_le _ _
           _ = M := by rw [hpb]; ring)) (by change p (q x) + f (q x) = _; simp [hpx, hf])
    rw [map_add] at h2
    change S p x + S f x = _ at h2
    rwa [← h1, add_eq_left] at h2
  have point (f : B →ᵇ ℂ) (x : X) : S f x = f (q x) := by
    have h1 := peak x 1 1 zero_le_one ((norm_le zero_le_one).mpr (fun b => by simp)) (by simp)
    have hv := van x (f - f (q x) • 1) (by simp)
    simpa [map_sub, map_smul, h1, sub_eq_zero] using hv
  intro g h
  ext x
  simp [point]
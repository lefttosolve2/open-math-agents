import OMAStatements.S_arxiv_1907_04714

namespace OMA.P_arxiv_1907_04714

open OMA.S_arxiv_1907_04714
open scoped InnerProductSpace

theorem solution : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (a : E →L[ℂ] F) (b : F →L[ℂ] E), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
    a.comp b = ContinuousLinearMap.id ℂ F →
    (ContinuousLinearMap.adjoint b).comp b = ContinuousLinearMap.id ℂ F ∧
      a = ContinuousLinearMap.adjoint b := by
  intro E F _ _ _ _ _ _ a b ha hb hab
  have hab_apply : ∀ y : F, a (b y) = y := fun y => by
    have := DFunLike.congr_fun hab y
    simpa using this
  have hnorm_b : ∀ y : F, ‖b y‖ = ‖y‖ := by
    intro y
    have hle1 : ‖b y‖ ≤ ‖y‖ := by
      calc ‖b y‖ ≤ ‖b‖ * ‖y‖ := b.le_opNorm y
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg y)
        _ = ‖y‖ := one_mul _
    have hle2 : ‖y‖ ≤ ‖b y‖ := by
      calc ‖y‖ = ‖a (b y)‖ := by rw [hab_apply]
        _ ≤ ‖a‖ * ‖b y‖ := a.le_opNorm (b y)
        _ ≤ 1 * ‖b y‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ = ‖b y‖ := one_mul _
    exact le_antisymm hle1 hle2
  let bi : F →ₗᵢ[ℂ] E := ⟨b.toLinearMap, hnorm_b⟩
  have hinner_b : ∀ y₁ y₂ : F, ⟪b y₁, b y₂⟫_ℂ = ⟪y₁, y₂⟫_ℂ := fun y₁ y₂ => bi.inner_map_map y₁ y₂
  have hbb : (ContinuousLinearMap.adjoint b).comp b = ContinuousLinearMap.id ℂ F := by
    ext y₁
    apply ext_inner_right ℂ
    intro y₂
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.adjoint_inner_left]
    exact hinner_b y₁ y₂
  refine ⟨hbb, ?_⟩
  ext x
  let z : E := x - b (ContinuousLinearMap.adjoint b x)
  have hbz : ContinuousLinearMap.adjoint b z = 0 := by
    have hbb_apply : ∀ y : F, ContinuousLinearMap.adjoint b (b y) = y := fun y => by
      have := DFunLike.congr_fun hbb y
      simpa using this
    simp [z, map_sub, hbb_apply]
  have horth : ∀ y : F, ⟪b y, z⟫_ℂ = 0 := by
    intro y
    rw [← ContinuousLinearMap.adjoint_inner_right, hbz, inner_zero_right]
  have haz : a z = 0 := by
    by_contra hne
    have hpos : 0 < ‖a z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    let t : ℝ := ‖a z‖ ^ 2 / (‖z‖ ^ 2 + 1)
    have ht_pos : 0 < t := div_pos hpos (by positivity)
    let y : F := a z
    let v : E := b y + (t : ℂ) • z
    have hv_norm : ‖v‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 * ‖z‖ ^ 2 := by
      have h1 := norm_add_sq (𝕜 := ℂ) (b y) ((t : ℂ) • z)
      have hre : RCLike.re ⟪b y, (t : ℂ) • z⟫_ℂ = 0 := by
        rw [inner_smul_right, horth y, mul_zero, map_zero]
      rw [hnorm_b y, hre, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at h1
      nlinarith
    have hav_eq : a v = (1 + (t : ℂ)) • y := by
      simp only [v, map_add, map_smul, hab_apply, y, add_smul, one_smul]
    have hav_norm : ‖a v‖ ^ 2 = (1 + t) ^ 2 * ‖y‖ ^ 2 := by
      rw [hav_eq, norm_smul]
      have h1t : ‖(1 : ℂ) + (t : ℂ)‖ = 1 + t := by
        rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [h1t, mul_pow]
    have hle : ‖a v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : ‖a v‖ ≤ ‖v‖ := by
        calc ‖a v‖ ≤ ‖a‖ * ‖v‖ := a.le_opNorm v
          _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg v)
          _ = ‖v‖ := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hav_norm, hv_norm] at hle
    have hstep : 2 * t * ‖y‖ ^ 2 ≤ t ^ 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg ‖y‖]
    have hdiv : 2 * ‖y‖ ^ 2 ≤ t * ‖z‖ ^ 2 := by
      nlinarith [ht_pos]
    have ht_lt : t * ‖z‖ ^ 2 < ‖y‖ ^ 2 := by
      dsimp only [t, y]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsub : a x - ContinuousLinearMap.adjoint b x = 0 := by
    calc a x - ContinuousLinearMap.adjoint b x
        = a x - a (b (ContinuousLinearMap.adjoint b x)) := by rw [hab_apply]
      _ = a z := by simp [z, map_sub]
      _ = 0 := haz
  exact sub_eq_zero.mp hsub

end OMA.P_arxiv_1907_04714

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04714.main := OMA.P_arxiv_1907_04714.solution

import OMAStatements.S_arxiv_2101_07405

open Set MeasureTheory OMA.S_arxiv_2101_07405

namespace OMA.ChemotaxisProfileBounds

lemma compactPositiveBounds (f : ℝ → ℝ) (hc : ContinuousOn f J)
    (hp : ∀ x ∈ J, 0 < f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ J, C⁻¹ ≤ f x ∧ f x ≤ C := by
  have hne : J.Nonempty := ⟨0, by constructor <;> norm_num⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  refine ⟨max (f a)⁻¹ (f b), lt_of_lt_of_le (hp b hb) (le_max_right _ _), ?_⟩
  intro x hx
  exact ⟨(inv_le_of_inv_le₀ (hp a ha) (le_max_left _ _)).trans
      (isMinOn_iff.mp hmin x hx),
    (isMaxOn_iff.mp hmax x hx).trans (le_max_right _ _)⟩

lemma gradientBound {D M vStar : ℝ} {u v : ℝ → ℝ}
    (h : StationaryProfile D M vStar u v) :
    ∀ x ∈ J, D * profileDeriv v x ^ 2 ≤ v x ^ 2 * u x := by
  let w := profileDeriv v
  let k := M / (∫ y in I, Real.exp (v y))
  have hu : ∀ x ∈ J, u x = k * Real.exp (v x) := h.u_formula
  have hzero : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have hk : 0 < k := by
    have hp := h.u_positive 0 hzero
    rw [hu 0 hzero] at hp
    exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp hp
  have hv : ContinuousOn v J := h.v_regular.continuousOn
  have hw : ContinuousOn w J :=
    h.v_regular.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hv' (x : ℝ) (hx : x ∈ I) : HasDerivAt v (w x) x := by
    have hd := h.v_regular.differentiableOn (by norm_num) x (Ioo_subset_Icc_self hx)
    exact hd.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hw' (x : ℝ) (hx : x ∈ I) : HasDerivAt w (u x * v x / D) x :=
    h.v_equation x hx
  obtain ⟨a, ha, ha'⟩ := exists_deriv_eq_zero zero_lt_one hv (h.v_left.trans h.v_right.symm)
  have haJ : a ∈ J := Ioo_subset_Icc_self ha
  have hwa : w a = 0 := (hv' a ha).deriv.symm.trans ha'
  have hmono : MonotoneOn w J := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hw
    · rw [interior_Icc]
      exact fun x hx => (hw' x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hw' x hx).deriv]
      have hxJ := Ioo_subset_Icc_self hx
      exact (div_pos (mul_pos (h.u_positive x hxJ) (h.v_positive x hxJ))
        h.diffusion_pos).le
  let F : ℝ → ℝ := fun x => k * (v x ^ 2 * Real.exp (v x)) - D * w x ^ 2
  have hF : ContinuousOn F J :=
    (continuousOn_const.mul ((hv.pow 2).mul (Real.continuous_exp.comp_continuousOn hv))).sub
      (continuousOn_const.mul (hw.pow 2))
  have hF' (x : ℝ) (hx : x ∈ I) :
      HasDerivAt F (k * v x ^ 2 * Real.exp (v x) * w x) x := by
    have hd := ((((hv' x hx).pow 2).mul (hv' x hx).exp).const_mul k).sub
      (((hw' x hx).pow 2).const_mul D)
    have he : k * (2 * v x ^ 1 * w x * Real.exp (v x) +
        v x ^ 2 * (Real.exp (v x) * w x)) -
        D * (2 * w x ^ 1 * (u x * v x / D)) =
        k * v x ^ 2 * Real.exp (v x) * w x := by
      rw [hu x (Ioo_subset_Icc_self hx)]
      field_simp [ne_of_gt h.diffusion_pos]
      ring
    rw [← he]
    exact hd
  have hFa : 0 ≤ F a := by
    dsimp only [F]
    rw [hwa]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    positivity
  have hleft : AntitoneOn F (Icc 0 a) := by
    have hs : Ioo 0 a ⊆ I := Ioo_subset_Ioo le_rfl haJ.2
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hF.mono (Icc_subset_Icc le_rfl haJ.2))
    · rw [interior_Icc]
      exact fun x hx => (hF' x (hs hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hF' x (hs hx)).deriv]
      have hwx := (hmono (Ioo_subset_Icc_self (hs hx)) haJ hx.2.le).trans_eq hwa
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hwx
  have hright : MonotoneOn F (Icc a 1) := by
    have hs : Ioo a 1 ⊆ I := Ioo_subset_Ioo haJ.1 le_rfl
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hF.mono (Icc_subset_Icc haJ.1 le_rfl))
    · rw [interior_Icc]
      exact fun x hx => (hF' x (hs hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hF' x (hs hx)).deriv]
      have hwx := hwa.symm.trans_le (hmono haJ (Ioo_subset_Icc_self (hs hx)) hx.1.le)
      exact mul_nonneg (by positivity) hwx
  intro x hx
  have hFx : 0 ≤ F x := hFa.trans (by
    rcases le_total x a with hxa | hax
    · exact hleft ⟨hx.1, hxa⟩ ⟨haJ.1, le_rfl⟩ hxa
    · exact hright ⟨le_rfl, haJ.2⟩ ⟨hax, hx.2⟩ hax)
  rw [hu x hx]
  calc
    D * w x ^ 2 ≤ k * (v x ^ 2 * Real.exp (v x)) := sub_nonneg.mp hFx
    _ = v x ^ 2 * (k * Real.exp (v x)) := by ring

end OMA.ChemotaxisProfileBounds

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_07405.main := by
  intro D M vStar u v h
  constructor
  · obtain ⟨A, hA, hu⟩ := OMA.ChemotaxisProfileBounds.compactPositiveBounds
      u h.u_regular.continuousOn h.u_positive
    obtain ⟨B, hB, hv⟩ := OMA.ChemotaxisProfileBounds.compactPositiveBounds
      v h.v_regular.continuousOn h.v_positive
    refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
    intro x hx
    exact ⟨(inv_anti₀ hA (le_max_left _ _)).trans (hu x hx).1,
      (hu x hx).2.trans (le_max_left _ _),
      (inv_anti₀ hB (le_max_right _ _)).trans (hv x hx).1,
      (hv x hx).2.trans (le_max_right _ _)⟩
  · exact OMA.ChemotaxisProfileBounds.gradientBound h

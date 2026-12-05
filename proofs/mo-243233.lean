import OMAStatements.S_mo_243233
import Mathlib

/-!
First F(r, p) = |p| + r - 1, since the infimum of b * p over b in [-1, 1] is -|p|. Continuity
and the boundary values are direct. At x ≠ 0, u is differentiable with |u'(x)| = e^(-1+|x|), so at
a local extremum of u - φ we get |φ'(x)| = e^(-1+|x|) and F = 0. At x = 0, u agrees with the smooth
1 - e^(-1+y) on [0, ∞) and with 1 - e^(-1-y) on (-∞, 0]; the one-sided Fermat inequalities give
|φ'(0)| ≤ e^(-1) at a local maximum (so F ≤ 0), and contradictory bounds at a local minimum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_243233.main := by
  have hS : ∀ p : ℝ, sInf ((fun b => b * p) '' Set.Icc (-1) 1) = -|p| := by
    intro p
    apply IsLeast.csInf_eq
    constructor
    · rcases le_total 0 p with h | h
      · exact ⟨-1, ⟨le_refl _, by norm_num⟩, by simp [abs_of_nonneg h]⟩
      · exact ⟨1, ⟨by norm_num, le_refl _⟩, by simp [abs_of_nonpos h]⟩
    · rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
      have : |b * p| ≤ |p| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨hb1, hb2⟩)
      exact (abs_le.mp this).1
  have hF : ∀ r p, OMA.S_mo_243233.F r p = |p| + r - 1 := by
    intro r p
    rw [OMA.S_mo_243233.F, hS]
    ring
  have hcont : Continuous OMA.S_mo_243233.u :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_const.add continuous_abs))
  have hu0 : OMA.S_mo_243233.u 0 = 1 - Real.exp (-1) := by simp [OMA.S_mo_243233.u]
  have hnz : ∀ x : ℝ, x ≠ 0 → ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ x →
      IsLocalExtr (fun y => OMA.S_mo_243233.u y - φ y) x →
      |deriv φ x| = Real.exp (-1 + |x|) := by
    intro x hx0 φ hφ hext
    have he : ∃ e, HasDerivAt OMA.S_mo_243233.u e x ∧ |e| = Real.exp (-1 + |x|) := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · exact ⟨_, (((hasDerivAt_abs_neg h).const_add (-1)).exp).const_sub 1,
          by rw [abs_neg, mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _)]⟩
      · exact ⟨_, (((hasDerivAt_abs_pos h).const_add (-1)).exp).const_sub 1,
          by rw [abs_neg, mul_one, abs_of_pos (Real.exp_pos _)]⟩
    obtain ⟨e, hu, he⟩ := he
    have h0 := hext.hasDerivAt_eq_zero (hu.sub hφ.hasDerivAt)
    rw [← sub_eq_zero.mp h0]
    exact he
  have key0 : ∀ φ : ℝ → ℝ, DifferentiableAt ℝ φ 0 →
      (IsLocalMax (fun y => OMA.S_mo_243233.u y - φ y) 0 →
        -Real.exp (-1) ≤ deriv φ 0 ∧ deriv φ 0 ≤ Real.exp (-1)) ∧
      (IsLocalMin (fun y => OMA.S_mo_243233.u y - φ y) 0 →
        deriv φ 0 ≤ -Real.exp (-1) ∧ Real.exp (-1) ≤ deriv φ 0) := by
    intro φ hφ
    have hd1 : HasDerivAt (fun y => (1 - Real.exp (-1 + y)) - φ y)
        (-(Real.exp (-1 + 0) * 1) - deriv φ 0) 0 :=
      (((hasDerivAt_id' (x := (0 : ℝ))).const_add (-1)).exp.const_sub 1).sub hφ.hasDerivAt
    have hd2 : HasDerivAt (fun y => (1 - Real.exp (-1 + -y)) - φ y)
        (-(Real.exp (-1 + -0) * -1) - deriv φ 0) 0 :=
      (((hasDerivAt_neg' (x := (0 : ℝ))).const_add (-1)).exp.const_sub 1).sub hφ.hasDerivAt
    have e1 : Filter.EventuallyEq (nhdsWithin 0 (Set.Ici 0))
        (fun y => OMA.S_mo_243233.u y - φ y) (fun y => (1 - Real.exp (-1 + y)) - φ y) :=
      eventually_nhdsWithin_of_forall fun y hy => by
        simp only [OMA.S_mo_243233.u, abs_of_nonneg (show (0 : ℝ) ≤ y from hy)]
    have e2 : Filter.EventuallyEq (nhdsWithin 0 (Set.Iic 0))
        (fun y => OMA.S_mo_243233.u y - φ y) (fun y => (1 - Real.exp (-1 + -y)) - φ y) :=
      eventually_nhdsWithin_of_forall fun y hy => by
        simp only [OMA.S_mo_243233.u, abs_of_nonpos (show y ≤ (0 : ℝ) from hy)]
    have c1 : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 :=
      mem_posTangentConeAt_of_segment_subset fun z hz => by
        rw [segment_eq_Icc'] at hz
        exact le_trans (by norm_num) hz.1
    have c2 : (-1 : ℝ) ∈ posTangentConeAt (Set.Iic (0 : ℝ)) 0 :=
      mem_posTangentConeAt_of_segment_subset fun z hz => by
        rw [segment_eq_Icc'] at hz
        exact hz.2.trans (by norm_num)
    constructor
    · intro hmax
      have r1 := ((hmax.on _).congr e1 (Set.mem_Ici.mpr le_rfl)).hasFDerivWithinAt_nonpos
        (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hd1.hasDerivWithinAt) c1
      have r2 := ((hmax.on _).congr e2 (Set.mem_Iic.mpr le_rfl)).hasFDerivWithinAt_nonpos
        (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hd2.hasDerivWithinAt) c2
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at r1 r2
      simp only [add_zero, neg_zero] at r1 r2
      constructor <;> linarith
    · intro hmin
      have r1 := ((hmin.on _).congr e1 (Set.mem_Ici.mpr le_rfl)).hasFDerivWithinAt_nonneg
        (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hd1.hasDerivWithinAt) c1
      have r2 := ((hmin.on _).congr e2 (Set.mem_Iic.mpr le_rfl)).hasFDerivWithinAt_nonneg
        (hasDerivWithinAt_iff_hasFDerivWithinAt.mp hd2.hasDerivWithinAt) c2
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at r1 r2
      simp only [add_zero, neg_zero] at r1 r2
      constructor <;> linarith
  refine ⟨hcont.continuousOn, by simp [OMA.S_mo_243233.u], by simp [OMA.S_mo_243233.u],
    fun x _ φ hφ hmax => ?_, fun x _ φ hφ hmin => ?_⟩
  · rw [hF]
    rcases eq_or_ne x 0 with rfl | hx0
    · obtain ⟨h1, h2⟩ := (key0 φ hφ).1 hmax
      linarith [abs_le.mpr ⟨h1, h2⟩, hu0]
    · rw [hnz x hx0 φ hφ (Or.inr hmax)]
      unfold OMA.S_mo_243233.u
      linarith
  · rw [hF]
    rcases eq_or_ne x 0 with rfl | hx0
    · obtain ⟨h1, h2⟩ := (key0 φ hφ).2 hmin
      linarith [Real.exp_pos (-1)]
    · rw [hnz x hx0 φ hφ (Or.inl hmin)]
      unfold OMA.S_mo_243233.u
      linarith

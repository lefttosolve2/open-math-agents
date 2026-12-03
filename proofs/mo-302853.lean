import OMAStatements.S_mo_302853
import Mathlib

open Complex OMA.S_mo_302853

namespace OMA.P_mo_302853

/-- The point `exp (2 π i s)` on the unit circle. -/
noncomputable def ee (s : ℝ) : ℂ := Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * I)

/-- The base loop `π/2 - (π/2) exp (2 π i s)` around `π/2`, starting and ending at `0`. -/
noncomputable def AA (s : ℝ) : ℂ := (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 2 * ee s

/-- `ee` has norm one. -/
lemma norm_ee (s : ℝ) : ‖ee s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- `ee` is continuous. -/
lemma continuous_ee : Continuous ee := by
  unfold ee; fun_prop

/-- `ee 0 = 1`. -/
lemma ee_zero : ee 0 = 1 := by simp [ee]

/-- `ee 1 = 1`. -/
lemma ee_one : ee 1 = 1 := by
  simp only [ee, mul_one]; push_cast; exact Complex.exp_two_pi_mul_I

/-- The loop avoids the zeros of `cos`. -/
lemma cos_AA_ne (s : ℝ) : Complex.cos (AA s) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have h2 : (Real.pi : ℂ) / 2 * ee s = -((k : ℂ) * Real.pi) := by
    unfold AA at hk; linear_combination (-1 : ℂ) * hk
  have h3 := congrArg (‖·‖) h2
  simp only [norm_mul, norm_neg, norm_ee, mul_one, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast, Complex.norm_ofNat] at h3
  have hk2 : (2 * |(k : ℝ)|) = 1 := by
    have := Real.pi_pos
    field_simp at h3
    nlinarith
  have : (2 * |k| : ℤ) = 1 := by exact_mod_cast hk2
  omega

/-- The loop starts at `0`. -/
lemma AA_zero : AA 0 = 0 := by simp [AA, ee_zero]
/-- The loop ends at `0`. -/
lemma AA_one : AA 1 = 0 := by simp [AA, ee_one]

/-- The loop is continuous. -/
lemma continuous_AA : Continuous AA := by
  unfold AA; have := continuous_ee; fun_prop

end OMA.P_mo_302853

open OMA.P_mo_302853

theorem OMA.solution : type_of% @OMA.S_mo_302853.main := by
  intro hsc
  set p0 : ℂ × ℂ := (0, 0) with hp0
  have hF0 : firstIntegral p0 = 1 := by simp [firstIntegral, p0]
  have := hsc p0
  let u : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨(Complex.cos (AA t))⁻¹, inv_ne_zero (cos_AA_ne _)⟩,
      Continuous.subtype_mk (Continuous.inv₀
        (Complex.continuous_cos.comp (continuous_AA.comp continuous_subtype_val))
        (fun t => cos_AA_ne _)) _⟩
  have hu0 : u 0 = (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) 0 := by
    apply Subtype.ext
    simp [u, AA_zero]
  let Y := Complex.isCoveringMap_exp.liftPath u 0 hu0
  have hY : ∀ t, Complex.exp (Y t) = (Complex.cos (AA t))⁻¹ := fun t =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts u 0 hu0) t)
  have hY0 : Y 0 = 0 := Complex.isCoveringMap_exp.liftPath_zero u 0 hu0
  let c₀ : C(unitInterval, ℂ × ℂ) := ⟨fun t => (AA t, Y t),
    (continuous_AA.comp continuous_subtype_val).prodMk Y.continuous⟩
  let c₁ : C(unitInterval, ℂ × ℂ) := ⟨fun t => (-AA t, Y t),
    (continuous_AA.comp continuous_subtype_val).neg.prodMk Y.continuous⟩
  have hsub0 : Set.range c₀ ⊆ leaf p0 := by
    apply IsPreconnected.subset_connectedComponentIn (isPreconnected_range c₀.continuous)
    · exact ⟨0, by simp [c₀, AA_zero, hY0, p0]⟩
    · rintro _ ⟨t, rfl⟩
      show firstIntegral (c₀ t) = firstIntegral p0
      rw [hF0]
      simp only [firstIntegral, c₀, ContinuousMap.coe_mk, hY]
      exact inv_mul_cancel₀ (cos_AA_ne _)
  have hsub1 : Set.range c₁ ⊆ leaf p0 := by
    apply IsPreconnected.subset_connectedComponentIn (isPreconnected_range c₁.continuous)
    · exact ⟨0, by simp [c₁, AA_zero, hY0, p0]⟩
    · rintro _ ⟨t, rfl⟩
      show firstIntegral (c₁ t) = firstIntegral p0
      rw [hF0]
      simp only [firstIntegral, c₁, ContinuousMap.coe_mk, hY, Complex.cos_neg]
      exact inv_mul_cancel₀ (cos_AA_ne _)
  let γ₀ : C(unitInterval, leaf p0) := ⟨fun t => ⟨c₀ t, hsub0 ⟨t, rfl⟩⟩,
    Continuous.subtype_mk c₀.continuous _⟩
  let γ₁ : C(unitInterval, leaf p0) := ⟨fun t => ⟨c₁ t, hsub1 ⟨t, rfl⟩⟩,
    Continuous.subtype_mk c₁.continuous _⟩
  have e0 : γ₁ 0 = γ₀ 0 := Subtype.ext (Prod.ext (by simp [γ₀, γ₁, c₀, c₁, AA_zero]) rfl)
  have e1 : γ₁ 1 = γ₀ 1 := Subtype.ext (Prod.ext (by simp [γ₀, γ₁, c₀, c₁, AA_one]) rfl)
  let P₀ : Path (γ₀ 0) (γ₀ 1) := ⟨γ₀, rfl, rfl⟩
  let P₁ : Path (γ₀ 0) (γ₀ 1) := ⟨γ₁, e0, e1⟩
  have hom := SimplyConnectedSpace.paths_homotopic P₀ P₁
  have hne : ∀ q : leaf p0, q.1.1 - (Real.pi : ℂ) / 2 ≠ 0 := by
    intro q hq
    have hq1 : firstIntegral q.1 = 1 := by
      have := connectedComponentIn_subset _ _ q.2
      simpa [hF0] using this
    have : q.1.1 = (Real.pi : ℂ) / 2 := sub_eq_zero.mp hq
    simp [firstIntegral, this, Complex.cos_pi_div_two] at hq1
  let g : C(leaf p0, {z : ℂ // z ≠ 0}) := ⟨fun q => ⟨q.1.1 - (Real.pi : ℂ) / 2, hne q⟩,
    Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).sub continuous_const) _⟩
  have hrel : (g.comp γ₀).HomotopicRel (g.comp γ₁) {0, 1} :=
    ⟨(hom.some).compContinuousMap g⟩
  let e : ℂ := Complex.log ((Real.pi : ℂ) / 2) + Real.pi * I
  have hpi2 : (Real.pi : ℂ) / 2 ≠ 0 := by
    have := Real.pi_pos; exact div_ne_zero (by exact_mod_cast this.ne') two_ne_zero
  have hexpe : Complex.exp e = -((Real.pi : ℂ) / 2) := by
    simp only [e, Complex.exp_add, Complex.exp_log hpi2, Complex.exp_pi_mul_I]; ring
  have h₀ : (g.comp γ₀) 0 = (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ :
      {z : ℂ // z ≠ 0})) e := by
    apply Subtype.ext
    simp only [hexpe]
    simp [g, γ₀, c₀, AA_zero]
  have h₁ : (g.comp γ₁) 0 = (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ :
      {z : ℂ // z ≠ 0})) e := by
    apply Subtype.ext
    simp only [hexpe]
    simp [g, γ₁, c₁, AA_zero]
  have key := Complex.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hrel e h₀ h₁
  let Γ₀ : C(unitInterval, ℂ) := ⟨fun t => e + 2 * Real.pi * ((t : ℝ) : ℂ) * I, by fun_prop⟩
  have hslit : ∀ s : ℝ, (Real.pi : ℂ) - (Real.pi : ℂ) / 2 * ee s ∈ Complex.slitPlane := by
    intro s
    rw [Complex.mem_slitPlane_iff]; left
    have h1 : (ee s).re ≤ 1 := (Complex.re_le_norm _).trans (norm_ee s).le
    have hre : ((Real.pi : ℂ) - (Real.pi : ℂ) / 2 * ee s).re = Real.pi - Real.pi / 2 * (ee s).re := by
      simp [Complex.sub_re, Complex.mul_re]
    rw [hre]; nlinarith [Real.pi_pos]
  let Γ₁ : C(unitInterval, ℂ) := ⟨fun t => Complex.log ((Real.pi : ℂ) - (Real.pi : ℂ) / 2 * ee t)
      + Real.pi * I,
    by
      apply Continuous.add _ continuous_const
      apply Continuous.clog (f := fun t : unitInterval => (Real.pi : ℂ) - (Real.pi : ℂ) / 2 * ee t) _ (fun t => hslit t)
      have := continuous_ee
      fun_prop⟩
  have hΓ₀ : Γ₀ = Complex.isCoveringMap_exp.liftPath (g.comp γ₀) e h₀ := by
    rw [Complex.isCoveringMap_exp.eq_liftPath_iff']
    refine ⟨funext fun t => Subtype.ext ?_, by simp [Γ₀]⟩
    simp only [Function.comp_apply, Γ₀, g, γ₀, c₀, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    rw [Complex.exp_add, hexpe, AA, ee]
    push_cast; ring
  have hΓ₁ : Γ₁ = Complex.isCoveringMap_exp.liftPath (g.comp γ₁) e h₁ := by
    rw [Complex.isCoveringMap_exp.eq_liftPath_iff']
    refine ⟨funext fun t => Subtype.ext ?_, ?_⟩
    · simp only [Function.comp_apply, Γ₁, g, γ₁, c₁, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t)),
        Complex.exp_pi_mul_I, AA]
      ring
    · simp only [Γ₁, e, ContinuousMap.coe_mk, Set.Icc.coe_zero, ee_zero]
      congr 2; ring
  rw [← hΓ₀, ← hΓ₁] at key
  simp only [Γ₀, Γ₁, e, ContinuousMap.coe_mk, Set.Icc.coe_one, ee_one, Complex.ofReal_one] at key
  have : (Real.pi : ℂ) - (Real.pi : ℂ) / 2 * 1 = (Real.pi : ℂ) / 2 := by ring
  rw [this] at key
  have h2 : 2 * (Real.pi : ℂ) * I = 0 := by linear_combination key
  exact Complex.two_pi_I_ne_zero h2

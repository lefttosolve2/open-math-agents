import OMAStatements.S_mo_61072
import Mathlib
open OMA.S_mo_61072
private def g (x : ℝ) := x * |x|
private theorem dg (x : ℝ) : HasDerivAt g (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := (hasDerivAt_id x).fun_mul (hasDerivAt_abs_neg hx)
    change HasDerivAt g (1 * |x| + x * (-1)) x at h
    rwa [show 1 * |x| + x * (-1) = 2 * |x| by rw [abs_of_neg hx]; ring] at h
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have e (t : ℝ) : t⁻¹ * t * |t| = |t| := by by_cases ht : t = 0 <;> simp [ht]
    simpa [g, smul_eq_mul, ← mul_assoc, e] using (continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds |(0 : ℝ)|))
  · have h := (hasDerivAt_id x).fun_mul (hasDerivAt_abs_pos hx)
    change HasDerivAt g (1 * |x| + x * 1) x at h
    rwa [show 1 * |x| + x * 1 = 2 * |x| by rw [abs_of_pos hx]; ring] at h
private theorem cg : ContDiff ℝ 1 g := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (dg x).differentiableAt, ?_⟩
  rw [show deriv g = _ from funext fun x => (dg x).deriv]
  exact continuous_const.mul continuous_abs
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61072.main) := by
  intro H
  obtain ⟨U,F,ho,hU,hF,_,hb⟩ := H 1 (fun z => (g z.im : ℂ)) (Complex.ofRealCLM.contDiff.comp (cg.comp Real.contDiff_sin))
  let p : ℝ → ℂ := fun x => (Real.sqrt (1-x^2) : ℂ) + (x : ℂ)*Complex.I
  have hp (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : p x ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hh := Real.sq_sqrt (show 0 ≤ 1-x^2 by nlinarith [hx.1,hx.2, mul_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hx.1.le)])
    have hh' := Complex.sq_norm (p x)
    simp [p,Complex.normSq_apply, ← sq] at hh'
    nlinarith [norm_nonneg (p x)]
  have hs : ContDiffOn ℝ 2 g (Set.Ioo (-1 : ℝ) 1) := by
    apply ContDiffOn.congr (f := fun x => (F (p x)).re)
    · apply Complex.reCLM.contDiff.comp_contDiffOn
      apply (hF.of_le (by norm_cast : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).comp
      · dsimp [p]
        apply ContDiffOn.add
        · apply Complex.ofRealCLM.contDiff.comp_contDiffOn
          intro x hx
          have hpos : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
          exact ((Real.contDiffAt_sqrt hpos.ne').comp x (show ContDiffAt ℝ 2 (fun t : ℝ => 1-t^2) x by fun_prop)).contDiffWithinAt
        · apply ContDiffOn.mul
          · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (by fun_prop)
          · fun_prop
      · intro x hx; exact hU (Metric.sphere_subset_closedBall (hp x hx))
    · intro x hx; rw [hb (hp x hx)]; simp [p]
  have hd := hs.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)
  have hh := (hd.contDiffAt (isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by constructor <;> norm_num))).differentiableAt (by norm_num)
  apply not_differentiableAt_abs_zero
  rw [show deriv g = _ from funext fun x => (dg x).deriv] at hh
  have eqf : abs = fun x : ℝ => (1/2 : ℝ) * (2 * |x|) := by ext x; ring
  rw [eqf]; exact hh.const_mul _

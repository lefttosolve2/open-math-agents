import OMAStatements.S_mo_277956
import Mathlib

open OMA.S_mo_277956 MeasureTheory Set Filter

theorem S277956_int (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi x) := by
  have hg : IntegrableOn (fun t : ℝ => Real.exp (-t) * x⁻¹) (Ioi x) :=
    (integrableOn_exp_neg_Ioi x).mul_const x⁻¹
  have hm : Measurable (fun t : ℝ => Real.exp (-t) / t) := by fun_prop
  refine Integrable.mono' hg hm.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  have ht' : x < t := ht
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (hx.trans ht')), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hx ht'.le) (Real.exp_pos _).le

theorem S277956_hE (x : ℝ) (hx : 0 < x) : HasDerivAt E1 (-(Real.exp (-x) / x)) x := by
  have hm : Measurable (fun t : ℝ => Real.exp (-t) / t) := by fun_prop
  have hc : ContinuousAt (fun t : ℝ => Real.exp (-t) / t) x :=
    (Real.continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id hx.ne'
  have h1 : HasDerivAt (fun u => ∫ t in u..x, Real.exp (-t) / t) (-(Real.exp (-x) / x)) x :=
    intervalIntegral.integral_hasDerivAt_left IntervalIntegrable.refl
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hc
  have h2 := h1.add_const (E1 x)
  refine h2.congr_of_eventuallyEq ?_
  refine (eventually_gt_nhds hx).mono fun u hu => ?_
  exact (intervalIntegral.integral_interval_add_Ioi (S277956_int u hu) (S277956_int x hx)).symm

theorem S277956_hh (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => E1 y - Real.exp (-y)) (-(Real.exp (-x) / x) - Real.exp (-x) * -1) x :=
  (S277956_hE x hx).sub (hasDerivAt_neg' x).exp

theorem S277956_hphi (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => y * E1 y) (E1 x - Real.exp (-x)) x := by
  have h := (hasDerivAt_id' x).mul (S277956_hE x hx)
  have he : 1 * E1 x + x * -(Real.exp (-x) / x) = E1 x - Real.exp (-x) := by
    field_simp
    ring
  rw [he] at h
  exact h

theorem S277956_le (x : ℝ) (hx : 1 ≤ x) : E1 x - Real.exp (-x) ≤ 0 := by
  have h : E1 x ≤ ∫ t in Ioi x, Real.exp (-t) :=
    setIntegral_mono_on (S277956_int x (by linarith)) (integrableOn_exp_neg_Ioi x)
      measurableSet_Ioi
      (fun t ht => div_le_self (Real.exp_pos _).le (by have : x < t := ht; linarith))
  rw [integral_exp_neg_Ioi] at h
  linarith

theorem S277956_anti : StrictAntiOn (fun y => E1 y - Real.exp (-y)) (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (fun x hx => (S277956_hh x hx.1).continuousAt.continuousWithinAt) (fun x hx => ?_)
  rw [interior_Ioc] at hx
  rw [(S277956_hh x hx.1).deriv]
  have h1 : Real.exp (-x) < Real.exp (-x) / x := by
    rw [lt_div_iff₀ hx.1]
    nlinarith [Real.exp_pos (-x), hx.2]
  linarith

theorem S277956_mono : StrictMonoOn (fun y => E1 y - Real.exp (-y)) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun x hx => (S277956_hh x (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt)
    (fun x hx => ?_)
  rw [interior_Ici] at hx
  have hx' : 1 < x := hx
  rw [(S277956_hh x (by linarith)).deriv]
  have h1 : Real.exp (-x) / x < Real.exp (-x) := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (-x)]
  linarith

theorem S277956_neg (x : ℝ) (hx : 1 ≤ x) : E1 x - Real.exp (-x) < 0 := by
  have h1 := S277956_mono (show x ∈ Ici 1 from hx) (show x + 1 ∈ Ici 1 from by
    show 1 ≤ x + 1
    linarith) (by linarith)
  have h2 := S277956_le (x + 1) (by linarith)
  exact lt_of_lt_of_le h1 h2

theorem S277956_lt_one (x₀ : ℝ) (h : E1 x₀ = Real.exp (-x₀)) : x₀ < 1 := by
  by_contra hc
  have := S277956_neg x₀ (not_lt.mp hc)
  rw [h] at this
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_277956.main := by
  refine ⟨fun x₀ hx₀ h₀ x hx => ?_, fun x₀ x₁ hx₀ hx₁ h₀ h₁ => ?_⟩
  · have hlt := S277956_lt_one x₀ h₀
    have hm0 : x₀ ∈ Ioc (0 : ℝ) 1 := ⟨hx₀, hlt.le⟩
    have hz : (fun y => E1 y - Real.exp (-y)) x₀ = 0 := by
      show E1 x₀ - Real.exp (-x₀) = 0
      rw [h₀, sub_self]
    have hmono : MonotoneOn (fun y => y * E1 y) (Ioc 0 x₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 x₀)
        (fun y hy => (S277956_hphi y hy.1).continuousAt.continuousWithinAt)
        (fun y hy => ?_) (fun y hy => ?_)
      · rw [interior_Ioc] at hy
        exact (S277956_hphi y hy.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc] at hy
        rw [(S277956_hphi y hy.1).deriv]
        have := S277956_anti (show y ∈ Ioc (0 : ℝ) 1 from ⟨hy.1, by linarith [hy.2]⟩) hm0 hy.2
        rw [hz] at this
        exact this.le
    have hanti : AntitoneOn (fun y => y * E1 y) (Ici x₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici x₀)
        (fun y hy => (S277956_hphi y (lt_of_lt_of_le hx₀ hy)).continuousAt.continuousWithinAt)
        (fun y hy => ?_) (fun y hy => ?_)
      · rw [interior_Ici] at hy
        exact (S277956_hphi y (hx₀.trans hy)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hy
        have hy' : x₀ < y := hy
        rw [(S277956_hphi y (hx₀.trans hy')).deriv]
        by_cases h1 : y ≤ 1
        · have := S277956_anti hm0 (show y ∈ Ioc (0 : ℝ) 1 from ⟨hx₀.trans hy', h1⟩) hy'
          rw [hz] at this
          exact this.le
        · exact (S277956_neg y (not_le.mp h1).le).le
    by_cases hxx : x ≤ x₀
    · exact hmono (show x ∈ Ioc 0 x₀ from ⟨hx, hxx⟩) (show x₀ ∈ Ioc 0 x₀ from ⟨hx₀, le_rfl⟩) hxx
    · exact hanti (show x₀ ∈ Ici x₀ from Set.mem_Ici.mpr (le_refl x₀)) (show x ∈ Ici x₀ from (not_le.mp hxx).le)
        (not_le.mp hxx).le
  · have hm0 : x₀ ∈ Ioc (0 : ℝ) 1 := ⟨hx₀, (S277956_lt_one x₀ h₀).le⟩
    have hm1 : x₁ ∈ Ioc (0 : ℝ) 1 := ⟨hx₁, (S277956_lt_one x₁ h₁).le⟩
    refine S277956_anti.injOn hm0 hm1 ?_
    show E1 x₀ - Real.exp (-x₀) = E1 x₁ - Real.exp (-x₁)
    rw [h₀, h₁, sub_self, sub_self]

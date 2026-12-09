import OMAStatements.S_mo_373572

open OMA.S_mo_373572
open scoped Manifold ContDiff
open MeasureTheory Set

namespace OMA.P_mo_373572

lemma angle (a : ℝ) :
    (fun u : ℝ => ((Circle.exp u : ℂ).re - a)^3) =
      (fun u : ℝ => (Real.cos u - a)^3) := by
  funext u
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

lemma d1 (a : ℝ) :
    deriv (fun u : ℝ => (Real.cos u - a)^3) =
      fun u => 3 * (Real.cos u - a)^2 * (-Real.sin u) := by
  funext u
  convert (((Real.hasDerivAt_cos u).sub_const a).pow 3).deriv using 1 <;> norm_num

lemma d2 (a u : ℝ) :
    deriv (deriv (fun v : ℝ => (Real.cos v - a)^3)) u =
      3 * (2 * (Real.cos u - a) * (-Real.sin u)) * (-Real.sin u) -
        3 * (Real.cos u - a)^2 * Real.cos u := by
  rw [d1]
  have h := (((((Real.hasDerivAt_cos u).sub_const a).pow 2).const_mul (3 : ℝ)).mul
      ((Real.hasDerivAt_sin u).neg)).deriv
  change deriv (fun v : ℝ => 3 * (Real.cos v - a)^2 * (-Real.sin v)) u = _ at h
  rw [h]
  norm_num
  ring

lemma endpoint : MorseOnCircle (fun z => ((z : ℂ).re - 2)^3) := by
  unfold MorseOnCircle
  rw [angle, d1]
  intro u hu
  have hdiff : Real.cos u - 2 ≠ 0 := by
    linarith [Real.cos_le_one u]
  have hs : Real.sin u = 0 := by
    rcases mul_eq_zero.mp hu with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · norm_num at h'
      · exact ((pow_ne_zero 2 hdiff) h').elim
    · linarith
  have hc : Real.cos u ≠ 0 := by
    intro h
    have hh := Real.sin_sq_add_cos_sq u
    rw [hs, h] at hh
    norm_num at hh
  have hh := d2 2 u
  rw [d1] at hh
  rw [hh, hs]
  simpa using mul_ne_zero (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero 2 hdiff)) hc

lemma degenerate (a : ℝ) (ha : -1 ≤ a) (hb : a ≤ 1) :
    ¬ MorseOnCircle (fun z => ((z : ℂ).re - a)^3) := by
  intro h
  unfold MorseOnCircle at h
  rw [angle] at h
  have hc := Real.cos_arccos ha hb
  apply h (Real.arccos a)
  · rw [d1]
    change 3 * (Real.cos (Real.arccos a) - a)^2 * (-Real.sin (Real.arccos a)) = 0
    rw [hc]
    ring
  · rw [d2, hc]
    ring

end OMA.P_mo_373572

open OMA.P_mo_373572

theorem OMA.solution : type_of% @OMA.S_mo_373572.main := by
  refine ⟨fun p => ((p.2 : ℂ).re - 2*p.1^2)^3, ?_, ?_, ?_, ?_, ?_⟩
  · letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω (fun z : Circle => (z : ℂ)) :=
      contMDiff_coe_sphere
    have hre : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ω (fun z : Circle => (z : ℂ).re) :=
      Complex.reCLM.contDiff.contMDiff.comp hcoe
    have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ω (Prod.fst : ℝ × Circle → ℝ) :=
      contMDiff_fst
    have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ω (Prod.snd : ℝ × Circle → Circle) :=
      contMDiff_snd
    have hg := hre.comp hsnd
    have hp : ContDiff ℝ ω (fun p : ℝ × ℝ => (p.2 - 2*p.1^2)^3) := by fun_prop
    exact hp.contMDiff.comp (hf.prodMk_space hg)
  · intro t ht
    refine ⟨Circle.exp 0, Circle.exp Real.pi, ?_⟩
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_zero, Real.cos_pi]
    intro h
    have hs := sq_nonneg (2*t^2)
    nlinarith [show (1 - 2*t^2)^3 - (-1 - 2*t^2)^3 = 2 + 6*(2*t^2)^2 by ring]
  · convert endpoint using 1 <;> norm_num
  · convert endpoint using 1 <;> norm_num
  · intro h
    rw [ae_iff] at h
    have hz : (volume.restrict (Icc (-1 : ℝ) 1)) (Ioo (-(1/2) : ℝ) (1/2)) = 0 := by
      apply measure_mono_null _ h
      intro t ht
      change ¬ MorseOnCircle (fun z => ((z : ℂ).re - 2*t^2)^3)
      have ht' : -(1/2 : ℝ) < t ∧ t < 1/2 := ht
      apply degenerate
      · nlinarith [sq_nonneg t]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht'.1.le) (sub_nonneg.mpr ht'.2.le)]
    rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_left.mpr, Real.volume_Ioo] at hz
    · norm_num at hz
    · intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

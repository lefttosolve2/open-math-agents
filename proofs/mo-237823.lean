import OMAStatements.S_mo_237823
import Mathlib

/-!
# Holomorphicity of reflection quotients `f(w) / f(w*)` (MathOverflow 237823)

Away from zeros of `f` at `z` and `z*`, `F(w) = f(w) / f(w*)` satisfies `F(z) * F(z*) = 1`
directly. Furthermore, `F` is complex differentiable at `z` iff `w ↦ f(w*)` is complex
differentiable at `z`, which holds iff `deriv f (z*) = 0` by comparing real and purely
imaginary difference-quotient limits.
-/

open Complex Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hfz hfsz hne_z hne_sz F
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · dsimp only [F]
    rw [star_star]
    field_simp [hne_z, hne_sz]
  · intro hF
    have hFz : F z ≠ 0 := div_ne_zero hne_z hne_sz
    have h_ev_f : ∀ᶠ w in 𝓝 z, f w ≠ 0 := hfz.continuousAt.eventually_ne hne_z
    have h_ev_fs : ∀ᶠ w in 𝓝 z, f (star w) ≠ 0 :=
      (hfsz.continuousAt.comp continuous_star.continuousAt).eventually_ne hne_sz
    have h_ev_eq : (fun w => f (star w)) =ᶠ[𝓝 z] (fun w => f w / F w) := by
      filter_upwards [h_ev_f, h_ev_fs] with w hw1 hw2
      dsimp [F]
      field_simp [hw1, hw2]
    have hg : DifferentiableAt ℂ (fun w => f (star w)) z :=
      (hfz.div hF hFz).congr_of_eventuallyEq h_ev_eq
    let t : ℕ → ℂ := fun n => (((n : ℝ) + 1 : ℝ)⁻¹ : ℝ)
    have ht_ne : ∀ n : ℕ, t n ≠ 0 := by
      intro n
      dsimp [t]
      norm_cast
      positivity
    have ht_lim : Tendsto t atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ht_ne⟩
      have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [t, Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp hreal
    have hs_ne : ∀ n : ℕ, I * t n ≠ 0 := fun n => mul_ne_zero I_ne_zero (ht_ne n)
    have hs_lim : Tendsto (fun n => I * t n) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hs_ne⟩
      have hmul := (tendsto_const_nhds (x := I)).mul (tendsto_nhdsWithin_iff.mp ht_lim).1
      simpa using hmul
    have h_neg_s_lim : Tendsto (fun n => -(I * t n)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => neg_ne_zero.mpr (hs_ne n)⟩
      simpa using (tendsto_nhdsWithin_iff.mp hs_lim).1.neg
    have hg_slope := (hasDerivAt_iff_tendsto_slope_zero.mp hg.hasDerivAt)
    have hf_slope := (hasDerivAt_iff_tendsto_slope_zero.mp hfsz.hasDerivAt)
    have h1 : Tendsto (fun n => (t n)⁻¹ • (f (star (z + t n)) - f (star z))) atTop
        (𝓝 (deriv (fun w => f (star w)) z)) := hg_slope.comp ht_lim
    have h1' : Tendsto (fun n => (t n)⁻¹ • (f (star z + t n) - f (star z))) atTop
        (𝓝 (deriv f (star z))) := hf_slope.comp ht_lim
    have heq1_seq : (fun n => (t n)⁻¹ • (f (star (z + t n)) - f (star z))) =
        (fun n => (t n)⁻¹ • (f (star z + t n) - f (star z))) := by
      funext n
      have hst : star (t n) = t n := Complex.conj_ofReal _
      rw [star_add, hst]
    have hpos : deriv (fun w => f (star w)) z = deriv f (star z) :=
      tendsto_nhds_unique (heq1_seq ▸ h1) h1'
    have h2 : Tendsto (fun n => (I * t n)⁻¹ • (f (star (z + I * t n)) - f (star z))) atTop
        (𝓝 (deriv (fun w => f (star w)) z)) := hg_slope.comp hs_lim
    have h2' : Tendsto (fun n => -((-(I * t n))⁻¹ • (f (star z + -(I * t n)) - f (star z)))) atTop
        (𝓝 (-deriv f (star z))) := (hf_slope.comp h_neg_s_lim).neg
    have heq2_seq : (fun n => (I * t n)⁻¹ • (f (star (z + I * t n)) - f (star z))) =
        (fun n => -((-(I * t n))⁻¹ • (f (star z + -(I * t n)) - f (star z)))) := by
      funext n
      have hst : star (I * t n) = -(I * t n) := by
        simp [t]
      rw [star_add, hst, smul_eq_mul, smul_eq_mul, inv_neg, neg_mul, neg_neg]
    have hneg : deriv (fun w => f (star w)) z = -deriv f (star z) :=
      tendsto_nhds_unique (heq2_seq ▸ h2) h2'
    have heq_neg : deriv f (star z) = -deriv f (star z) := hpos.symm.trans hneg
    have hmul : (2 : ℂ) * deriv f (star z) = 0 := by linear_combination heq_neg
    exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
  · intro hderiv
    have hf0 : HasDerivAt f 0 (star z) := by
      rw [← hderiv]
      exact hfsz.hasDerivAt
    rw [hasDerivAt_iff_tendsto] at hf0
    have hg0 : HasDerivAt (fun w => f (star w)) 0 z := by
      rw [hasDerivAt_iff_tendsto]
      have hcomp := hf0.comp continuous_star.continuousAt.tendsto
      simpa only [Function.comp_def, smul_zero, sub_zero, ← star_sub, norm_star] using hcomp
    exact hfz.div hg0.differentiableAt hne_sz

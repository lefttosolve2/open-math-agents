import OMAStatements.S_mo_338042
import Mathlib

/-!
# Proof for MathOverflow 338042

If `f, g : ℝ → ℝ` are `2π`-periodic and `C^k`, then `h(x) = f(g(x))` is `2π`-periodic and `C^k`.
By repeated integration by parts for periodic functions and the Riemann–Lebesgue lemma on
`[0, 2π]`, the Fourier coefficients satisfy `n^k * ‖coeff h n‖ → 0` as `n → ∞`.
-/

open Filter
open scoped Topology

/-- Proof of `OMA.S_mo_338042.main`: for `2π`-periodic `C^k` real functions `f` and `g`,
the `n`-th Fourier coefficient of `f ∘ g` satisfies `n ^ k * ‖coeff (f ∘ g) n‖ → 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_338042.main := by
  intro k f g hf_per hg_per hf_cd hg_cd
  have hper : Function.Periodic (fun x => (f (g x) : ℂ)) (2 * Real.pi) := by
    intro x
    simp [hg_per x]
  have hcd : ContDiff ℝ k (fun x => (f (g x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hf_cd.comp hg_cd)
  suffices hmain : ∀ (m : ℕ) (F : ℝ → ℂ),
      Function.Periodic F (2 * Real.pi) → ContDiff ℝ m F →
      Tendsto (fun n : ℕ => (n : ℝ) ^ m * ‖OMA.S_mo_338042.coeff F n‖) atTop (𝓝 0) from
    hmain k _ hper hcd
  intro m
  induction m with
  | zero =>
    intro F _ hcdF
    have hrl := Real.tendsto_integral_exp_smul_cocompact
      (Set.indicator (Set.Ioc 0 (2 * Real.pi)) F)
    have htw : Tendsto (fun n : ℕ => (n : ℝ) / (2 * Real.pi)) atTop (cocompact ℝ) := by
      refine Filter.Tendsto.mono_right ?_ atTop_le_cocompact
      rw [Filter.tendsto_atTop]
      intro b
      rw [Filter.eventually_atTop]
      refine ⟨Nat.ceil (b * (2 * Real.pi)), fun n hn => ?_⟩
      have hle : b * (2 * Real.pi) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      exact (le_div_iff₀ (by positivity)).mpr hle
    have hrl_nat := hrl.comp htw
    have hrel : ∀ n : ℕ,
        ∫ v : ℝ, Real.fourierChar (-(v * ((n : ℝ) / (2 * Real.pi)))) •
            Set.indicator (Set.Ioc 0 (2 * Real.pi)) F v =
          (2 * Real.pi : ℝ) • OMA.S_mo_338042.coeff F n := by
      intro n
      have hind_smul :
          (fun v : ℝ => Real.fourierChar (-(v * ((n : ℝ) / (2 * Real.pi)))) •
              Set.indicator (Set.Ioc 0 (2 * Real.pi)) F v) =
            Set.indicator (Set.Ioc 0 (2 * Real.pi))
              (fun v => (fourier (-(n : ℤ))) (v : AddCircle (2 * Real.pi - 0)) • F v) := by
        ext v
        by_cases hv : v ∈ Set.Ioc 0 (2 * Real.pi)
        · simp only [Set.indicator_of_mem hv]
          change ((Real.fourierChar (-(v * ((n : ℝ) / (2 * Real.pi)))) : Circle) : ℂ) * F v =
            (fourier (-(n : ℤ))) (v : AddCircle (2 * Real.pi - 0)) * F v
          rw [fourier_coe_apply, Real.fourierChar_apply]
          congr 1
          push_cast
          rw [sub_zero]
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          congr 1
          field_simp [hpi]
        · simp [Set.indicator_of_notMem hv]
      rw [hind_smul, MeasureTheory.integral_indicator measurableSet_Ioc]
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      rw [OMA.S_mo_338042.coeff, fourierCoeffOn_eq_integral]
      simp only [one_div, smul_smul]
      have hmul : (2 * Real.pi : ℝ) * (2 * Real.pi - 0)⁻¹ = 1 := by
        rw [sub_zero]
        exact mul_inv_cancel₀ (by positivity)
      rw [hmul, one_smul]
    have hrl_coeff : Tendsto (fun n : ℕ => OMA.S_mo_338042.coeff F n) atTop (𝓝 0) := by
      have hscaled : Tendsto (fun n : ℕ => ((2 * Real.pi : ℝ)⁻¹) •
          ((2 * Real.pi : ℝ) • OMA.S_mo_338042.coeff F n)) atTop
          (𝓝 (((2 * Real.pi : ℝ)⁻¹) • (0 : ℂ))) :=
        (hrl_nat.congr (fun n => hrel n)).const_smul _
      have heq_fn : (fun n : ℕ => ((2 * Real.pi : ℝ)⁻¹) •
          ((2 * Real.pi : ℝ) • OMA.S_mo_338042.coeff F n)) =
          (fun n : ℕ => OMA.S_mo_338042.coeff F n) := by
        ext n
        rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      rw [heq_fn, smul_zero] at hscaled
      exact hscaled
    simpa using hrl_coeff.norm
  | succ m ih =>
    intro F hperF hcdF
    have hcd_deriv : ContDiff ℝ m (deriv F) := by
      rw [Nat.cast_succ] at hcdF
      exact (contDiff_succ_iff_deriv.mp hcdF).2.2
    have hd : Differentiable ℝ F := hcdF.differentiable (by simp)
    have hper_deriv : Function.Periodic (deriv F) (2 * Real.pi) := by
      intro x
      have hcomp : HasDerivAt (F ∘ fun y : ℝ => y + 2 * Real.pi)
          ((1 : ℝ) • deriv F (x + 2 * Real.pi)) x :=
        (hd (x + 2 * Real.pi)).hasDerivAt.scomp x
          ((hasDerivAt_id' x).add_const (2 * Real.pi))
      have hderiv : deriv (F ∘ fun y : ℝ => y + 2 * Real.pi) x =
          (1 : ℝ) • deriv F (x + 2 * Real.pi) := hcomp.deriv
      have heq : (F ∘ fun y : ℝ => y + 2 * Real.pi) = F := funext hperF
      rw [heq, one_smul] at hderiv
      exact hderiv.symm
    have hih := ih (deriv F) hper_deriv hcd_deriv
    refine hih.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnz : (n : ℤ) ≠ 0 := by omega
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcont_d : Continuous (deriv F) := hcd_deriv.continuous
    have hibp := fourierCoeffOn_of_hasDerivAt (by positivity : (0 : ℝ) < 2 * Real.pi)
      hnz (fun x _ => (hd x).hasDerivAt) (hcont_d.intervalIntegrable 0 (2 * Real.pi))
    have hbd : F (2 * Real.pi) - F 0 = 0 := by
      have := hperF 0
      rw [zero_add] at this
      rw [this, sub_self]
    have hcoeff_eq : OMA.S_mo_338042.coeff F n =
        ((n : ℂ) * Complex.I)⁻¹ * OMA.S_mo_338042.coeff (deriv F) n := by
      rw [OMA.S_mo_338042.coeff, hibp, hbd, OMA.S_mo_338042.coeff]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hpi, hnc, Complex.I_ne_zero]
      ring
    rw [hcoeff_eq, norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    have hcancel : (n : ℝ) ^ (m + 1) * ((n : ℝ)⁻¹ * ‖OMA.S_mo_338042.coeff (deriv F) n‖) =
        (n : ℝ) ^ m * ‖OMA.S_mo_338042.coeff (deriv F) n‖ := by
      rw [pow_succ]
      field_simp [hn_ne]
    exact hcancel.symm

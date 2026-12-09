import OMAStatements.S_mo_353251
import Mathlib

-- Problem: mo-353251
-- Upstream: https://mathoverflow.net/questions/353251
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux353251
open OMA.S_mo_353251 MeasureTheory Set

theorem summ (α : ℝ) (hα : 1 ≤ α) (z : ℝ) :
    Summable (fun k : ℕ => z ^ k / ((k.factorial : ℝ) ^ α)) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |z|) (fun k => ?_)
  have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
  have h1 : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ α := by
    calc (k.factorial : ℝ) = (k.factorial : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hf hα
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) ^ α)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1

theorem gamma_int (k : ℕ) : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ k = k.factorial := by
  have h := Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [h]
  congr 1
  funext t
  congr 1
  rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast]

theorem gamma_intble (k : ℕ) : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ k) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  convert h using 2 with t
  rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast]

theorem key (α z : ℝ) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ((z * t) ^ k / ((k.factorial : ℝ) ^ (α + 1))) =
      z ^ k / ((k.factorial : ℝ) ^ α) := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have e : (fun t : ℝ => Real.exp (-t) * ((z * t) ^ k / ((k.factorial : ℝ) ^ (α + 1)))) =
      fun t => (z ^ k / ((k.factorial : ℝ) ^ (α + 1))) * (Real.exp (-t) * t ^ k) := by
    funext t; rw [mul_pow]; ring
  rw [e, integral_const_mul, gamma_int, Real.rpow_add_one hf.ne']
  field_simp

end OMA.Aux353251

open OMA.Aux353251 OMA.S_mo_353251 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_353251.main := by
  refine ⟨summ, ?_, ?_⟩
  · intro z
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp [besselLike, Real.rpow_one]
  · intro α hα z
    set F : ℕ → ℝ → ℝ := fun k t =>
      Real.exp (-t) * ((z * t) ^ k / ((k.factorial : ℝ) ^ (α + 1))) with hF
    have hint : ∀ k, Integrable (F k) (volume.restrict (Ioi 0)) := by
      intro k
      have := (gamma_intble k).const_mul (z ^ k / ((k.factorial : ℝ) ^ (α + 1)))
      refine this.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only [hF]; rw [mul_pow]; ring
    have hnorm : ∀ k, ∫ t in Ioi (0 : ℝ), ‖F k t‖ = |z| ^ k / ((k.factorial : ℝ) ^ α) := by
      intro k
      rw [← key α |z| k]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      simp only [hF]
      have ht' : (0 : ℝ) < t := ht
      simp only [norm_mul, norm_div, norm_pow, Real.norm_eq_abs]
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos ht',
        abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ) ^ (α + 1))]
    have hsum : Summable fun k => ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
      simp_rw [hnorm]; exact summ α hα |z|
    have := integral_tsum_of_summable_integral_norm hint hsum
    unfold besselLike
    rw [← tsum_congr (fun k => key α z k), this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [hF]
    rw [tsum_mul_left]

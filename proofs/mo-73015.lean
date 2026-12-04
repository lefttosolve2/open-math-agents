import OMAStatements.S_mo_73015
import Mathlib

open scoped ENNReal

namespace OMA.X_mo_73015

open OMA.S_mo_73015 Set MeasureTheory

lemma quadratic_remainder (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (m x M : ℝ)
    (hb : ∀ t ∈ uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  by_cases h : m = x
  · subst x
    simp [quadraticTaylor]
  have hg' : ContDiffOn ℝ (2 + 1 : ℕ) g (uIcc m x) := (hg.of_le le_top).contDiffOn
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) h hg'
  have h₁ : iteratedDerivWithin 1 g (uIcc m x) m = deriv g m := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) (hg.of_le le_top).contDiffAt
      left_mem_uIcc, iteratedDeriv_one]
  have h₂ : iteratedDerivWithin 2 g (uIcc m x) m = iteratedDeriv 2 g m :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) (hg.of_le le_top).contDiffAt left_mem_uIcc
  have hquad : taylorWithinEval g 2 (uIcc m x) m x = quadraticTaylor g m x := by
    rw [show (2 : ℕ) = (1 + 1) from rfl, taylorWithinEval_succ, show (1 : ℕ) = (0 + 1) from rfl]
    norm_num [taylorWithinEval_succ, taylor_within_zero_eval, h₁, h₂, quadraticTaylor, smul_eq_mul]
    ring
  rw [hquad] at he
  rw [he, abs_div, abs_mul, abs_pow]
  norm_num
  have ht' := hb t (uIoo_subset_uIcc_self ht)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (by positivity)) (by norm_num)

end OMA.X_mo_73015

open OMA.S_mo_73015 OMA.X_mo_73015 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM
  let m := ∫ z, X z ∂μ
  let Y : Ω → ℝ := fun ω => X ω - m
  let Q : Ω → ℝ := fun ω => quadraticTaylor g m (X ω)
  change |(∫ ω, g (X ω) ∂μ) - (∫ ω, Q ω ∂μ)| ≤ M / 6 * ∫ ω, |Y ω| ^ 3 ∂μ
  have hY : MemLp Y 3 μ := hX.sub (memLp_const m)
  have hY₁ : Integrable Y μ := hY.integrable (by norm_num)
  have hY₂ : Integrable (fun ω => Y ω ^ 2) μ := (hY.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq
  have hY₃ : Integrable (fun ω => |Y ω| ^ 3) μ := by
    have he (y : ℝ) : ‖y‖ ^ (3 : ℝ≥0∞).toReal = |y| ^ (3 : ℕ) := by
      rw [Real.norm_eq_abs, ENNReal.toReal_ofNat]
      exact Real.rpow_natCast _ 3
    simpa only [he] using hY.integrable_norm_rpow'
  have hQ : Integrable Q μ :=
    ((integrable_const (g m)).add (hY₁.const_mul (deriv g m))).add (hY₂.const_mul _)
  have hpt : ∀ᵐ ω ∂μ, |g (X ω) - Q ω| ≤ M / 6 * |Y ω| ^ 3 := by
    filter_upwards [hM] with ω hω
    exact quadratic_remainder g hg m (X ω) M hω
  have hdiff : Integrable (fun ω => g (X ω) - Q ω) μ := by
    refine (hY₃.const_mul (M / 6)).mono' ?_ ?_
    · exact (hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub hQ.aestronglyMeasurable
    · simpa only [Real.norm_eq_abs] using hpt
  have hGX : Integrable (fun ω => g (X ω)) μ := (hdiff.add hQ).congr (ae_of_all _ fun ω => sub_add_cancel _ _)
  rw [← integral_sub hGX hQ, ← integral_const_mul]
  have hnorm := norm_integral_le_integral_norm (μ := μ) (fun ω => g (X ω) - Q ω)
  simp only [Real.norm_eq_abs] at hnorm
  exact hnorm.trans (integral_mono_ae hdiff.abs (hY₃.const_mul _) hpt)

import OMAStatements.S_arxiv_2108_11612
import Mathlib

open MeasureTheory ProbabilityTheory Real Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main := by
  intro q hq
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| ^ q =
      (√(2 * π))⁻¹ * (|x| ^ q * exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    ring_nf
  simp_rw [hpdf, integral_const_mul]
  have hint : Integrable (fun x : ℝ => |x| ^ q * exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    let k : ℕ := ⌈q⌉₊
    have hdom : ∀ x : ℝ,
        ‖|x| ^ q * exp (-(1 / 2 : ℝ) * x ^ 2)‖ ≤
        (1 + x ^ (2 * k)) * exp (-(1 / 2 : ℝ) * x ^ 2) := by
      intro x
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      by_cases hx1 : |x| ≤ 1
      · have : |x| ^ q ≤ 1 := rpow_le_one (abs_nonneg x) hx1 (by linarith)
        have hnn : 0 ≤ x ^ (2 * k) := by
          rw [pow_mul]
          exact pow_nonneg (sq_nonneg x) k
        linarith
      · push Not at hx1
        have h1 : |x| ^ q ≤ |x| ^ ((2 * k : ℕ) : ℝ) := by
          refine rpow_le_rpow_of_exponent_le hx1.le ?_
          push_cast
          linarith [Nat.le_ceil q]
        rw [rpow_natCast, pow_mul, sq_abs, ← pow_mul] at h1
        linarith
    have hint_dom : Integrable (fun x : ℝ => (1 + x ^ (2 * k)) * exp (-(1 / 2 : ℝ) * x ^ 2)) := by
      simp_rw [add_mul, one_mul]
      refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).add ?_
      have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (s := ((2 * k : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
      exact h.congr (Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [rpow_natCast])
    have hcont : Continuous (fun x : ℝ => |x| ^ q * exp (-(1 / 2 : ℝ) * x ^ 2)) := by
      refine Continuous.mul ?_ (by fun_prop)
      exact continuous_abs.rpow_const fun x => Or.inr (by linarith)
    exact hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
  have hsplit : (∫ x : ℝ, |x| ^ q * exp (-(1 / 2 : ℝ) * x ^ 2)) =
      2 * ∫ x in Ioi (0 : ℝ), x ^ q * exp (-(1 / 2 : ℝ) * x ^ (2 : ℝ)) := by
    rw [← integral_add_compl measurableSet_Ioi hint]
    have hcompl : (Ioi (0 : ℝ))ᶜ = Iic 0 := compl_Ioi
    rw [hcompl]
    have hneg_int : ∫ x in Iic (0 : ℝ), |x| ^ q * exp (-(1 / 2 : ℝ) * x ^ 2) =
        ∫ x in Ioi (0 : ℝ), |x| ^ q * exp (-(1 / 2 : ℝ) * x ^ 2) := by
      have h0 : Iic (0 : ℝ) = Iic (-(0 : ℝ)) := by simp
      rw [h0, ← integral_comp_neg_Ioi]
      simp [abs_neg]
    rw [hneg_int, ← two_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [mem_Ioi] at hx
    rw [abs_of_pos hx, rpow_two]
  rw [hsplit]
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := q) (b := (1 / 2 : ℝ))
    (by norm_num) (by linarith) (by norm_num)
  rw [hgam]
  have hpow : ((1 / 2 : ℝ)) ^ (-(q + 1) / 2) = (2 : ℝ) ^ (q / 2) * √2 := by
    rw [one_div, inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show -(-(q + 1) / 2) = q / 2 + 1 / 2 by ring]
    rw [rpow_add (by norm_num : (0 : ℝ) < 2), sqrt_eq_rpow]
  rw [hpow, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2 : √2 ≠ 0 := by positivity
  have hsqp : √π ≠ 0 := by positivity
  field_simp [hsq2, hsqp]

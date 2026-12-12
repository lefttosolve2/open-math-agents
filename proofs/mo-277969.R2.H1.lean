import OMAReductions.R_mo_277969_R2
import Mathlib

/-!
Use the gamma integral for each factorial. The generating function of the integers
then sums the resulting integrands, with a geometric majorant on the positive half line.
The integral formula also appears in Gary's answer at
https://math.stackexchange.com/questions/4143385/closed-form-expression-for-the-series-sum-n-nn.
-/

namespace OMA.P_mo_277969_R2_H1

open OMA.S_mo_277969 MeasureTheory Set

private noncomputable def f (x : ℝ) : ℝ := x * Real.exp (-x)

private noncomputable def F (n : ℕ) (x : ℝ) : ℝ := (n + 1 : ℝ) * (f x) ^ (n + 1)

private lemma f_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x ∧ f x ≤ 1 / 2 := by
  constructor
  · exact mul_nonneg hx (Real.exp_pos _).le
  · have h := Real.add_one_le_exp (x / 2)
    have hexp : 2 * x ≤ Real.exp x := by
      calc
        2 * x ≤ (1 + x / 2) ^ 2 := by nlinarith [sq_nonneg (1 - x / 2)]
        _ ≤ Real.exp (x / 2) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          linarith
        _ = Real.exp x := by rw [pow_two, ← Real.exp_add]; congr 1; ring
    have hm := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_assoc] at hm
    dsimp [f]
    linarith

private lemma f_integrable : IntegrableOn f (Ioi (0 : ℝ)) := by
  change IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Ioi 0)
  simpa only [Real.rpow_one, neg_one_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num))

private lemma integral_F (n : ℕ) : (∫ x in Ioi (0 : ℝ), F n x) = term n := by
  have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hg := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n + 1 : ℕ))
    (b := (n + 1 : ℕ)) (by norm_num) (by linarith) hpos
  simp only [Real.rpow_natCast, Real.rpow_one, div_one] at hg
  calc
    (∫ x in Ioi (0 : ℝ), F n x) =
        (n + 1 : ℝ) * ∫ x in Ioi (0 : ℝ), x ^ (n + 1) * Real.exp ((-(n + 1 : ℕ) : ℝ) * x) := by
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [F, f, mul_pow, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    _ = term n := by
      rw [hg, Real.rpow_neg hpos.le, ← Nat.cast_succ (n + 1),
        Real.rpow_natCast, Nat.cast_succ (n + 1), Real.Gamma_nat_eq_factorial, term]
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp

private lemma pointwise_sum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ F n x) (f x / (1 - f x) ^ 2) := by
  obtain ⟨h0, h1⟩ := f_bounds hx.le
  have hnorm : ‖f x‖ < 1 := by rw [Real.norm_of_nonneg h0]; linarith
  have hs : HasSum (fun n : ℕ ↦ ((n + 1).choose 1 : ℝ) * (f x) ^ n * f x)
      ((1 / (1 - f x) ^ 2) * f x) :=
    (hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm).mul_right (f x)
  have he : f x / (1 - f x) ^ 2 = (1 / (1 - f x) ^ 2) * f x := by
    rw [one_div, div_eq_mul_inv, mul_comm]
  rw [he]
  simpa only [F, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc]
    using hs

theorem series_eq_integral :
    Summable term ∧ (∑' n : ℕ, term n) = ∫ x in Ioi (0 : ℝ), f x / (1 - f x) ^ 2 := by
  let bound (n : ℕ) (x : ℝ) := ((n + 1 : ℝ) * (1 / 2) ^ n) * f x
  have hb : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * (1 / 2) ^ n) := by
    simpa [Nat.choose_one_right] using
      (hasSum_choose_mul_geometric_of_norm_lt_one 1
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
  have h : HasSum (fun n ↦ ∫ x in Ioi (0 : ℝ), F n x)
      (∫ x in Ioi (0 : ℝ), f x / (1 - f x) ^ 2) := by
    apply hasSum_integral_of_dominated_convergence bound
    · intro n
      have hf : Continuous f := continuous_id.mul (Real.continuous_exp.comp continuous_neg)
      exact ((continuous_const.mul (hf.pow (n + 1))).aestronglyMeasurable :
        AEStronglyMeasurable (F n) _)
    · intro n
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
      obtain ⟨h0, h1⟩ := f_bounds (le_of_lt (mem_Ioi.mp hx))
      rw [F, Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg h0 _)), pow_succ,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 _) (by positivity)) h0
    · exact Filter.Eventually.of_forall fun x ↦ hb.mul_right (f x)
    · simpa only [bound, tsum_mul_right] using
        f_integrable.const_mul (∑' n : ℕ, (n + 1 : ℝ) * (1 / 2) ^ n)
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
      exact pointwise_sum (mem_Ioi.mp hx)
  simp only [integral_F] at h
  exact ⟨h.summable, h.tsum_eq⟩

end OMA.P_mo_277969_R2_H1

theorem OMA.solution : OMA.R_mo_277969_R2.H1 :=
  OMA.P_mo_277969_R2_H1.series_eq_integral

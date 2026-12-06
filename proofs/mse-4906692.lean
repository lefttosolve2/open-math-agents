import OMAStatements.S_mse_4906692
import Mathlib

/-!
# Power comparisons for the Flint Hills terms and series (MSE 4906692)

From `C * n^s ≤ |sin n|` for `n > 0` (`C > 0`), we obtain
`0 ≤ term n ≤ (C ^ 2)⁻¹ * (n : ℝ) ^ (-(3 + 2 * s))` for all `n ≥ 1`, which
yields `Tendsto term atTop (nhds 0)` for `s > -3 / 2` by squeezing and
`Summable term` for `s > -1` by `p`-series comparison.
-/

open Filter

private lemma term_nonneg (n : ℕ) : 0 ≤ OMA.S_mse_4906692.term n := by
  unfold OMA.S_mse_4906692.term
  positivity

private lemma term_le_rpow {C s : ℝ} (hC : 0 < C)
    (h : ∀ n : ℕ, 0 < n → C * (n : ℝ) ^ s ≤ |Real.sin n|)
    {n : ℕ} (hn : 0 < n) :
    OMA.S_mse_4906692.term n ≤ (C ^ 2)⁻¹ * ((n : ℝ) ^ (3 + 2 * s))⁻¹ := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsin_le : C * (n : ℝ) ^ s ≤ |Real.sin n| := h n hn
  have hlhs_nonneg : 0 ≤ C * (n : ℝ) ^ s := mul_nonneg hC.le (Real.rpow_nonneg hnr.le s)
  have hsq : (C * (n : ℝ) ^ s) ^ 2 ≤ (Real.sin n) ^ 2 := by
    rw [← sq_abs (Real.sin n)]
    exact pow_le_pow_left₀ hlhs_nonneg hsin_le 2
  have hrpow : (n : ℝ) ^ (3 + 2 * s) = (n : ℝ) ^ 3 * ((n : ℝ) ^ s) ^ 2 := by
    rw [Real.rpow_add hnr, show (3 : ℝ) = ((3 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast,
      mul_comm 2 s, Real.rpow_mul hnr.le, Real.rpow_two]
  have hden_pos : 0 < C ^ 2 * (n : ℝ) ^ (3 + 2 * s) :=
    mul_pos (sq_pos_of_pos hC) (Real.rpow_pos_of_pos hnr _)
  have hden_le : C ^ 2 * (n : ℝ) ^ (3 + 2 * s) ≤ (n : ℝ) ^ 3 * (Real.sin n) ^ 2 := by
    calc C ^ 2 * (n : ℝ) ^ (3 + 2 * s)
        = (n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2 := by rw [hrpow]; ring
      _ ≤ (n : ℝ) ^ 3 * (Real.sin n) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
  unfold OMA.S_mse_4906692.term
  rw [one_div, ← mul_inv]
  exact inv_anti₀ hden_pos hden_le

theorem OMA.solution : type_of% @OMA.S_mse_4906692.main := by
  intro C s hC h
  constructor
  · intro hs
    have hpos : 0 < 3 + 2 * s := by linarith
    have htend_rpow : Tendsto (fun n : ℕ => ((n : ℝ) ^ (3 + 2 * s))⁻¹) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(3 + 2 * s))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop hpos
      have h2 := h1.comp tendsto_natCast_atTop_atTop
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg n)]
    have htend_bd : Tendsto (fun n : ℕ => (C ^ 2)⁻¹ * ((n : ℝ) ^ (3 + 2 * s))⁻¹) atTop (nhds 0) := by
      simpa using htend_rpow.const_mul (C ^ 2)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_bd ?_ ?_
    · exact Eventually.of_forall term_nonneg
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact term_le_rpow hC h hn
  · intro hs
    have hgt : 1 < 3 + 2 * s := by linarith
    have hsum_base : Summable (fun n : ℕ => ((n : ℝ) ^ (3 + 2 * s))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hgt
    have hsum_bd : Summable (fun n : ℕ => (C ^ 2)⁻¹ * ((n : ℝ) ^ (3 + 2 * s))⁻¹) :=
      hsum_base.mul_left (C ^ 2)⁻¹
    refine Summable.of_nonneg_of_le term_nonneg (fun n => ?_) hsum_bd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · unfold OMA.S_mse_4906692.term
      simp
      positivity
    · exact term_le_rpow hC h hn

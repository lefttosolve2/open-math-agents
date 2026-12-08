import OMAStatements.S_mo_470403
import Mathlib.Tactic

open Real
open OMA.S_mo_470403

private theorem sign_abs {s : ℝ} (hs : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private theorem sign_sq {s : ℝ} (hs : s = 1 ∨ s = -1) : s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private theorem mul_sign {e d : ℝ} (he : e = 1 ∨ e = -1) (hd : d = 1 ∨ d = -1) :
    e * d = 1 ∨ e * d = -1 := by
  rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

private theorem sign_factor {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℝ) :
    1 - s * z = (1 - z) ^ (if s = 1 then 1 else 0 : ℕ) * residualFactor s z := by
  rcases hs with rfl | rfl <;> norm_num [residualFactor]

private theorem stable_products (u e d : ℝ) (hu : u ≠ 0) (he : e = 1 ∨ e = -1) :
    u * stable u e d = e * d ∧ e * stable u e d = d / u := by
  unfold stable
  constructor
  · field_simp
  · rw [mul_div_assoc', ← mul_assoc, ← pow_two, sign_sq he, one_mul]

private theorem rational_value (u e d z : ℝ) (hu : 1 < u)
    (he : e = 1 ∨ e = -1) (hd : d = 1 ∨ d = -1) (hz : |z| < 1 / u) :
    zetaSeries u e d z =
      (1 - e * z) * (1 - (e * d) * z) / ((1 - u * z) * (1 - (d / u) * z)) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hsmall : 1 / u < 1 := (div_lt_iff₀ hu0).mpr (by simpa using hu)
  have h1 : |u * z| < 1 := by
    rw [abs_mul, abs_of_pos hu0, mul_comm]
    exact (lt_div_iff₀ hu0).mp hz
  have h2 : |e * z| < 1 := by rw [abs_mul, sign_abs he, one_mul]; exact hz.trans hsmall
  have h3 : |e * d * z| < 1 := by
    rw [abs_mul, sign_abs (mul_sign he hd), one_mul]
    exact hz.trans hsmall
  have h4 : |d / u * z| < 1 := by
    rw [abs_mul, abs_div, sign_abs hd, abs_of_pos hu0]
    exact (mul_le_mul_of_nonneg_right hsmall.le (abs_nonneg z)).trans_lt
      (by simpa using hz.trans hsmall)
  have hpos (a : ℝ) (h : |a| < 1) : 0 < 1 - a := sub_pos.mpr ((le_abs_self a).trans_lt h)
  obtain ⟨hstable1, hstable2⟩ := stable_products u e d hu0.ne' he
  have hs := (((hasSum_pow_div_log_of_abs_lt_one h1).sub
    (hasSum_pow_div_log_of_abs_lt_one h2)).sub
    (hasSum_pow_div_log_of_abs_lt_one h3)).add
    (hasSum_pow_div_log_of_abs_lt_one h4)
  have hterm (n : ℕ) :
      fixedCount u e d (n + 1) * z ^ (n + 1) / (n + 1) =
        (u * z) ^ (n + 1) / (n + 1) - (e * z) ^ (n + 1) / (n + 1) -
        (e * d * z) ^ (n + 1) / (n + 1) + (d / u * z) ^ (n + 1) / (n + 1) := by
    unfold fixedCount
    rw [← hstable1, ← hstable2]
    simp only [mul_pow]
    ring
  have hseries : HasSum (fun n : ℕ => fixedCount u e d (n + 1) * z ^ (n + 1) / (n + 1))
      (-log (1 - u * z) - -log (1 - e * z) - -log (1 - e * d * z) +
        -log (1 - d / u * z)) := by
    simpa only [hterm] using hs
  unfold zetaSeries
  rw [hseries.tsum_eq]
  simp only [sub_neg_eq_add, exp_add, exp_neg, exp_log (hpos _ h1),
    exp_log (hpos _ h2), exp_log (hpos _ h3), exp_log (hpos _ h4)]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_470403.main := by
  intro u e d hu he hd
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hsign := mul_sign he hd
  have hd' : d / u < 1 := (div_lt_iff₀ hu0).2 (by rcases hd with rfl | rfl <;> linarith)
  have hden : (1 - u * 1) * (1 - (d / u) * 1) ≠ 0 :=
    mul_ne_zero (by simp; linarith) (by simp; linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [rational_value u e d z hu he hd hz, sign_factor he z, sign_factor hsign z]
    unfold orderAtOne regular
    rw [pow_add]
    ring
  · have hnum : Continuous fun z => residualFactor e z * residualFactor (e * d) z := by
      unfold residualFactor
      split <;> split <;> fun_prop
    have hden' : Continuous fun z : ℝ => (1 - u * z) * (1 - (d / u) * z) := by fun_prop
    exact hnum.continuousAt.div hden'.continuousAt hden
  · have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu.ne'
    have hu2 : u + 1 ≠ 0 := by positivity
    have hu3 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.ne
    have hu4 : 1 + u ≠ 0 := by positivity
    have huu : 1 < u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    have hsq1 : u ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr huu.ne'
    have hsq2 : 1 - u ^ 2 ≠ 0 := sub_ne_zero.mpr huu.ne
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;>
      norm_num [regular, leadingCount, residualFactor, orderAtOne, stable, fixedCount] <;>
      field_simp [hu0.ne', hu1, hu2, hu3, hu4, hsq1, hsq2] <;> ring
  · have hfac (s : ℝ) : 0 < residualFactor s 1 := by
      unfold residualFactor
      split <;> norm_num
    exact div_ne_zero (mul_ne_zero (hfac _).ne' (hfac _).ne') hden

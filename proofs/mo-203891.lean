import OMAStatements.S_mo_203891
import Mathlib
open OMA.S_mo_203891

theorem OMA.solution : type_of% @OMA.S_mo_203891.main := by
  intro s t hs ht hn
  unfold stretch
  rw [show deriv (fun w : ℂ => w^2) s = 2*s by simpa using (hasDerivAt_pow 2 s).deriv]
  simp only [deriv_const, deriv_id, id_eq, mul_zero, zero_sub, norm_neg, mul_one, sub_zero]
  rw [show s^2 - s*(2*s) = -(s^2) by ring, norm_neg, norm_pow]
  let a := ‖s‖^2
  let b := ‖t‖^2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 < b := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have ha1 : a ≤ 1 := by dsimp [a]; nlinarith [mul_nonneg (norm_nonneg s) (sub_nonneg.mpr hs)]
  have hb1 : b ≤ 1 := by dsimp [b]; nlinarith [mul_nonneg (norm_nonneg t) (sub_nonneg.mpr ht)]
  change 1/9 ≤ (1+a)^2 * (‖t*(2*s)‖^2 + a^2 + b) / (a^2+b+a)^2
  apply (le_div_iff₀ (by positivity : 0 < (a^2+b+a)^2)).2
  have h : (a^2+b+a)^2 ≤ (2*a+b)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  have h' : (2*a+b)^2 ≤ 9*(a^2+b) := by
    nlinarith [sq_nonneg (a-b), mul_nonneg hb.le (sub_nonneg.mpr hb1)]
  have h'' : 1 ≤ (1+a)^2 := by nlinarith [sq_nonneg a]
  nlinarith [mul_nonneg (sub_nonneg.mpr h'') (show 0 ≤ ‖t*(2*s)‖^2+a^2+b by positivity), sq_nonneg ‖t*(2*s)‖]

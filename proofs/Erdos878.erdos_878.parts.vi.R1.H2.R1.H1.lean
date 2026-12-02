import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1_H2_R1
import Mathlib

/-! Comparison lemma for three iterated logarithms. -/

open Filter

private theorem dyadicLog_le (n : ℕ) (hn : 0 < n) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have htwo : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh ⊢
    linarith
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  nlinarith only [hl, mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]

theorem OMA.solution : OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1.H1 := by
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp h1
  have h3 : Tendsto (fun n : ℕ => Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp h2
  filter_upwards [eventually_ge_atTop (1 : ℕ), h1.eventually_gt_atTop 0,
    h2.eventually_gt_atTop (max 0 (Real.log 2)), h3.eventually_gt_atTop (max 0 (Real.log 4))] with n hn hp hq hr
  let x := Real.log (n : ℝ)
  let y := Real.log x
  let z := Real.log y
  let m := Nat.log 2 n
  let j := Nat.log 2 m
  have hx : 0 < x := hp
  have hy : 0 < y := (le_max_left _ _).trans_lt hq
  have hz : 0 < z := (le_max_left _ _).trans_lt hr
  have hlog2 : Real.log 2 ≤ y := (le_max_right _ _).trans hq.le
  have hlog4 : Real.log 4 ≤ z := (le_max_right _ _).trans hr.le
  change (Nat.log 2 j : ℝ) ≤ 4 * z
  by_cases hj0 : j = 0
  · simp only [hj0, show Nat.log 2 0 = 0 from rfl, Nat.cast_zero]
    positivity
  have hm0 : 0 < m := by
    by_contra! h
    exact hj0 (by simp [j, Nat.eq_zero_of_le_zero h])
  have hm : (m : ℝ) ≤ 2 * x := dyadicLog_le n (by omega)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hj : (j : ℝ) ≤ 4 * y := by
    have hcomp := Real.log_le_log hmR hm
    rw [Real.log_mul (by norm_num) hx.ne'] at hcomp
    have hj' := dyadicLog_le m hm0
    change (j : ℝ) ≤ 2 * Real.log (m : ℝ) at hj'
    linarith
  have hjR : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
  have hcomp := Real.log_le_log hjR hj
  rw [Real.log_mul (by norm_num) hy.ne'] at hcomp
  have hh := dyadicLog_le j (Nat.pos_of_ne_zero hj0)
  linarith

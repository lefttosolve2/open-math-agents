import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R1

/-! Interpolation of bounded partial sums between consecutive scales.
Shorter proof by @kumagi, following the bracketing argument of @Oceanswave. -/

open Finset

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R1.H1 := by
  intro a u bounded initial mono ratio avg
  have interval (n : ℕ) : Icc 1 n = Ioc 0 n := Icc_succ_left_eq_Ioc 0 n
  simp_rw [interval] at avg ⊢
  rw [Metric.tendsto_atTop] at ratio avg ⊢
  intro ε hε
  obtain ⟨i, hi⟩ := avg (ε/2) (half_pos hε)
  obtain ⟨j, hj⟩ := ratio (ε/2) (half_pos hε)
  refine ⟨u (max i j), fun N hN => ?_⟩
  let m := Nat.findGreatest (fun k => u k ≤ N) N
  have index : max i j ≤ N := mono.le_apply.trans hN
  have hm : max i j ≤ m := Nat.le_findGreatest index hN
  have left : u m ≤ N := Nat.findGreatest_spec (P := fun k => u k ≤ N) index hN
  have right : N < u (m+1) := by
    by_contra! h
    have := Nat.le_findGreatest (P := fun k => u k ≤ N) (mono.le_apply.trans h) h
    exact (Nat.not_succ_le_self m) this
  have pos : (0 : ℝ) < u m := by exact_mod_cast initial.trans (mono.monotone (Nat.zero_le m))
  have leN : (u m : ℝ) ≤ N := by exact_mod_cast left
  have leNext : (N : ℝ) ≤ u (m+1) := by exact_mod_cast right.le
  have headBound := hi m ((le_max_left i j).trans hm)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos pos, div_lt_iff₀ pos] at headBound
  have gap := hj m ((le_max_right i j).trans hm)
  rw [Real.dist_eq, abs_lt] at gap
  have next := (div_lt_iff₀ pos).mp (show (u (m+1) : ℝ) / (u m : ℝ) < 1 + ε/2 by
    linarith [gap.2])
  have tail : |∑ k ∈ Ioc (u m) N, a k| ≤ (N : ℝ) - u m := calc
    _ ≤ ∑ k ∈ Ioc (u m) N, |a k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Ioc (u m) N, (1 : ℝ) := sum_le_sum fun k _ => bounded k
    _ = _ := by simp [Nat.card_Ioc, Nat.cast_sub left]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pos.trans_le leN),
    div_lt_iff₀ (pos.trans_le leN), ← sum_Ioc_consecutive a (Nat.zero_le _) left]
  apply lt_of_le_of_lt (abs_add_le ..)
  nlinarith [mul_le_mul_of_nonneg_left leN hε.le]

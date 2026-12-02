import OMAReductions.R_Erdos462_erdos_462_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos462_erdos_462_R2.H1 := by
  rintro ⟨C, c, hC, hc, hev⟩
  refine ⟨4 * (C : ℝ), c, by positivity, hc, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with x hx hx1
  refine le_trans hx (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · apply Finset.Icc_subset_Icc le_rfl
    apply Nat.le_floor
    have hx0 : x ≠ 0 := by omega
    have hpowL : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx0
    have hLlog : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log x := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hpowL)
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hL0 : (0 : ℝ) ≤ Nat.log 2 x := Nat.cast_nonneg _
    have hL2 : (Nat.log 2 x : ℝ) ≤ 2 * Real.log x := by nlinarith
    have hLsq : (Nat.log 2 x : ℝ) ^ 2 ≤ 4 * Real.log x ^ 2 := by nlinarith
    have hs : (Nat.sqrt x : ℝ) ≤ Real.sqrt x := Real.nat_sqrt_le_real_sqrt
    have hs0 : (0 : ℝ) ≤ Nat.sqrt x := Nat.cast_nonneg _
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    have hprod : (Nat.sqrt x : ℝ) * (Nat.log 2 x : ℝ) ^ 2 ≤
        Real.sqrt x * (4 * Real.log x ^ 2) :=
      mul_le_mul hs hLsq (sq_nonneg _) (Real.sqrt_nonneg _)
    push_cast
    have : (C : ℝ) * (Nat.sqrt x : ℝ) * (Nat.log 2 x : ℝ) ^ 2 ≤
        4 * (C : ℝ) * Real.sqrt x * Real.log x ^ 2 := by
      calc (C : ℝ) * (Nat.sqrt x : ℝ) * (Nat.log 2 x : ℝ) ^ 2
          = (C : ℝ) * ((Nat.sqrt x : ℝ) * (Nat.log 2 x : ℝ) ^ 2) := by ring
        _ ≤ (C : ℝ) * (Real.sqrt x * (4 * Real.log x ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod hC0
        _ = 4 * (C : ℝ) * Real.sqrt x * Real.log x ^ 2 := by ring
    linarith
  · intro i _ _
    positivity

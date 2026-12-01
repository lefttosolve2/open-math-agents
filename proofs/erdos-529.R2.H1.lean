import OMAReductions.R_erdos_529_R2
import Mathlib

open Filter OMA.S_erdos_529

theorem d_nonneg (k n : ℕ) : 0 ≤ d k n := by
  unfold d
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro w _
  unfold dist0
  exact Real.sqrt_nonneg _

theorem OMA.solution : OMA.R_erdos_529_R2.H1 := by
  rintro ⟨hA, hB⟩
  refine ⟨?_, ?_⟩
  · rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [hA (b ^ 2), eventually_ge_atTop 1] with n hn hn1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
    rw [le_div_iff₀ hs]
    have h1 : Real.sqrt (b ^ 2 * n) ≤ Real.sqrt (d 2 n ^ 2) := Real.sqrt_le_sqrt hn
    rw [Real.sqrt_sq (d_nonneg 2 n), Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs] at h1
    have hb : b ≤ |b| := le_abs_self b
    have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    nlinarith
  · intro k hk
    obtain ⟨C, hC⟩ := hB k hk
    refine Asymptotics.IsBigO.of_bound (Real.sqrt |C|) ?_
    filter_upwards [hC] with n hn
    rw [Real.norm_of_nonneg (d_nonneg k n), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : d k n ^ 2 ≤ |C| * n :=
      le_trans hn (mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg n))
    calc d k n = Real.sqrt (d k n ^ 2) := (Real.sqrt_sq (d_nonneg k n)).symm
      _ ≤ Real.sqrt (|C| * n) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt |C| * Real.sqrt n := Real.sqrt_mul (abs_nonneg C) _

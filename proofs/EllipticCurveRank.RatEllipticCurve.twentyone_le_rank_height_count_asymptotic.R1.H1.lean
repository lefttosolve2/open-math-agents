import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1
import Mathlib

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open scoped Topology
open Filter (atTop)

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1.H1 := by
  intro hcore
  set c : ℕ → ℕ := fun H => {E ∈ heightLE H | 21 ≤ E.rank}.ncard with hc
  refine ⟨fun H => Real.log (c H) / Real.log H, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨H₀, hH⟩ := hcore j
    refine ⟨max H₀ 2, fun H hH2 => ?_⟩
    have h := hH H (le_of_max_le_left hH2)
    have hn2 : 2 ≤ H := le_of_max_le_right hH2
    have hnR : (2 : ℝ) ≤ H := by exact_mod_cast hn2
    have hln : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hlc0 : 0 ≤ Real.log (c H : ℝ) := Real.log_natCast_nonneg _
    have l : ((j : ℝ) + 1) * Real.log (c H) ≤ Real.log H := by
      rcases Nat.eq_zero_or_pos (c H) with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero, mul_zero]
        exact hln.le
      · have a : ((c H : ℝ)) ^ (j + 1) ≤ (H : ℝ) := by exact_mod_cast h
        have b := Real.log_le_log (by positivity) a
        rw [Real.log_pow] at b
        push_cast at b
        linarith
    have hf0 : 0 ≤ Real.log (c H) / Real.log H := div_nonneg hlc0 hln.le
    have hf1 : Real.log (c H) / Real.log H ≤ 1 / ((j : ℝ) + 1) := by
      rw [div_le_div_iff₀ hln hj1]
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hf0]
    linarith
  · intro H hH
    have hnR : (1 : ℝ) < H := by exact_mod_cast hH
    have hln : 0 < Real.log (H : ℝ) := Real.log_pos hnR
    show ((c H : ℕ) : ℝ) ≤ (H : ℝ) ^ (Real.log (c H) / Real.log H)
    rcases Nat.eq_zero_or_pos (c H) with h0 | hpos
    · rw [h0, Nat.cast_zero]
      exact Real.rpow_nonneg (by linarith) _
    · have hcR : (0 : ℝ) < c H := by exact_mod_cast hpos
      rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hln.ne', Real.exp_log hcR]

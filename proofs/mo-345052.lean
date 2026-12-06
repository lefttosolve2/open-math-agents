import OMAStatements.S_mo_345052
import Mathlib

/-!
# Proof of mo-345052: Prime Euler weight length characterization and decimal bounds

We establish the characterization `L = log p` by testing `s = -1` and applying `Real.rpow_def_of_pos`,
derive the decimal length bounds by monotonicity of `Real.log`, and bound `log 10` in `(2.30, 2.35)`
using Taylor polynomial bounds for `Real.exp 0.46` and `Real.exp 2.35`.
-/

namespace OMA.P_mo_345052

theorem main_proof : type_of% @OMA.S_mo_345052.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp L
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    constructor
    · intro h
      have hs := h (-1)
      simp only [neg_neg, Real.rpow_one, one_mul] at hs
      have hlog := congrArg Real.log hs
      rw [Real.log_exp] at hlog
      exact hlog.symm
    · rintro rfl s
      rw [Real.rpow_def_of_pos hp0]
      congr 1
      ring
  · intro n p hp hn hlo hhi
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have h10 : (0 : ℝ) < 10 ^ (n - 1) := by positivity
    have hlo' : (10 : ℝ) ^ (n - 1) ≤ (p : ℝ) := by exact_mod_cast hlo
    have hhi' : (p : ℝ) < (10 : ℝ) ^ n := by exact_mod_cast hhi
    have hlog_lo := Real.log_le_log h10 hlo'
    have hlog_hi := Real.log_lt_log hp0 hhi'
    rw [Real.log_pow, Nat.cast_sub hn, Nat.cast_one] at hlog_lo
    rw [Real.log_pow] at hlog_hi
    exact ⟨hlog_lo, hlog_hi⟩
  · constructor
    · rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hx : |(0.46 : ℝ)| ≤ 1 := by norm_num
      have hbd := Real.exp_bound hx (n := 5) (by norm_num)
      have hsub := (abs_sub_le_iff.mp hbd).1
      have hexp46 : Real.exp 0.46 < (1.5845 : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsub
        norm_num [Nat.factorial] at hsub
        linarith
      have hpow5 : Real.exp 2.30 = (Real.exp 0.46) ^ 5 := by
        rw [show (2.30 : ℝ) = ((5 : ℕ) : ℝ) * (0.46 : ℝ) by norm_num, Real.exp_nat_mul]
      rw [hpow5]
      calc (Real.exp 0.46) ^ 5
          < (1.5845 : ℝ) ^ 5 := pow_lt_pow_left₀ hexp46 (Real.exp_pos _).le (by norm_num)
        _ < 10 := by norm_num
    · rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2.35) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
      norm_num [Nat.factorial] at hsum
      linarith

end OMA.P_mo_345052

theorem OMA.solution : type_of% @OMA.S_mo_345052.main := OMA.P_mo_345052.main_proof

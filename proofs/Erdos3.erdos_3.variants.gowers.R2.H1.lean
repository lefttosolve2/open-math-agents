import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2
import Mathlib

open Filter Asymptotics

theorem loglog_le_two_M (N : ℕ) (hN : 16 ≤ N) :
    0 < Real.log (Real.log (N : ℝ)) ∧
      Real.log (Real.log (N : ℝ)) ≤ 2 * (Nat.log 2 (Nat.log 2 N) : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hNp]
    have := Real.exp_one_lt_d9; linarith
  have hll : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlog1
  refine ⟨hll, ?_⟩
  set L : ℕ := Nat.log 2 N with hL
  set M : ℕ := Nat.log 2 L with hM
  have hltN : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hL4 : 4 ≤ L := by
    by_contra h
    have : 2 ^ (L + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hltL : L < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  have hM2 : 2 ≤ M := by
    by_contra h
    have : 2 ^ (M + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log N < (L : ℝ) + 1 := by
    have h1 : Real.log N < Real.log ((2 : ℝ) ^ (L + 1)) :=
      Real.log_lt_log hNp (by exact_mod_cast hltN)
    rw [Real.log_pow] at h1
    push_cast at h1
    have hL0 : (0 : ℝ) ≤ (L : ℝ) + 1 := by positivity
    nlinarith
  have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hLle : (L : ℝ) + 1 ≤ (2 : ℝ) ^ (M + 1) := by exact_mod_cast hltL
  have hllM : Real.log (Real.log N) < (M : ℝ) + 1 := by
    have h1 : Real.log (Real.log N) < Real.log ((L : ℝ) + 1) :=
      Real.log_lt_log (by linarith) hlogN
    have h2 : Real.log ((L : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (M + 1)) :=
      Real.log_le_log hLp hLle
    rw [Real.log_pow] at h2
    push_cast at h2
    have hM0 : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
    nlinarith
  have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  linarith

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R2.H1 := by
  intro hcore k hk3
  obtain ⟨j, C, N₀, hj, hb⟩ := hcore k hk3
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  refine ⟨1 / (j : ℝ), by positivity, ?_⟩
  refine Asymptotics.IsBigO.of_bound (2 * (C : ℝ)) ?_
  rw [eventually_atTop]
  refine ⟨max N₀ 16, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hll, hle⟩ := loglog_le_two_M N hN16
  set M : ℕ := Nat.log 2 (Nat.log 2 N) with hM
  set ll : ℝ := Real.log (Real.log (N : ℝ)) with hlld
  have hb' : (Erdos3.r k N : ℝ) ^ j * (M : ℝ) ≤ (C : ℝ) ^ j * (N : ℝ) ^ j := by
    exact_mod_cast hb N hN0
  have hR0 : (0 : ℝ) ≤ (Erdos3.r k N : ℝ) := Nat.cast_nonneg _
  set s : ℝ := ll ^ (1 / (j : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hll _
  have hsk : s ^ j = ll := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hll.le]
    rw [show 1 / (j : ℝ) * (j : ℝ) = 1 by field_simp, Real.rpow_one]
  have hkey : ((Erdos3.r k N : ℝ) * s) ^ j ≤ (2 * (C : ℝ) * N) ^ j := by
    rw [mul_pow, hsk]
    have h2k : (2 : ℝ) ≤ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
    have hRk : (0 : ℝ) ≤ (Erdos3.r k N : ℝ) ^ j := by positivity
    have hCN : (0 : ℝ) ≤ (C : ℝ) ^ j * (N : ℝ) ^ j := by positivity
    calc (Erdos3.r k N : ℝ) ^ j * ll ≤ (Erdos3.r k N : ℝ) ^ j * (2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hle hRk
      _ = 2 * ((Erdos3.r k N : ℝ) ^ j * (M : ℝ)) := by ring
      _ ≤ 2 * ((C : ℝ) ^ j * (N : ℝ) ^ j) := by linarith
      _ ≤ 2 ^ j * ((C : ℝ) ^ j * (N : ℝ) ^ j) := mul_le_mul_of_nonneg_right h2k hCN
      _ = (2 * (C : ℝ) * N) ^ j := by ring
  have hroot : (Erdos3.r k N : ℝ) * s ≤ 2 * (C : ℝ) * N := by
    by_contra h
    push_neg at h
    have := pow_lt_pow_left₀ h (by positivity) (by omega : j ≠ 0)
    linarith
  have hneg : ll ^ (-(1 / (j : ℝ))) = s⁻¹ := by
    rw [Real.rpow_neg hll.le]
  rw [Real.norm_of_nonneg hR0]
  have hT0 : (0 : ℝ) ≤ (N : ℝ) * ll ^ (-(1 / (j : ℝ))) := by
    rw [hneg]; positivity
  rw [Real.norm_of_nonneg hT0, hneg]
  rw [show 2 * (C : ℝ) * ((N : ℝ) * s⁻¹) = (2 * (C : ℝ) * N) / s by ring, le_div_iff₀ hs0]
  exact hroot

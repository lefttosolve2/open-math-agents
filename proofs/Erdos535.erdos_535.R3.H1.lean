import OMAReductions.R_Erdos535_erdos_535_R3
import Mathlib

open Filter

theorem loglog_bridge (f N C : ℕ) (hN : 16 ≤ N)
    (hb : f ^ Nat.log 2 (Nat.log 2 N) ≤ N ^ C) :
    (f : ℝ) ≤ (N : ℝ) ^ ((2 * (C : ℝ) + 1) / Real.log (Real.log (N : ℝ))) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog1 : 1 < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hNp]
    have := Real.exp_one_lt_d9; linarith
  have hll : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlog1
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
  have hll2M : Real.log (Real.log N) ≤ 2 * (M : ℝ) := by linarith
  rcases Nat.eq_zero_or_pos f with hf0 | hfp
  · rw [hf0, Nat.cast_zero]; exact Real.rpow_nonneg hNp.le _
  have hfR : (0 : ℝ) < f := by exact_mod_cast hfp
  have hlogf0 : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast hfp)
  have hb' : (f : ℝ) ^ M ≤ (N : ℝ) ^ C := by exact_mod_cast hb
  have hMlog : (M : ℝ) * Real.log f ≤ (C : ℝ) * Real.log N := by
    have := Real.log_le_log (by positivity) hb'
    rwa [Real.log_pow, Real.log_pow] at this
  have hkey : Real.log f * Real.log (Real.log N) ≤ (2 * (C : ℝ) + 1) * Real.log N := by
    have h1 : Real.log f * Real.log (Real.log N) ≤ Real.log f * (2 * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hll2M hlogf0
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    nlinarith
  rw [Real.rpow_def_of_pos hNp]
  calc (f : ℝ) = Real.exp (Real.log f) := (Real.exp_log hfR).symm
    _ ≤ Real.exp (Real.log N * ((2 * (C : ℝ) + 1) / Real.log (Real.log N))) := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc', le_div_iff₀ hll]
        linarith

theorem OMA.solution : OMA.R_Erdos535_erdos_535_R3.H1 := by
  intro hcore r hr
  obtain ⟨C, hC⟩ := hcore r hr
  refine ⟨2 * (C : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 16] with N hb hN
  exact loglog_bridge _ N C hN hb

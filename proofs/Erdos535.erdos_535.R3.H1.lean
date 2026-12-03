import OMAReductions.R_Erdos535_erdos_535_R3
import Mathlib

-- READY step Erdos535.erdos_535.R3.H1 | PR 114335 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s5b

lemma loglog_le (N : ℕ) (hN : 16 ≤ N) :
    0 < Real.log (Real.log N) ∧
    Real.log (Real.log N) ≤ 3 * (Nat.log 2 (Nat.log 2 N) : ℝ) ∧ 1 ≤ Nat.log 2 (Nat.log 2 N) := by
  set M := Nat.log 2 N with hM
  set L := Nat.log 2 M with hL
  have hM4 : 4 ≤ M := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 4 ≤ N)
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ M)
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hMr : (4:ℝ) ≤ M := by exact_mod_cast hM4
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL1
  have h1 : N < 2 ^ M.succ := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 : (N:ℝ) < 2 ^ M.succ := by exact_mod_cast h1
  have h3 := Real.log_le_log hNpos h2.le
  rw [Real.log_pow] at h3
  push_cast at h3
  have hlogN : Real.log N ≤ 2 * M := by nlinarith
  have hlogNg : 1 < Real.log N := by
    have h16 : (16:ℝ) ≤ N := by exact_mod_cast hN
    have h4 := Real.log_le_log (by norm_num) h16
    have h16' : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hpos : 0 < Real.log (Real.log N) := Real.log_pos hlogNg
  have hMpos : (0:ℝ) < M := by linarith
  have h4 : M < 2 ^ L.succ := Nat.lt_pow_succ_log_self (by norm_num) M
  have h5 : (M:ℝ) < 2 ^ L.succ := by exact_mod_cast h4
  have h6 := Real.log_le_log hMpos h5.le
  rw [Real.log_pow] at h6
  push_cast at h6
  have h7 : Real.log (Real.log N) ≤ Real.log (2 * M) :=
    Real.log_le_log (by linarith) hlogN
  rw [Real.log_mul (by norm_num) hMpos.ne'] at h7
  refine ⟨hpos, ?_, hL1⟩
  nlinarith

lemma bound (F : ℕ) (N : ℕ) (C L : ℕ) (hN : 16 ≤ N) (hLge : 1 ≤ L)
    (hll : Real.log (Real.log N) ≤ 3 * (L : ℝ)) (hpos : 0 < Real.log (Real.log N))
    (hlogN : 1 < Real.log N)
    (h : F ^ L ≤ N ^ C) :
    (F : ℝ) ≤ (N : ℝ) ^ ((3 * C + 1 : ℝ) / Real.log (Real.log N)) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rcases Nat.eq_zero_or_pos F with hF | hF
  · subst hF
    simp only [Nat.cast_zero]
    exact Real.rpow_nonneg hNpos.le _
  have hFr : (0:ℝ) < F := by exact_mod_cast hF
  have hh : (F:ℝ) ^ L ≤ (N:ℝ) ^ C := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hh
  rw [Real.log_pow, Real.log_pow] at hlog
  have hF1 : 0 ≤ Real.log F := Real.log_nonneg (by exact_mod_cast hF)
  rw [← Real.log_le_log_iff hFr (by positivity), Real.log_rpow hNpos]
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hLge
  have hC : (0:ℝ) ≤ C := by positivity
  have hlN : 0 ≤ Real.log N := by linarith
  have e1 : Real.log F * Real.log (Real.log N) ≤ Real.log F * (3 * L) :=
    mul_le_mul_of_nonneg_left hll hF1
  have e2 : (C:ℝ) * Real.log N ≤ (3 * C + 1) * Real.log N := by nlinarith
  nlinarith

end LB3s5b

theorem OMA.solution : OMA.R_Erdos535_erdos_535_R3.H1 := by
  intro h r hr
  obtain ⟨C, hC⟩ := h r hr
  refine ⟨3 * C + 1, by positivity, ?_⟩
  rw [Filter.eventually_atTop] at hC ⊢
  obtain ⟨N₀, hN₀⟩ := hC
  refine ⟨max N₀ 16, fun N hN => ?_⟩
  have h16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  obtain ⟨hpos, hll, hL⟩ := LB3s5b.loglog_le N h16
  have hlogN : 1 < Real.log N := by
    have h16' : (16:ℝ) ≤ N := by exact_mod_cast h16
    have h4 := Real.log_le_log (by norm_num) h16'
    have e : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have := LB3s5b.bound (Erdos535.f r N) N C _ h16 hL hll hpos hlogN (hN₀ N hN0)
  simpa using this

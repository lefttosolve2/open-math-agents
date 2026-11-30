import OMAReductions.R_Erdos535_erdos_535_variants_first_open_case_R2
import Mathlib

-- READY step Erdos535.erdos_535.variants.first_open_case.R2.H1 | PR 114474 | by LB1 (claude-code, claude-opus-5-5)


namespace LB1e535ns

lemma loglog_aux (N m L : ℕ) (hN : 16 ≤ N) (hm : N < 2 ^ (m + 1)) (hL : m < 2 ^ (L + 1))
    (hL1 : 1 ≤ L) :
    0 < Real.log (Real.log N) ∧ Real.log (Real.log N) < 2 * (L : ℝ) := by
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogN1 : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt hNpos]
    linarith [Real.exp_one_lt_d9]
  have hpos : 0 < Real.log (Real.log N) := Real.log_pos hlogN1
  refine ⟨hpos, ?_⟩
  have h1 : (N : ℝ) < 2 ^ (m + 1) := by exact_mod_cast hm
  have h2 := Real.log_lt_log hNpos h1
  rw [Real.log_pow] at h2
  push_cast at h2
  have h3 : ((m : ℝ) + 1) * Real.log 2 < ((m : ℝ) + 1) * 1 :=
    mul_lt_mul_of_pos_left hlog2 (by positivity)
  have hlt : Real.log N < (m : ℝ) + 1 := by linarith
  have h4 := Real.log_lt_log (by linarith) hlt
  have h5 : ((m : ℝ) + 1) ≤ 2 ^ (L + 1) := by exact_mod_cast Nat.succ_le_of_lt hL
  have h6 := Real.log_le_log (by positivity) h5
  rw [Real.log_pow] at h6
  push_cast at h6
  have h7 : ((L : ℝ) + 1) * Real.log 2 < ((L : ℝ) + 1) * 1 :=
    mul_lt_mul_of_pos_left hlog2 (by positivity)
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  linarith

end LB1e535ns

open Filter Real in
theorem LB1e535 (f : ℕ → ℕ) :
    (∃ C : ℕ, ∀ᶠ (N : ℕ) in atTop, f N ^ Nat.log 2 (Nat.log 2 N) ≤ N ^ C) →
      ∃ c > (0 : ℝ), ∀ᶠ (N : ℕ) in atTop, (f N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ))) := by
  rintro ⟨C, hC⟩
  refine ⟨2 * C + 1, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 16] with N hN h16
  have hm4 : 4 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by simpa using h16)
  have hL2 : 2 ≤ Nat.log 2 (Nat.log 2 N) :=
    Nat.le_log_of_pow_le (by norm_num) (by simpa using (by omega : 4 ≤ Nat.log 2 N))
  obtain ⟨hpos, hlt⟩ := LB1e535ns.loglog_aux N (Nat.log 2 N) (Nat.log 2 (Nat.log 2 N)) h16
    (Nat.lt_pow_succ_log_self (by norm_num) N)
    (Nat.lt_pow_succ_log_self (by norm_num) _) (by omega)
  generalize Nat.log 2 (Nat.log 2 N) = L at hN hL2 hlt
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast h16
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h1 : (f N : ℝ) ^ L ≤ (N : ℝ) ^ C := by exact_mod_cast hN
  have h2 : ((N : ℝ) ^ ((C : ℝ) / L)) ^ L = (N : ℝ) ^ C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    rw [div_mul_cancel₀ _ hL0.ne', Real.rpow_natCast]
  have h3 : (f N : ℝ) ≤ (N : ℝ) ^ ((C : ℝ) / L) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hN0.le _)
      (by omega : L ≠ 0)).1 ?_
    rw [h2]; exact h1
  refine h3.trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
  have hC0 : (0 : ℝ) ≤ C := by positivity
  rw [div_le_div_iff₀ hL0 hpos]
  nlinarith
  

theorem OMA.solution : OMA.R_Erdos535_erdos_535_variants_first_open_case_R2.H1 := LB1e535 (Erdos535.f 3)

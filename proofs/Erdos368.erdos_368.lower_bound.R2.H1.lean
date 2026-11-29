import OMAReductions.R_Erdos368_erdos_368_lower_bound_R2
import Mathlib

namespace E368Bridge

theorem bridge (F : ℕ → ℕ)
    (h : ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ^ 2 ≤ C * F n) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * Real.log n ^ 2 ≤ (F n : ℝ) := by
  obtain ⟨C, hC, hF⟩ := h
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  refine ⟨1 / (4 * C), by positivity, ?_⟩
  intro n hn
  have hFn : ((Nat.log 2 n : ℝ)) ^ 2 ≤ (C : ℝ) * (F n : ℝ) := by
    exact_mod_cast hF n hn
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    have := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
    exact_mod_cast this
  have h1 : Real.log n ≤ ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
    have := Real.log_le_log hnpos hlt
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hL : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := by positivity
  have h2 : Real.log n ≤ 2 * (Nat.log 2 n : ℝ) := by
    rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h0 | hpos
    · have hn1 : n < 2 := by
        rcases Nat.log_eq_zero_iff.mp h0 with h | h
        · exact h
        · omega
      have : n = 1 := by omega
      subst this
      simp
    · have hp : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hpos
      nlinarith
  have h3 : Real.log n ^ 2 ≤ 4 * (Nat.log 2 n : ℝ) ^ 2 := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

end E368Bridge

theorem OMA.solution : OMA.R_Erdos368_erdos_368_lower_bound_R2.H1 :=
  E368Bridge.bridge Erdos368.F

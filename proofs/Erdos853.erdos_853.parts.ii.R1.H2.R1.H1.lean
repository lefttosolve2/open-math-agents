import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1_H2_R1
import Mathlib

/-- The natural logarithm is at most the floor of the binary logarithm plus one. -/
theorem OMA.log_le (n : ℕ) (hn : 1 ≤ n) : Real.log n ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt.le
  have h2 : Real.log n ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) := Real.log_le_log hn0 h1
  rw [Real.log_pow] at h2
  have h3 : Real.log 2 ≤ 1 := by
    have h5 := Real.log_two_lt_d9
    linarith
  have h4 : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at h2 h4
  nlinarith

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1.H1 := by
  intro h C
  obtain ⟨N, hN⟩ := h ⌈C⌉₊
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  intro g hg0 hg2 hne hall
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have key := hN n (le_trans (le_max_left _ _) hn) hg0 hg2 hne hall
  have key' : ((⌈C⌉₊ : ℕ) : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤ (g : ℝ) := by exact_mod_cast key
  have hlog := OMA.log_le n hn1
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  rcases le_or_gt C 0 with hC | hC
  · have h1 : C * Real.log (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hlog0
    have h2 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
    linarith
  · have hceil : C ≤ ((⌈C⌉₊ : ℕ) : ℝ) := Nat.le_ceil C
    calc C * Real.log (n : ℝ) ≤ C * ((Nat.log 2 n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hlog hC.le
      _ ≤ ((⌈C⌉₊ : ℕ) : ℝ) * ((Nat.log 2 n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
      _ ≤ (g : ℝ) := key'

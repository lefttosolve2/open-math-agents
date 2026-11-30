import OMAReductions.R_OeisA34693_a_unbounded_R1
import Mathlib

open Filter

namespace A7BROeisA34693_a_unbounded_R1_H1

theorem log_lt_succ_log2 (n : ℕ) (hn : 1 ≤ n) : Real.log n < ((Nat.log 2 n : ℕ) : ℝ) + 1 := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : Real.log n < Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) := Real.log_lt_log hn' h2
  rw [Real.log_pow] at h3
  have h4 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  have h5 : (0 : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
  push_cast at h3 h5
  nlinarith

end A7BROeisA34693_a_unbounded_R1_H1

open A7BROeisA34693_a_unbounded_R1_H1 in
theorem OMA.solution : OMA.R_OeisA34693_a_unbounded_R1.H1 := by
  intro h hbdd
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨C, hC⟩ := exists_nat_gt M
  obtain ⟨n, hn16, hlt⟩ := h C
  have hmem : (OeisA34693.a n : ℝ) / (Real.log n * Real.log (Real.log n)) ≤ M :=
    hM (Set.mem_range_self n)
  have hx := log_lt_succ_log2 n (by omega)
  have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hlogn : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hy1 : Real.log (Real.log n) < Real.log (((Nat.log 2 n : ℕ) : ℝ) + 1) :=
    Real.log_lt_log (by linarith) hx
  have hy2 := log_lt_succ_log2 (Nat.log 2 n + 1) (by omega)
  push_cast at hy2
  have hy0 : 0 < Real.log (Real.log n) := Real.log_pos hlogn
  have hy3 : Real.log (Real.log n) < ((Nat.log 2 (Nat.log 2 n + 1) : ℕ) : ℝ) + 1 := by
    linarith
  have hP : Real.log n * Real.log (Real.log n) <
      (((Nat.log 2 n : ℕ) : ℝ) + 1) * (((Nat.log 2 (Nat.log 2 n + 1) : ℕ) : ℝ) + 1) :=
    mul_lt_mul'' hx hy3 (by linarith) hy0.le
  have hpos : 0 < Real.log n * Real.log (Real.log n) := mul_pos (by linarith) hy0
  have hCr : (C : ℝ) * ((((Nat.log 2 n : ℕ) : ℝ) + 1) *
      (((Nat.log 2 (Nat.log 2 n + 1) : ℕ) : ℝ) + 1)) < (OeisA34693.a n : ℝ) := by
    exact_mod_cast hlt
  have key : (C : ℝ) < (OeisA34693.a n : ℝ) / (Real.log n * Real.log (Real.log n)) := by
    rw [lt_div_iff₀ hpos]
    have hC0 : (0 : ℝ) ≤ C := by positivity
    calc (C : ℝ) * (Real.log n * Real.log (Real.log n))
        ≤ (C : ℝ) * ((((Nat.log 2 n : ℕ) : ℝ) + 1) *
          (((Nat.log 2 (Nat.log 2 n + 1) : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hP.le hC0
      _ < _ := hCr
  linarith

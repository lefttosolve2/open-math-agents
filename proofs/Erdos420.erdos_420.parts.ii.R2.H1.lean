import OMAReductions.R_Erdos420_erdos_420_parts_ii_R2
import Mathlib

open Filter
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_ii_R2.H1 := by
  intro h2 x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 1 (x - ε / 2) < x from max_lt hx (by linarith))
  have hq1' : (1 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
  have hq3 : x - ε / 2 < q := lt_of_le_of_lt (le_max_right _ _) hq1
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hqd : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hnum : (q.den : ℝ) < (q.num : ℝ) := by
    have h := hq1'
    rw [hqd, one_lt_div hden] at h
    exact h
  have hnum0 : 0 ≤ q.num := by
    have : (0 : ℝ) ≤ (q.num : ℝ) := by linarith
    exact_mod_cast this
  have hcast : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    have h := Int.toNat_of_nonneg hnum0
    rw [← h]
    push_cast
    rw [h]
  have hab : q.den < q.num.toNat := by
    have : (q.den : ℝ) < ((q.num.toNat : ℕ) : ℝ) := by rw [hcast]; exact hnum
    exact_mod_cast this
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨n, hn⟩ := h2 q.num.toNat q.den k q.den_pos hab
  refine ⟨Erdos420.F (fun m : ℕ ↦ Real.log m) n, ⟨n, rfl⟩, ?_⟩
  unfold Erdos420.F
  generalize (ArithmeticFunction.sigma 0 (n + ⌊((fun m : ℕ ↦ Real.log m)) n⌋₊).factorial) = A at hn ⊢
  generalize (ArithmeticFunction.sigma 0 n.factorial) = B at hn ⊢
  have hnR : ((k : ℝ) + 1) * |(A : ℝ) * (q.den : ℝ) - ((q.num.toNat : ℕ) : ℝ) * (B : ℝ)| <
      (q.den : ℝ) * (B : ℝ) := by exact_mod_cast hn
  rw [hcast] at hnR
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hB : (0 : ℝ) < (B : ℝ) := by
    rcases (Nat.cast_nonneg B : (0 : ℝ) ≤ B).lt_or_eq with h | h
    · exact h
    · rw [← h] at hnR
      simp only [mul_zero, sub_zero] at hnR
      have := mul_nonneg hk1.le (abs_nonneg ((A : ℝ) * (q.den : ℝ)))
      linarith
  have key : |(A : ℝ) / (B : ℝ) - (q : ℝ)| < 1 / ((k : ℝ) + 1) := by
    rw [hqd, div_sub_div _ _ hB.ne' hden.ne', abs_div, abs_of_pos (mul_pos hB hden),
      div_lt_div_iff₀ (mul_pos hB hden) hk1, mul_comm (B : ℝ) (q.num : ℝ)]
    nlinarith [hnR]
  rw [Real.dist_eq]
  rw [abs_lt] at key ⊢
  constructor <;> linarith [key.1, key.2]

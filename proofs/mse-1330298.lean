import OMAStatements.S_mse_1330298
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1330298.main := by
  intro n hn h
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have key : ∑ d ∈ n.divisors, (1 : ℚ) / d = (∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ)) / n := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℚ) ≠ 0 := by
      have := Nat.pos_of_mem_divisors hd
      positivity
    rw [Nat.cast_div hdn hd0, eq_div_iff hn', div_mul_eq_mul_div, one_mul]
  have hsw := Nat.sum_div_divisors n (fun k => (k : ℚ))
  try simp only at hsw
  rw [key, hsw, ← Nat.cast_sum, h] <;> norm_num

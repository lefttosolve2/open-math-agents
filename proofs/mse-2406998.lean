import OMAStatements.S_mse_2406998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2406998.main := by
  intro r hr
  have key : ∀ i ∈ Finset.range (r + 1), ((-1 : ℚ) ^ i / ((i.factorial : ℚ) * ((r - i).factorial : ℚ)))
      = (((-1 : ℤ) ^ i * (r.choose i : ℤ) : ℤ) : ℚ) / (r.factorial : ℚ) := by
    intro i hi
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc : (r.choose i : ℚ) = (r.factorial : ℚ) / ((i.factorial : ℚ) * ((r - i).factorial : ℚ)) :=
      Nat.cast_choose ℚ hi'
    push_cast
    rw [hc]
    have : (r.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl key, ← Finset.sum_div]
  have h := @Int.alternating_sum_range_choose r
  have hr0 : r ≠ 0 := by omega
  rw [if_neg hr0] at h
  have : (∑ i ∈ Finset.range (r + 1), (((-1 : ℤ) ^ i * (r.choose i : ℤ) : ℤ) : ℚ)) = 0 := by
    rw [← Int.cast_sum, h]; simp
  rw [this, zero_div]

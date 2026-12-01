import OMAStatements.S_mo_96544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_96544.main := by
  intro x y e he hb
  apply squeeze_zero_norm _ he
  intro n
  have hn : 0 < (n : ℝ) + 1 := by positivity
  simp only [Real.norm_eq_abs, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn]
  apply (div_le_iff₀ hn).2
  calc
    _ ≤ ∑ t ∈ Finset.range (n+1), |x t n - y t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.range (n+1), e n := Finset.sum_le_sum fun t ht => hb n t (Finset.mem_range.mp ht)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

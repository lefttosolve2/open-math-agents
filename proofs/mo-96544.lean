import OMAStatements.S_mo_96544
import Mathlib

/-!
The difference of the means is the mean of the differences, whose absolute value is at most
the mean of the bounds, i.e. e n. Conclude by squeezing.
-/

theorem OMA.solution : type_of% @OMA.S_mo_96544.main := by
  intro x y e he hb
  refine squeeze_zero_norm (fun n => ?_) he
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div, abs_of_pos hn,
    div_le_iff₀ hn]
  calc |∑ t ∈ Finset.range (n + 1), (x t n - y t)|
      ≤ ∑ t ∈ Finset.range (n + 1), |x t n - y t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.range (n + 1), e n :=
        Finset.sum_le_sum (fun t ht => hb n t (Finset.mem_range.1 ht))
    _ = e n * (n + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          mul_comm]

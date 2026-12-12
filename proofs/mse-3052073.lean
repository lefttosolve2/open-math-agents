import OMAStatements.S_mse_3052073
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3052073.main := by
  intro a h0 hmono hs
  have hid : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * (a k - a (k + 1)) =
      ∑ k ∈ Finset.range n, a k - n * a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      ring
  refine summable_of_sum_range_le (c := ∑' k, a k) (fun n => ?_) (fun n => ?_)
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (hmono (Nat.le_succ n)))
  · rw [hid]
    have h1 : ∑ k ∈ Finset.range n, a k ≤ ∑' k, a k := by
      first
        | exact sum_le_tsum (Finset.range n) (fun i _ => h0 i) hs
        | exact hs.sum_le_tsum (Finset.range n) (fun i _ => h0 i)
    have h2 : 0 ≤ (n : ℝ) * a n := mul_nonneg (Nat.cast_nonneg n) (h0 n)
    linarith

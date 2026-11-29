import OMAStatements.S_oeis_a134449
import Mathlib
open OMA.S_oeis_a134449 Finset
-- Golfed version of the original: closed forms for even and odd rows, then induction on pairs of indices.
theorem OMA.solution : type_of% @OMA.S_oeis_a134449.main := by
  have e (s n : ℕ) : 2 * ∑ i ∈ range n, (-1 : ℤ) ^ (i * (2 * s)) * ((i * (2 * s) : ℕ) : ℤ) = 2 * s * (n * (n - 1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, Even.neg_one_pow (n := n * (2 * s)) ⟨n * s, by ring⟩]
      push_cast; ring
  have o (s t : ℕ) : ∑ i ∈ range (2 * t), (-1 : ℤ) ^ (i * (2 * s + 1)) * ((i * (2 * s + 1) : ℕ) : ℤ) = -(t * (2 * s + 1)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        Even.neg_one_pow (n := 2 * t * (2 * s + 1)) ⟨t * (2 * s + 1), by ring⟩, Odd.neg_one_pow (Odd.mul ⟨t, rfl⟩ ⟨s, rfl⟩)]
      push_cast; ring
  have K (k : ℕ) : 16 * a (2 * k) = (2 * (k : ℤ)) ^ 4 + 4 * (2 * (k : ℤ)) ^ 3 - 2 * (2 * (k : ℤ)) ^ 2 - 4 * (2 * (k : ℤ)) ∧
      16 * a (2 * k + 1) = (2 * (k : ℤ) + 1) ^ 4 - 1 := by
    induction k with
    | zero => simp [a, row, sum_range_succ]
    | succ k ih =>
      have hA : a (2 * (k + 1)) = a (2 * k + 1) + row (2 * (k + 1)) := sum_range_succ _ _
      have hB : a (2 * (k + 1) + 1) = a (2 * (k + 1)) + row (2 * (k + 1) + 1) := sum_range_succ _ _
      have rE := e (k + 1) (2 * (k + 1))
      rw [row] at hA
      rw [row, sum_range_succ, o (k + 1) (k + 1),
        Even.neg_one_pow (n := 2 * (k + 1) * (2 * (k + 1) + 1)) ⟨(k + 1) * (2 * (k + 1) + 1), by ring⟩] at hB
      push_cast at rE hA hB ⊢
      exact ⟨by linear_combination 16 * hA + ih.2 + 8 * rE, by linear_combination 16 * hB + 16 * hA + ih.2 + 8 * rE⟩
  intro n _
  constructor <;> rintro ⟨k, rfl⟩
  · have := (K k).1
    rw [← two_mul]
    push_cast
    linear_combination this
  · have := (K k).2
    push_cast
    linear_combination this

import OMAStatements.S_arxiv_1812_08384
import Mathlib

open OMA.S_arxiv_1812_08384

private theorem closed (n : ℕ) :
    4 * (∑ i ∈ Finset.range (n + 1), (i + 2) / 2) =
      (n + 1) ^ 2 + (if n % 2 = 0 then 3 else 0) + 4 * ((n + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hsq : (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
    rw [hsq]
    split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_08384.main := by
  refine ⟨?_, ?_⟩
  · intro n _
    have h := closed n
    have hle : (n + 1) / 2 ≤ ∑ i ∈ Finset.range (n + 1), (i + 2) / 2 := by
      split_ifs at h <;> nlinarith [Nat.zero_le ((n + 1) ^ 2)]
    rw [Nat.mul_sub, h]
    split_ifs <;> omega
  · intro t r s ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [j]; push_cast; ring
    · simp only [h]; push_cast; field_simp; ring
    · simp only [j]; push_cast; ring
    · simp only [h]; push_cast; ring

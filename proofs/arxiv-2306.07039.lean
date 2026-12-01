import OMAStatements.S_arxiv_2306_07039
import Mathlib

namespace OMA.PExpSum
open Finset

theorem sq_sum (n : ℕ) : 6 * ∑ i ∈ range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih]; ring

theorem id_sum (n : ℕ) : 2 * ∑ i ∈ range n, (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih]; ring

theorem term (n i : ℕ) (h : i < n) :
    (i + 1) * (n - (i + 1)) + (i + 1) ^ 2 = n * (i + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i + 1), by omega⟩
  rw [Nat.add_sub_cancel_left]
  ring

theorem s1_eq (n : ℕ) :
    ∑ i ∈ range n, (i + 1) * (n - (i + 1)) + ∑ i ∈ range n, (i + 1) ^ 2
      = n * ∑ i ∈ range n, (i + 1) := by
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl (fun i hi => term n i (mem_range.mp hi))

theorem key (n : ℕ) :
    6 * (2 * ∑ i ∈ range n, (i + 1) * (n - (i + 1)) + ∑ i ∈ range n, (i + 1))
      = n * (n + 1) * (2 * n + 1) := by
  have h1 := s1_eq n
  have h2 := sq_sum n
  have h3 := id_sum n
  have h4 : n * (2 * ∑ i ∈ range n, (i + 1)) = n * (n * (n + 1)) := by rw [h3]
  nlinarith

end OMA.PExpSum

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07039.main := by
  intro n q
  rw [← pow_add, ← pow_add]
  congr 1
  have h := OMA.PExpSum.key n
  rw [← h]
  omega

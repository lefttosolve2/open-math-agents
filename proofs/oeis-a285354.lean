import OMAStatements.S_oeis_a285354
import Mathlib

/-!
# OEIS A285354: the conjecture fails at n = 2

The fixed point A285345 starts 1, 1, 0, 0, 1, 1, 0, 0, so A285346 starts 3, 4, 7, 8 and
A285351 starts 0, 1, 0, 1. Hence a(2) = 4, and 3 * 2/2 + 1/2 - a(2) = -1/2, which is not in
{0, 1/2, 1}. The letters of A285345 are read off small iterates by `decide`.
-/

namespace OMA.S_oeis_a285354

theorem nth_of_count {p : ℕ → Prop} [DecidablePred p] {j k : ℕ} (hp : p j)
    (hc : Nat.count p j = k) : Nat.nth p k = j := by
  rw [← hc]; exact Nat.nth_count hp

theorem A285346_vals : A285346 1 = 3 ∧ A285346 2 = 4 ∧ A285346 3 = 7 ∧ A285346 4 = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold A285346 <;> apply nth_of_count <;> decide

theorem A285351_vals : A285351 1 = 0 ∧ A285351 2 = 1 ∧ A285351 3 = 0 ∧ A285351 4 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := A285346_vals
  simp only [A285351, h1, h2, h3, h4]
  norm_num

theorem a_two : a 2 = 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := A285351_vals
  unfold a
  apply nth_of_count (p := fun i => 1 ≤ i ∧ A285351 i = 1)
  · exact ⟨by norm_num, h4⟩
  · simp [Nat.count_succ, h1, h2, h3]

end OMA.S_oeis_a285354

open OMA.S_oeis_a285354 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285354.main) := by
  intro h
  have := h 2 (by norm_num)
  rw [a_two] at this
  norm_num at this

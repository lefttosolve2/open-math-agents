import OMAStatements.S_mo_411878
import Mathlib

open OMA.S_mo_411878 in
-- Parity invariant: coordinate sums of A n and B n differ by an odd number for all n.
theorem OMA.solution : type_of% @OMA.S_mo_411878.main := by
  intro a b A B hab hA hB sA sB
  have key : ∀ n, ((A n).1 + (A n).2 + (B n).1 + (B n).2) % 2 = 1 := by
    intro n
    induction n with
    | zero => rw [hA, hB]; simp only []; omega
    | succ n ih =>
      have h1 := sA n
      have h2 := sB n
      unfold step at h1 h2
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
        (rw [h1, h2]; simp only []; omega)
  intro n h
  have := key n
  rw [h] at this
  omega

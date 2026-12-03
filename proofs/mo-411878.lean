import OMAStatements.S_mo_411878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_411878.main := by
  intro a b A B hab hA hB hsA hsB
  have key : ∀ n, ((A n).1 + (A n).2 + (B n).1 + (B n).2) % 2 = 1 := by
    intro n
    induction n with
    | zero => rw [hA, hB]; simpa using hab
    | succ k ih =>
      rcases hsA k with h1 | h1 | h1 | h1 <;> rcases hsB k with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] <;> simp only at * <;> omega
  intro n h
  have := key n
  rw [h] at this
  omega


import OMAStatements.S_oeis_a288930
import Mathlib

/-!
# OEIS A288930: the conjectured bound fails at n = 2

Here a(2) = 3, so a(2)/2 = 3/2, and the printed strict bound 0 < 3 - 3/2 < 3 / 2 is false at n = 2:
the upper bound holds with equality.
The first letters of the word are read off small iterates by `decide`.
-/

open OMA.S_oeis_a288930 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288930.main) := by
  rintro ⟨-, h⟩
  have hp : W 2 = 0 := by decide
  have hc : Nat.count (fun i => W i = 0) 2 = 1 := by decide
  have hn : Nat.nth (fun i => W i = 0) 1 = 2 := by
    have e := Nat.nth_count (p := fun i => W i = 0) hp
    rwa [hc] at e
  have ha : a 2 = 3 := by
    show Nat.nth (fun i => W i = 0) (2 - 1) + 1 = 3
    rw [show (2 : ℕ) - 1 = 1 from rfl, hn]
  obtain ⟨t1, t2⟩ := (h 2 (by norm_num))
  rw [ha] at t1 t2
  push_cast at t1 t2
  linarith

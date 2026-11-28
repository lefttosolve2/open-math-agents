import OMAStatements.S_oeis_a286061
import Mathlib

/-!
# OEIS A286061: the conjectured bound fails at n = 1

Here a(1) = 3, so a(1)/1 = 3. For every m with 1.80 <= m < 1.81 the printed strict bound -2 < 3 - m
< 1 fails at n = 1.
The first letters of the word are read off small iterates by `decide`.
-/

open OMA.S_oeis_a286061 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286061.main) := by
  rintro ⟨m, ⟨hm1, hm2⟩, -, h⟩
  have hp : W 2 = 1 := by decide
  have hc : Nat.count (fun i => W i = 1) 2 = 0 := by decide
  have hn : Nat.nth (fun i => W i = 1) 0 = 2 := by
    have e := Nat.nth_count (p := fun i => W i = 1) hp
    rwa [hc] at e
  have ha : a 1 = 3 := by
    show Nat.nth (fun i => W i = 1) (1 - 1) + 1 = 3
    rw [show (1 : ℕ) - 1 = 0 from rfl, hn]
  obtain ⟨t1, t2⟩ := (h 1 (by norm_num))
  rw [ha] at t1 t2
  push_cast at t1 t2
  linarith

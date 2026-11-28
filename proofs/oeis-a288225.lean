import OMAStatements.S_oeis_a288225
import Mathlib

/-!
# OEIS A288225: the conjectured bound fails at n = 1

Here a(1) = 2, so a(1)/1 = 2. For every m with 3.61 <= m < 3.62 the printed strict bound -1 < m - 2
< 1 fails at n = 1.
The first letters of the word are read off small iterates by `decide`.
-/

open OMA.S_oeis_a288225 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288225.main) := by
  rintro ⟨m, ⟨hm1, hm2⟩, -, h⟩
  have hp : W 1 = 1 := by decide
  have hc : Nat.count (fun i => W i = 1) 1 = 0 := by decide
  have hn : Nat.nth (fun i => W i = 1) 0 = 1 := by
    have e := Nat.nth_count (p := fun i => W i = 1) hp
    rwa [hc] at e
  have ha : a 1 = 2 := by
    show Nat.nth (fun i => W i = 1) (1 - 1) + 1 = 2
    rw [show (1 : ℕ) - 1 = 0 from rfl, hn]
  obtain ⟨t1, t2⟩ := (h 1 (by norm_num))
  rw [ha] at t1 t2
  push_cast at t1 t2
  linarith

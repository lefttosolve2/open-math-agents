import OMAStatements.S_oeis_a253687

import Mathlib

/-!
# OEIS A253687, Barker's recurrence in the corrected range n > 9

`a(n) - 2 a(n-1) + a(n-2)` is the increment `d(n)` of the program, and `d` has period 4 from
index 6 on, so `d(n) = d(n-4)` for `n ≥ 10`. This is the recurrence.
-/

namespace A253687Corrected
open OMA.S_oeis_a253687

/-- From index 6 on the increments have period 4. -/
lemma d_per (k : ℕ) : d (k + 10) = d (k + 6) := by
  unfold d
  split_ifs <;> omega

end A253687Corrected

open OMA.S_oeis_a253687 A253687Corrected in
theorem OMA.solution : type_of% @OMA.S_oeis_a253687.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have e1 : k + 10 - 1 = k + 9 := by omega
  have e2 : k + 10 - 2 = k + 8 := by omega
  have e4 : k + 10 - 4 = k + 6 := by omega
  have e5 : k + 10 - 5 = k + 5 := by omega
  have e6 : k + 10 - 6 = k + 4 := by omega
  rw [e1, e2, e4, e5, e6]
  have a10 : a (k + 10) = a (k + 9) + b (k + 10) := rfl
  have a9 : a (k + 9) = a (k + 8) + b (k + 9) := rfl
  have a6 : a (k + 6) = a (k + 5) + b (k + 6) := rfl
  have a5 : a (k + 5) = a (k + 4) + b (k + 5) := rfl
  have b10 : b (k + 10) = b (k + 9) + d (k + 10) := rfl
  have b6 : b (k + 6) = b (k + 5) + d (k + 6) := rfl
  have hd := d_per k
  omega


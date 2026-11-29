import OMAStatements.S_oeis_a301420
import Mathlib

/-!
Proof for A301420: for `n = k + 1` the stated recurrence is the defining equation of `a (k + 15)`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a301420.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [OMA.S_oeis_a301420.a]

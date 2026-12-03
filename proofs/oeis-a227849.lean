import OMAStatements.S_oeis_a227849
import Mathlib

open OMA.S_oeis_a227849

theorem OMA.solution : type_of% @OMA.S_oeis_a227849.main := by
  intro n
  have hcast : ((n : ℤ) % 2) = (n % 2 : ℕ) := by exact_mod_cast rfl
  unfold a
  split <;> omega

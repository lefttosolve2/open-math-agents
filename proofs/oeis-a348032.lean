import OMAStatements.S_oeis_a348032
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348032.main) := by
  intro h
  have h1 : OMA.S_oeis_a348032.inA323653 1 := by
    simp only [OMA.S_oeis_a348032.inA323653, OMA.S_oeis_a348032.multiperfect]
    decide
  have h2 := (h 1 h1).2
  exact h2 ⟨1, dvd_rfl, by decide⟩

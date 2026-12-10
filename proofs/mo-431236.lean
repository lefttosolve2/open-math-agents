import OMAStatements.S_mo_431236
import Mathlib

namespace MO431236

open OMA.S_mo_431236

theorem disproof : ¬ (type_of% @OMA.S_mo_431236.main) := by
  intro h
  have hmem : (Pi.single 5 1 : Fin 9 → ℤ) ∈ {v | ∃ r ∈ reps, v - r ∈ Λ} :=
    ⟨Pi.single 5 1, by simp [reps], by simp [Λ, AddSubgroup.zero_mem]⟩
  rw [← h] at hmem
  have : Even (∑ i, (Pi.single 5 1 : Fin 9 → ℤ) i) := hmem
  tauto

end MO431236

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431236.main) := MO431236.disproof

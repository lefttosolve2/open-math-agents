import OMAStatements.S_mo_431236
import Mathlib

open OMA.S_mo_431236 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431236.main) := by
  intro h
  have hmem : (Pi.single 5 1 : Fin 9 → ℤ) ∈ {v : Fin 9 → ℤ | ∃ r ∈ reps, v - r ∈ Λ} :=
    ⟨Pi.single 5 1, by simp [reps], by rw [sub_self]; exact zero_mem _⟩
  rw [← h] at hmem
  simp only [D9, Set.mem_setOf_eq] at hmem
  rw [Finset.sum_pi_single'] at hmem
  simp at hmem

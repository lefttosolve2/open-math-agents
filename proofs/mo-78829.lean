import OMAStatements.S_mo_78829
import Mathlib

open OMA.S_mo_78829 in
theorem OMA.solution : type_of% @OMA.S_mo_78829.main := by
  refine ⟨?_, ⟨{(0, 1), (1, 2), (2, 0)}, by unfold admissible; decide, by decide⟩⟩
  show ∀ E : Finset (Fin 3 × Fin 3),
    ((∀ p ∈ E, (p.2, p.1) ∉ E) ∧ (∀ x : Fin 3, ∃ y : Fin 3, (x, y) ∈ E)) → 3 ≤ E.card
  decide +kernel

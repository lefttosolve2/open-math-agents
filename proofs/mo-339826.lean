import OMAStatements.S_mo_339826
import Mathlib

open OMA.S_mo_339826

theorem OMA.solution : type_of% @OMA.S_mo_339826.main := by
  rintro V G ⟨C⟩
  refine ⟨fun u v => G.Adj u v ∧ C v = C u + 1, ⟨fun u v h => h.1, ?_⟩, ?_⟩
  · intro u v hadj
    have hne : C u ≠ C v := C.valid hadj
    have key : ∀ a b : Fin 3, a ≠ b → (b = a + 1 ↔ ¬ a = b + 1) := by decide
    constructor
    · rintro ⟨_, h1⟩ ⟨_, h2⟩
      exact (key _ _ hne).1 h1 h2
    · intro hno
      exact ⟨hadj, (key _ _ hne).2 fun h => hno ⟨hadj.symm, h⟩⟩
  · rintro ⟨p, x, hadj, hclose, hO⟩
    have hall : ∀ i, i ≤ p → C (x (2 * i)) = C (x 0) := by
      intro i
      induction i with
      | zero =>
        intro _
        rfl
      | succ i ih =>
        intro hi
        have h := hO i (by omega)
        have h1 : C (x (2 * i + 1)) = C (x (2 * i)) + 1 := h.1.2
        have h2 : C (x (2 * i + 1)) = C (x (2 * i + 2)) + 1 := h.2.2
        have h3 : C (x (2 * i + 2)) = C (x (2 * i)) := add_right_cancel (h2.symm.trans h1)
        rw [show 2 * (i + 1) = 2 * i + 2 by ring, h3]
        exact ih (by omega)
    exact C.valid hclose (hall p le_rfl)

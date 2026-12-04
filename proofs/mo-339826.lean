import OMAStatements.S_mo_339826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_339826.main := by
  intro V G hC
  obtain ⟨C⟩ := hC
  refine ⟨fun u v => G.Adj u v ∧ C v = C u + 1, ?_, ?_⟩
  · unfold OMA.S_mo_339826.IsOrientation
    refine ⟨?_, ?_⟩
    · intro u v h
      exact h.1
    · intro u v hadj
      have hne : C u ≠ C v := C.valid hadj
      have key : ∀ a b : Fin 3, a ≠ b → (b = a + 1 ↔ ¬ a = b + 1) := by decide
      constructor
      · intro h1 h2
        exact (key _ _ hne).mp h1.2 h2.2
      · intro h
        refine ⟨hadj, (key _ _ hne).mpr ?_⟩
        intro h2
        exact h ⟨hadj.symm, h2⟩
  · unfold OMA.S_mo_339826.HasBadCycle
    rintro ⟨p, x, hadj, hclose, hO⟩
    have hc : ∀ i, i ≤ p → C (x (2 * i)) = C (x 0) := by
      intro i
      induction i with
      | zero =>
        intro _
        rfl
      | succ i ih =>
        intro hi
        have h := hO i (by omega)
        have e : C (x (2 * i)) + 1 = C (x (2 * i + 2)) + 1 := h.1.2.symm.trans h.2.2
        have e2 := add_right_cancel e
        have e3 : 2 * (i + 1) = 2 * i + 2 := by ring
        rw [e3, ← e2]
        exact ih (by omega)
    exact C.valid hclose (hc p le_rfl)

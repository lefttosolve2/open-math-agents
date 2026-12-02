import OMAStatements.S_mo_339826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_339826.main := by
  intro V G ⟨c⟩
  have key : ∀ a b : Fin 3, a ≠ b → (b = a + 1 ↔ ¬ (a = b + 1)) := by decide
  have canc : ∀ a b : Fin 3, a + 1 = b + 1 → a = b := by decide
  refine ⟨fun u v => G.Adj u v ∧ c v = c u + 1, ⟨fun u v h => h.1, ?_⟩, ?_⟩
  · intro u v huv
    have hne : c u ≠ c v := c.valid huv
    constructor
    · rintro ⟨_, h1⟩ ⟨_, h2⟩
      exact (key _ _ hne).mp h1 h2
    · intro h
      refine ⟨huv, (key _ _ hne).mpr ?_⟩
      intro h2
      exact h ⟨huv.symm, h2⟩
  · rintro ⟨p, x, hadj, hclose, hO⟩
    have hcol : ∀ i : ℕ, i ≤ p → c (x (2 * i)) = c (x 0) := by
      intro i
      induction i with
      | zero =>
        intro _
        rfl
      | succ i ih =>
        intro hi
        have h1 := (hO i (by omega)).1.2
        have h2 := (hO i (by omega)).2.2
        have h3 : c (x (2 * i + 2)) = c (x (2 * i)) := canc _ _ (h2.symm.trans h1)
        rw [show 2 * (i + 1) = 2 * i + 2 by ring, h3]
        exact ih (by omega)
    exact c.valid hclose (hcol p le_rfl)

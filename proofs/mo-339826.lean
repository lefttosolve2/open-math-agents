import OMAStatements.S_mo_339826
import Mathlib

open OMA.S_mo_339826

theorem OMA.solution : type_of% @OMA.S_mo_339826.main := by
  rintro V G ⟨c⟩
  let O : V → V → Prop := fun u v => G.Adj u v ∧ c v = c u + 1
  refine ⟨O, ⟨fun _ _ h => h.1, ?_⟩, ?_⟩
  · intro u v huv
    have hne := c.valid huv
    have hfin : ∀ i j : Fin 3, i ≠ j → (j = i + 1 ↔ ¬ i = j + 1) := by decide
    simpa [O, huv, huv.symm] using hfin (c u) (c v) hne
  · rintro ⟨p, x, _, hclose, h⟩
    have he : ∀ i ≤ p, c (x (2*i)) = c (x 0) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        obtain ⟨ha,hb⟩ := h i (by omega)
        have hc : c (x (2*i+2)) + 1 = c (x (2*i)) + 1 := hb.2.symm.trans ha.2
        rw [show 2*(i+1) = 2*i+2 by omega, add_right_cancel hc]
        exact ih (by omega)
    exact c.valid hclose (he p le_rfl)

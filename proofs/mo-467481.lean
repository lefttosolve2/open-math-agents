import OMAStatements.S_mo_467481
import Mathlib

namespace OMA.P_mo_467481

open OMA.S_mo_467481

/-- The drawing of the edgeless graph on one vertex. -/
def D0 : PlaneDrawing (⊥ : SimpleGraph (Fin 1)) where
  pos := fun _ => (0, 0)
  pos_inj := fun a b _ => Subsingleton.elim a b
  arc := fun _ _ h => False.elim h
  arc_cont := fun _ _ h => False.elim h
  arc_inj := fun _ _ h => False.elim h
  arc_start := fun _ _ h => False.elim h
  arc_end := fun _ _ h => False.elim h
  arc_symm := fun _ _ h => False.elim h
  arc_avoid := fun _ _ h => False.elim h

end OMA.P_mo_467481

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467481.main) := by
  rintro ⟨f, -, h⟩
  obtain ⟨S, -, -, hS⟩ := h 1 ⊥ OMA.P_mo_467481.D0
  have h0 := hS 0
  have h1 : 3 * 1 ≤ 2 * 1 := by
    refine le_trans (Nat.mul_le_mul_left 3 ?_) h0
    apply Finset.card_pos.mpr
    exact ⟨0, by simp⟩
  omega

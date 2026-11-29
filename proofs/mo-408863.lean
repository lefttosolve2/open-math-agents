import OMAStatements.S_mo_408863
import Mathlib

open OMA.S_mo_408863

namespace OMA.Am50b

lemma key : ∀ t u w : ZMod 16,
    (((u ^ 2 - t * w).val % 2 = 1 →
        ((u ^ 2 - t * w) ^ 2 - 4 * u ^ 2 * (u - t) * (u - w)).val % 4 = 1) ∧
     ((u ^ 2 - t * w).val % 2 = 0 →
        ((u ^ 2 - t * w) ^ 2 - 4 * u ^ 2 * (u - t) * (u - w)).val = 0 ∨
        ((u ^ 2 - t * w) ^ 2 - 4 * u ^ 2 * (u - t) * (u - w)).val = 4) ∧
     ((u ^ 2 - t * w) ^ 2 - 4 * u ^ 2 * (u - t) * (u - w)).val ≠ 8 ∧
     ((u ^ 2 - t * w) ^ 2 - 4 * u ^ 2 * (u - t) * (u - w)).val ≠ 12) := by
  decide +kernel

end OMA.Am50b

theorem OMA.solution : type_of% @OMA.S_mo_408863.main := by
  intro t u w
  have k := OMA.Am50b.key (t : ZMod 16) (u : ZMod 16) (w : ZMod 16)
  have hx : (((u ^ 2 - t * w : ℤ) : ZMod 16)) = (u : ZMod 16) ^ 2 - (t : ZMod 16) * (w : ZMod 16) := by
    push_cast; ring
  have hd : (((D t u w : ℤ) : ZMod 16)) = ((u : ZMod 16) ^ 2 - (t : ZMod 16) * (w : ZMod 16)) ^ 2 -
      4 * (u : ZMod 16) ^ 2 * ((u : ZMod 16) - (t : ZMod 16)) * ((u : ZMod 16) - (w : ZMod 16)) := by
    unfold D; push_cast; ring
  have vx := ZMod.val_intCast (n := 16) (u ^ 2 - t * w)
  have vd := ZMod.val_intCast (n := 16) (D t u w)
  rw [hx] at vx
  rw [hd] at vd
  generalize ((u : ZMod 16) ^ 2 - (t : ZMod 16) * (w : ZMod 16)).val = a at *
  generalize (((u : ZMod 16) ^ 2 - (t : ZMod 16) * (w : ZMod 16)) ^ 2 -
      4 * (u : ZMod 16) ^ 2 * ((u : ZMod 16) - (t : ZMod 16)) * ((u : ZMod 16) - (w : ZMod 16))).val = b at *
  obtain ⟨k1, k2, k3, k4⟩ := k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

import OMAStatements.S_mo_485976
import Mathlib

/-!
Maschke's theorem is in Mathlib: for a finite group G with |G| nonzero in k, every k[G]-module is
semisimple, in particular k[G] itself, so k[G] is a semisimple ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_485976.main := by
  intro k G _ _ _ h
  have : NeZero (Nat.card G : k) := ⟨h⟩
  infer_instance

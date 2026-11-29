import OMAStatements.S_mo_216030
import Mathlib

open OMA.S_mo_216030

/-!
True for any finite group in place of the units. Pairs `(a, b)` with `(a b)⁻¹ ∈ S` correspond to
pairs `(a, s)` with `s ∈ S` via `s = (a b)⁻¹`, `b = a⁻¹ s⁻¹`; pairs with `a⁻¹ b ∈ S` correspond via
`s = a⁻¹ b`, `b = a s`. Both counts are therefore `|G| |S|`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N _
  set S := smallResidueUnits α N
  constructor
  · let e : {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) // (ab.1 * ab.2)⁻¹ ∈ S} ≃ ((ZMod α)ˣ) × S :=
      { toFun := fun ab => (ab.1.1, ⟨(ab.1.1 * ab.1.2)⁻¹, ab.2⟩)
        invFun := fun as => ⟨(as.1, as.1⁻¹ * (as.2.1)⁻¹), by simp⟩
        left_inv := fun ab => by ext <;> simp
        right_inv := fun as => by ext <;> simp }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
  · let e : {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) // ab.1⁻¹ * ab.2 ∈ S} ≃ ((ZMod α)ˣ) × S :=
      { toFun := fun ab => (ab.1.1, ⟨ab.1.1⁻¹ * ab.1.2, ab.2⟩)
        invFun := fun as => ⟨(as.1, as.1 * as.2.1), by simp⟩
        left_inv := fun ab => by ext <;> simp
        right_inv := fun as => by ext <;> simp }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]

import OMAStatements.S_mo_216030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N _
  classical
  set S := OMA.S_mo_216030.smallResidueUnits α N
  constructor
  · let e : {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) // (ab.1 * ab.2)⁻¹ ∈ S} ≃ ((ZMod α)ˣ) × {u // u ∈ S} :=
      { toFun := fun ab => (ab.1.1, ⟨(ab.1.1 * ab.1.2)⁻¹, ab.2⟩)
        invFun := fun p => ⟨(p.1, p.1⁻¹ * p.2.1⁻¹), by simpa [mul_inv_rev] using p.2.2⟩
        left_inv := by
          rintro ⟨⟨a, b⟩, h⟩
          simp
        right_inv := by
          rintro ⟨a, ⟨u, hu⟩⟩
          simp }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]
  · let e : {ab : ((ZMod α)ˣ) × ((ZMod α)ˣ) // ab.1⁻¹ * ab.2 ∈ S} ≃ ((ZMod α)ˣ) × {u // u ∈ S} :=
      { toFun := fun ab => (ab.1.1, ⟨ab.1.1⁻¹ * ab.1.2, ab.2⟩)
        invFun := fun p => ⟨(p.1, p.1 * p.2.1), by simpa using p.2.2⟩
        left_inv := by
          rintro ⟨⟨a, b⟩, h⟩
          simp
        right_inv := by
          rintro ⟨a, ⟨u, hu⟩⟩
          simp }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe]

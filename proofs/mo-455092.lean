import OMAStatements.S_mo_455092
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455092.main := by
  intro H
  let _ : TopologicalSpace (Multiplicative (ZMod 3)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 3)) := ⟨rfl⟩
  obtain ⟨C, ⟨e⟩⟩ := H (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)
  have key : ∀ b : Multiplicative (ZMod 3),
      (∃ h : Multiplicative (ZMod 3) ≃ₜ Multiplicative (ZMod 3),
        ∀ x, h (Multiplicative.ofAdd 1 * x) = b * h x) ↔ b ≠ 1 := by
    intro b
    constructor
    · rintro ⟨h, hh⟩ rfl
      have := hh 1
      rw [one_mul, mul_one] at this
      have := h.injective this
      revert this
      decide
    · intro hb
      have : b = Multiplicative.ofAdd 1 ∨ b = Multiplicative.ofAdd 2 := by
        revert b; decide
      rcases this with rfl | rfl
      · exact ⟨Homeomorph.refl _, fun x => rfl⟩
      · refine ⟨(Equiv.inv (Multiplicative (ZMod 3))).toHomeomorphOfDiscrete, fun x => ?_⟩
        show (Multiplicative.ofAdd 1 * x)⁻¹ = Multiplicative.ofAdd 2 * x⁻¹
        rw [mul_inv_rev, mul_comm]
        rfl
  have e2 := (Equiv.subtypeEquivRight key).symm.trans e
  have h1 : Nat.card C = 2 := by
    rw [← Nat.card_congr e2, Nat.card_eq_fintype_card]
    rfl
  have h2 := Subgroup.card_subgroup_dvd_card C
  rw [h1, Nat.card_eq_fintype_card] at h2
  revert h2
  decide

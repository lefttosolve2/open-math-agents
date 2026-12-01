import OMAStatements.S_mo_455092
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455092.main := by
  intro hmain
  letI : TopologicalSpace (Multiplicative (ZMod 3)) := ⊥
  haveI : DiscreteTopology (Multiplicative (ZMod 3)) := ⟨rfl⟩
  obtain ⟨C, ⟨e⟩⟩ := hmain (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)
  have key : ∀ b : Multiplicative (ZMod 3),
      (∃ h : Multiplicative (ZMod 3) ≃ₜ Multiplicative (ZMod 3),
        ∀ x, h (Multiplicative.ofAdd 1 * x) = b * h x) ↔ b ≠ 1 := by
    intro b
    constructor
    · rintro ⟨h, hh⟩ rfl
      have h1 := hh 1
      rw [one_mul, mul_one] at h1
      exact absurd (h.injective h1) (by decide)
    · intro hb
      have hb' : b = Multiplicative.ofAdd 1 ∨ b = (Multiplicative.ofAdd 1)⁻¹ := by
        revert b
        decide
      rcases hb' with rfl | rfl
      · exact ⟨Homeomorph.refl _, fun x => rfl⟩
      · let hi : Multiplicative (ZMod 3) ≃ₜ Multiplicative (ZMod 3) :=
          Homeomorph.mk (Equiv.inv (Multiplicative (ZMod 3))) continuous_of_discreteTopology
            continuous_of_discreteTopology
        refine ⟨hi, ?_⟩
        intro x
        show (Multiplicative.ofAdd 1 * x)⁻¹ = (Multiplicative.ofAdd 1)⁻¹ * x⁻¹
        rw [mul_inv_rev, mul_comm]
  have hcard : Nat.card C = 2 := by
    rw [← Nat.card_congr e, Nat.card_congr (Equiv.subtypeEquivRight key),
      Nat.card_eq_fintype_card]
    rfl
  have h3 : Nat.card C ∣ Nat.card (Multiplicative (ZMod 3)) := Subgroup.card_subgroup_dvd_card C
  have hG : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [hcard, hG] at h3
  norm_num at h3

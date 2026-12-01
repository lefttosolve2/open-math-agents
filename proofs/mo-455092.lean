import OMAStatements.S_mo_455092
import Mathlib

/-!
In `G = ℤ/3` (written multiplicatively, discrete topology) take `a` a generator. A homeomorphism
with `h (a * x) = b * h x` is injective, so `b ≠ 1`; inversion and the identity show that `a` and
`a⁻¹` qualify. The class has 2 elements, but every subgroup of `G` has order dividing 3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_455092.main := by
  intro H
  letI : TopologicalSpace (Multiplicative (ZMod 3)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 3)) := ⟨rfl⟩
  set a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1 with ha
  obtain ⟨C, ⟨e⟩⟩ := H (Multiplicative (ZMod 3)) a
  have hS : {b : Multiplicative (ZMod 3) | ∃ h : Multiplicative (ZMod 3) ≃ₜ Multiplicative (ZMod 3),
      ∀ x, h (a * x) = b * h x} = {a, a⁻¹} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hh⟩
      have hb : ∀ b : Multiplicative (ZMod 3), b = a ∨ b = a⁻¹ ∨ b = 1 := by
        rw [ha]; decide
      rcases hb b with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · subst h1
        have := h.injective ((hh 1).trans (one_mul _))
        rw [mul_one, ha] at this
        exact absurd this (by decide)
    · rintro (rfl | rfl)
      · exact ⟨Homeomorph.refl _, fun x => rfl⟩
      · refine ⟨Homeomorph.inv _, fun x => ?_⟩
        simp [mul_comm]
  have h1 := Nat.card_congr e
  have h2 := Subgroup.card_subgroup_dvd_card C
  have h3 : Nat.card (↥{b : Multiplicative (ZMod 3) | ∃ h : Multiplicative (ZMod 3) ≃ₜ
      Multiplicative (ZMod 3), ∀ x, h (a * x) = b * h x}) = 2 := by
    rw [hS, Nat.card_coe_set_eq, Set.ncard_pair (by rw [ha]; decide)]
  have h4 : Nat.card C = 2 := h1.symm.trans h3
  have h5 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; rfl
  rw [h4, h5] at h2
  exact absurd h2 (by decide)

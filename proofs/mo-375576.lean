import OMAStatements.S_mo_375576
import Mathlib

open OMA.S_mo_375576

namespace OMA.P_mo_375576

lemma part1 (A : Type) [CommRing A] (h : ∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) : N A = ⊤ := by
  obtain ⟨u, hu⟩ := h
  rw [eq_top_iff]
  intro y _
  apply AddSubgroup.subset_closure
  obtain ⟨v, hv⟩ := hu
  refine ⟨u, ↑v⁻¹ * y, ?_⟩
  have e : (u : A) ^ 2 * (↑v⁻¹ * y) - ↑v⁻¹ * y = ((u : A) ^ 2 - 1) * (↑v⁻¹ * y) := by ring
  rw [e, ← hv, ← mul_assoc, Units.mul_inv, one_mul]

lemma N_eq_bot (A : Type) [CommRing A] (h : ∀ u : Aˣ, (u : A) ^ 2 = 1) : N A = ⊥ := by
  rw [eq_bot_iff, N, AddSubgroup.closure_le]
  rintro x ⟨u, a, rfl⟩
  simp [h u]

end OMA.P_mo_375576

open OMA.P_mo_375576 in
theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  refine ⟨part1, ?_, N_eq_bot _ (by decide), N_eq_bot _ (by decide)⟩
  intro A _ _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
  apply part1
  -- some residue class avoids `0, 1, -1`
  obtain ⟨r, h0, h1, h2⟩ : ∃ r : IsLocalRing.ResidueField A, r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 := by
    by_contra hcon
    push Not at hcon
    have key : ∀ x : IsLocalRing.ResidueField A, x = 0 ∨ x = 1 ∨ x = -1 := by
      intro x
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      by_cases hx1 : x = 1
      · exact Or.inr (Or.inl hx1)
      exact Or.inr (Or.inr (hcon x hx0 hx1))
    rcases key a with rfl | rfl | rfl <;> rcases key b with rfl | rfl | rfl <;>
      rcases key c with rfl | rfl | rfl <;> rcases key d with rfl | rfl | rfl <;>
      simp_all
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective r
  have hu : IsUnit u := (IsLocalRing.residue_ne_zero_iff_isUnit u).mp h0
  refine ⟨hu.unit, ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  simp only [IsUnit.unit_spec, map_sub, map_pow, map_one]
  intro h
  have : (IsLocalRing.residue A u - 1) * (IsLocalRing.residue A u + 1) = 0 := by
    rw [← h]; ring
  rcases mul_eq_zero.mp this with h' | h'
  · exact h1 (sub_eq_zero.mp h')
  · exact h2 (eq_neg_of_add_eq_zero_left h')

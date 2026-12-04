import OMAStatements.S_mo_375576
import Mathlib

open OMA.S_mo_375576

theorem part1_375576 (A : Type) [CommRing A] (h : ∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) :
    N A = ⊤ := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨w, hw⟩ := hu
  rw [eq_top_iff]
  intro x _
  apply AddSubgroup.subset_closure
  refine ⟨u, (w⁻¹ : Aˣ) * x, ?_⟩
  have : (u : A) ^ 2 * ((w⁻¹ : Aˣ) * x) - (w⁻¹ : Aˣ) * x = ((u : A) ^ 2 - 1) * ((w⁻¹ : Aˣ) * x) := by
    ring
  rw [this, ← hw, ← mul_assoc, Units.mul_inv, one_mul]

theorem bot_375576 (A : Type) [CommRing A] (h : ∀ u : Aˣ, (u : A) ^ 2 = 1) : N A = ⊥ := by
  unfold N
  rw [AddSubgroup.closure_eq_bot_iff]
  rintro x ⟨u, a, rfl⟩
  simp [h u]

theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  refine ⟨part1_375576, ?_, bot_375576 _ (by decide), bot_375576 _ (by decide)⟩
  intro A _ _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
  apply part1_375576
  have hex : ∃ x : IsLocalRing.ResidueField A, x ≠ 0 ∧ x ^ 2 ≠ 1 := by
    classical
    by_contra hcon
    push_neg at hcon
    have hmem : ∀ x : IsLocalRing.ResidueField A, x ∈ ({0, 1, -1} : Finset _) := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · rcases sq_eq_one_iff.mp (hcon x hx) with h1 | h1 <;> simp [h1]
    have hsub : ({a, b, c, d} : Finset _) ⊆ ({0, 1, -1} : Finset (IsLocalRing.ResidueField A)) :=
      fun x _ => hmem x
    have h4 : ({a, b, c, d} : Finset (IsLocalRing.ResidueField A)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    have h3 : ({0, 1, -1} : Finset (IsLocalRing.ResidueField A)).card ≤ 3 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
      simp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx0, hx2⟩ := hex
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective x
  have hu : IsUnit u := (IsLocalRing.residue_ne_zero_iff_isUnit u).mp hx0
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [map_sub, map_pow, map_one]
  exact sub_ne_zero.mpr hx2

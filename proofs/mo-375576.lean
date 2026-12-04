import OMAStatements.S_mo_375576
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_375576 (N)

theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  have hunit : ∀ (A : Type) [CommRing A], (∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) → N A = ⊤ := by
    intro A _ ⟨u, v, hv⟩
    refine le_antisymm le_top (fun x _ => ?_)
    have hx : x = (u : A) ^ 2 * (((v⁻¹ : Aˣ) : A) * x) - (((v⁻¹ : Aˣ) : A) * x) := by
      rw [← sub_one_mul, ← hv, ← mul_assoc, Units.mul_inv, one_mul]
    exact AddSubgroup.subset_closure ⟨u, ((v⁻¹ : Aˣ) : A) * x, hx⟩
  refine ⟨hunit, ?_, ?_, ?_⟩
  · intro A _ _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
    have h3 : ∀ x : IsLocalRing.ResidueField A, ¬ (x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1) →
        x = 0 ∨ x = 1 ∨ x = -1 := fun x hx => by
      by_cases h0 : x = 0
      · exact Or.inl h0
      · by_cases h1 : x = 1
        · exact Or.inr (Or.inl h1)
        · by_cases hm : x = -1
          · exact Or.inr (Or.inr hm)
          · exact absurd ⟨h0, h1, hm⟩ hx
    have hr : ∃ r : IsLocalRing.ResidueField A, r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 := by
      by_cases ha : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1
      · exact ⟨a, ha⟩
      by_cases hb : b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1
      · exact ⟨b, hb⟩
      by_cases hc : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1
      · exact ⟨c, hc⟩
      by_cases hd : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ -1
      · exact ⟨d, hd⟩
      exfalso
      rcases h3 a ha with rfl | rfl | rfl <;>
        rcases h3 b hb with rfl | rfl | rfl <;> (try exact absurd rfl hab) <;>
        rcases h3 c hc with rfl | rfl | rfl <;> (try exact absurd rfl hac) <;>
        (try exact absurd rfl hbc) <;>
        rcases h3 d hd with rfl | rfl | rfl <;> (try exact absurd rfl had) <;>
        (try exact absurd rfl hbd) <;> exact absurd rfl hcd
    obtain ⟨r, hr0, hr1, hrm1⟩ := hr
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit x).mp hr0
    refine hunit A ⟨u, (IsLocalRing.residue_ne_zero_iff_isUnit ((u : A) ^ 2 - 1)).mp ?_⟩
    rw [map_sub, map_pow, map_one, hu]
    intro h0
    have hfac : (IsLocalRing.residue A x - 1) * (IsLocalRing.residue A x + 1) = 0 := by
      rw [← h0]
      ring
    rcases mul_eq_zero.mp hfac with h' | h'
    · exact hr1 (sub_eq_zero.mp h')
    · exact hrm1 (by rw [← add_zero (-1 : IsLocalRing.ResidueField A), ← h']; ring)
  · refine le_antisymm ?_ bot_le
    unfold OMA.S_mo_375576.N
    rw [AddSubgroup.closure_le]
    rintro x ⟨u, a, rfl⟩
    have hsq : ∀ y z : ZMod 3, y * z = 1 → y ^ 2 = 1 := by
      intro y z hyz
      fin_cases y <;> fin_cases z <;> revert hyz <;> decide
    rw [SetLike.mem_coe, AddSubgroup.mem_bot,
      hsq (u : ZMod 3) ((u⁻¹ : (ZMod 3)ˣ) : ZMod 3) u.mul_inv, one_mul, sub_self]
  · refine le_antisymm ?_ bot_le
    unfold OMA.S_mo_375576.N
    rw [AddSubgroup.closure_le]
    rintro x ⟨u, a, rfl⟩
    have hsq : ∀ y z : ZMod 2, y * z = 1 → y ^ 2 = 1 := by
      intro y z hyz
      fin_cases y <;> fin_cases z <;> revert hyz <;> decide
    rw [SetLike.mem_coe, AddSubgroup.mem_bot,
      hsq (u : ZMod 2) ((u⁻¹ : (ZMod 2)ˣ) : ZMod 2) u.mul_inv, one_mul, sub_self]

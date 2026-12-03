import OMAStatements.S_mo_375576

open OMA.S_mo_375576 in
theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  have key : ∀ (A : Type) [CommRing A], (∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) → N A = ⊤ := by
    intro A _ ⟨u, hu⟩
    obtain ⟨w, hw⟩ := hu
    rw [eq_top_iff]
    intro x _
    apply AddSubgroup.subset_closure
    refine ⟨u, ↑w⁻¹ * x, ?_⟩
    have : ((u : A) ^ 2 - 1) * (↑w⁻¹ * x) = x := by
      rw [← hw, ← mul_assoc, Units.mul_inv, one_mul]
    linear_combination -this
  have small : ∀ n : ℕ, (∀ u : (ZMod n)ˣ, (u : ZMod n) ^ 2 = 1) → N (ZMod n) = ⊥ := by
    intro n hn
    rw [eq_bot_iff, N, AddSubgroup.closure_le]
    rintro x ⟨u, a, rfl⟩
    simp [hn u]
  have u3 : ∀ u : (ZMod 3)ˣ, (u : ZMod 3) ^ 2 = 1 := fun u =>
    ZMod.pow_card_sub_one_eq_one (p := 3) u.ne_zero
  have u2 : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) ^ 2 = 1 := fun u => by
    have h := ZMod.pow_card_sub_one_eq_one (p := 2) u.ne_zero
    norm_num at h
    simp [h]
  refine ⟨key, ?_, small 3 u3, small 2 u2⟩
  intro A _ _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
  apply key
  have ht : ∃ t : IsLocalRing.ResidueField A, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
    by_contra hcon
    push_neg at hcon
    have hv : ∀ t : IsLocalRing.ResidueField A, t = 0 ∨ t = 1 ∨ t = -1 := by
      intro t
      by_cases h0 : t = 0
      · exact Or.inl h0
      · by_cases h1 : t = 1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (hcon t h0 h1))
    rcases hv a with rfl | rfl | rfl <;> rcases hv b with rfl | rfl | rfl <;>
      rcases hv c with rfl | rfl | rfl <;> rcases hv d with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had
        | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
  obtain ⟨t, h0, h1, h2⟩ := ht
  obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective t
  have hs : IsUnit s := (IsLocalRing.residue_ne_zero_iff_isUnit s).mp h0
  refine ⟨hs.unit, ?_⟩
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [IsUnit.unit_spec, map_sub, map_pow, map_one]
  have e : (IsLocalRing.residue A s) ^ 2 - 1 =
      (IsLocalRing.residue A s - 1) * (IsLocalRing.residue A s + 1) := by ring
  rw [e]
  refine mul_ne_zero (sub_ne_zero.mpr h1) ?_
  intro h
  apply h2
  linear_combination h

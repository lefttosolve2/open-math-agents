import OMAStatements.S_mo_375576
import Mathlib

/-- If `u ^ 2 - 1` is a unit for some unit `u`, every element is a generator of `N A`. -/
theorem OMA.N_top (A : Type) [CommRing A] (u : Aˣ) (h : IsUnit ((u : A) ^ 2 - 1)) :
    OMA.S_mo_375576.N A = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨v, hv⟩ := h
  unfold OMA.S_mo_375576.N
  apply AddSubgroup.subset_closure
  refine ⟨u, (↑v⁻¹ : A) * x, ?_⟩
  have hx : ((u : A) ^ 2 - 1) * ((↑v⁻¹ : A) * x) = x := by
    rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]
  calc x = ((u : A) ^ 2 - 1) * ((↑v⁻¹ : A) * x) := hx.symm
    _ = (u : A) ^ 2 * ((↑v⁻¹ : A) * x) - (↑v⁻¹ : A) * x := by ring

/-- Among four distinct elements of a field one is different from `0`, `1`, `-1`. -/
theorem OMA.exists_ne_three (k : Type) [Field k] (a b c d : k) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ t : k, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
  by_contra hcon
  have key : ∀ t : k, t = 0 ∨ t = 1 ∨ t = -1 := by
    intro t
    by_cases h0 : t = 0
    · exact Or.inl h0
    by_cases h1 : t = 1
    · exact Or.inr (Or.inl h1)
    by_cases h2 : t = -1
    · exact Or.inr (Or.inr h2)
    exact absurd ⟨t, h0, h1, h2⟩ hcon
  rcases key a with rfl | rfl | rfl <;> rcases key b with rfl | rfl | rfl <;>
    rcases key c with rfl | rfl | rfl <;> rcases key d with rfl | rfl | rfl <;>
    first
      | exact hab rfl
      | exact hac rfl
      | exact had rfl
      | exact hbc rfl
      | exact hbd rfl
      | exact hcd rfl

theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro A _ ⟨u, hu⟩
    exact OMA.N_top A u hu
  · rintro A _ _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
    obtain ⟨t, ht0, ht1, htm1⟩ := OMA.exists_ne_three _ a b c d hab hac had hbc hbd hcd
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective t
    have hx : IsUnit x := (IsLocalRing.residue_ne_zero_iff_isUnit x).mp ht0
    have hx2 : IsUnit (x ^ 2 - 1) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub, map_pow, map_one]
      have hfac : (IsLocalRing.residue A x) ^ 2 - 1 =
          (IsLocalRing.residue A x - 1) * (IsLocalRing.residue A x + 1) := by ring
      rw [hfac]
      exact mul_ne_zero (sub_ne_zero.mpr ht1) (fun h => htm1 (eq_neg_of_add_eq_zero_left h))
    exact OMA.N_top A hx.unit (by rw [IsUnit.unit_spec]; exact hx2)
  · unfold OMA.S_mo_375576.N
    rw [AddSubgroup.closure_eq_bot_iff]
    rintro x ⟨u, a, rfl⟩
    have h : ∀ y z : ZMod 3, y * z = 1 → y ^ 2 = 1 := by decide
    have hu : (u : ZMod 3) ^ 2 = 1 := h u ↑u⁻¹ u.mul_inv
    simp [hu]
  · unfold OMA.S_mo_375576.N
    rw [AddSubgroup.closure_eq_bot_iff]
    rintro x ⟨u, a, rfl⟩
    have h : ∀ y z : ZMod 2, y * z = 1 → y ^ 2 = 1 := by decide
    have hu : (u : ZMod 2) ^ 2 = 1 := h u ↑u⁻¹ u.mul_inv
    simp [hu]

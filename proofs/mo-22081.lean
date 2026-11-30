import OMAStatements.S_mo_22081

-- Credit: @Oceanswave
/-! Direct proof of `mo-22081`: average cluster overlap defines a `[0, 1]`-valued partition similarity score attaining `(1, 1)` iff `P = Q`. -/

theorem OMA.solution : type_of% @OMA.S_mo_22081.main := by
  intro α _
  refine ⟨fun P Q => if Fintype.card α = 0 then 1 else (∑ x, OMA.S_mo_22081.overlap P Q x) / (Fintype.card α : ℚ), fun P Q => ?_⟩
  classical
  have hpos : ∀ (R : Setoid α) (x : α), 0 < (OMA.S_mo_22081.cluster R x).card := fun R x =>
    Finset.card_pos.mpr ⟨x, by simp [OMA.S_mo_22081.cluster]⟩
  have h0 : ∀ (R S : Setoid α) (x : α), 0 ≤ OMA.S_mo_22081.overlap R S x := fun _ _ _ => by
    unfold OMA.S_mo_22081.overlap
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : ∀ (R S : Setoid α) (x : α), OMA.S_mo_22081.overlap R S x ≤ 1 := fun R S x => by
    unfold OMA.S_mo_22081.overlap
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (Nat.cast_nonneg _)
  have hsub : ∀ (R S : Setoid α) (x : α), OMA.S_mo_22081.overlap R S x = 1 ↔ ∀ y, R.r x y → S.r x y := fun R S x => by
    unfold OMA.S_mo_22081.overlap
    rw [div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (hpos R x).ne'), Nat.cast_inj]
    refine ⟨fun h y hy => ?_, fun h => congrArg Finset.card (Finset.inter_eq_left.mpr fun y hy => ?_)⟩
    · have hsub' : OMA.S_mo_22081.cluster R x ⊆ OMA.S_mo_22081.cluster S x :=
        Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left h.ge)
      simpa [OMA.S_mo_22081.cluster] using hsub' (by simp [OMA.S_mo_22081.cluster, hy])
    · simp only [OMA.S_mo_22081.cluster, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact h y hy
  by_cases hc : Fintype.card α = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hc
    simp only [if_pos hc]
    exact ⟨trivial, zero_le_one, le_refl _, fun _ => Setoid.ext fun x => isEmptyElim x, fun _ => ⟨trivial, trivial⟩⟩
  · have hsum1 : ∀ (R S : Setoid α), (∑ x, OMA.S_mo_22081.overlap R S x) / (Fintype.card α : ℚ) = 1 ↔ ∀ x y, R.r x y → S.r x y := fun R S => by
      rw [div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hc), show (Fintype.card α : ℚ) = ∑ _ : α, (1 : ℚ) by simp,
        Finset.sum_eq_sum_iff_of_le fun x _ => h1 R S x]
      exact ⟨fun h x => (hsub R S x).mp (h x (Finset.mem_univ x)), fun h x _ => (hsub R S x).mpr (h x)⟩
    simp only [if_neg hc]
    refine ⟨trivial, div_nonneg (Finset.sum_nonneg fun x _ => h0 P Q x) (Nat.cast_nonneg _),
      div_le_one_of_le₀ ((Finset.sum_le_sum fun x _ => h1 P Q x).trans_eq (by simp)) (Nat.cast_nonneg _), ?_⟩
    rw [hsum1, hsum1, Setoid.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ x y => ⟨h1 x y, h2 x y⟩, fun h => ⟨fun x y => (h x y).mp, fun x y => (h x y).mpr⟩⟩

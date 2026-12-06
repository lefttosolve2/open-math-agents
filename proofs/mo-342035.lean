import OMAStatements.S_mo_342035

theorem OMA.solution : type_of% @OMA.S_mo_342035.main := by
  intro G _ _ H _ _
  classical
  have extend : ∀ (i : ℕ) (S : Finset G), (Subgroup.closure (S : Set G)).index = i →
      2 ^ S.card * i ≤ Nat.card G →
      ∃ T : Finset G, Subgroup.closure (T : Set G) = ⊤ ∧
        2 ^ T.card ≤ Nat.card G := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro S hi hsize
      let K := Subgroup.closure (S : Set G)
      by_cases ht : K = ⊤
      · have : i = 1 := hi.symm.trans (Subgroup.index_eq_one.mpr ht)
        exact ⟨S, ht, by simpa [this] using hsize⟩
      · obtain ⟨g, hg⟩ : ∃ g : G, g ∉ K := by
          by_contra! h
          exact ht (Subgroup.eq_top_iff' K |>.mpr h)
        let T := insert g S
        let L := Subgroup.closure (T : Set G)
        have hgL : g ∈ L := Subgroup.subset_closure (by simp [T])
        have hKL : K ≤ L := Subgroup.closure_mono (by simp [T])
        have hne : K.subgroupOf L ≠ ⊤ := by
          intro h
          have : (⟨g, hgL⟩ : L) ∈ K.subgroupOf L := by rw [h]; trivial
          exact hg this
        have hr : 2 ≤ K.relIndex L := Subgroup.one_lt_index_of_ne_top hne
        have he := Subgroup.relIndex_mul_index hKL
        have dh : L.index < i := by
          rw [← hi, ← he]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hr
        have hn : g ∉ S := fun h => hg (Subgroup.subset_closure h)
        have hc : T.card = S.card + 1 := Finset.card_insert_of_notMem hn
        refine ih L.index dh T rfl ?_
        rw [hc, pow_succ, mul_assoc]
        calc
          _ ≤ 2 ^ S.card * (K.relIndex L * L.index) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
          _ ≤ _ := by rwa [he, hi]
  obtain ⟨S, hS, hc⟩ := extend (Nat.card G) ∅ (by simp) (by simp)
  refine ⟨S, Nat.le_log_of_pow_le (by decide) hc, fun f => ⟨?_, ?_⟩⟩
  · intro hf
    have h1 := hf 1 1
    have h2 : f 1 * 1 = f 1 * f 1 := by simpa only [one_mul, mul_one] using h1
    exact ⟨mul_left_cancel h2.symm, fun x s _ => hf x s⟩
  · rintro ⟨h1, hmult⟩ x y
    have hy : y ∈ Subgroup.closure (S : Set G) := hS.symm ▸ Subgroup.mem_top y
    have lift : ∀ x, f (x * y) = f x * f y := by
      induction hy using Subgroup.closure_induction with
      | mem s hs => exact fun x => hmult x s hs
      | one => simp [h1]
      | mul a b _ _ ha hb =>
        intro z
        rw [← mul_assoc, hb, ha, hb, mul_assoc]
      | inv a _ ha =>
        intro z
        have hv : f a⁻¹ * f a = 1 := by simpa [h1] using (ha a⁻¹).symm
        apply mul_right_cancel (b := f a)
        rw [← ha, inv_mul_cancel_right, mul_assoc, hv, mul_one]
    exact lift x

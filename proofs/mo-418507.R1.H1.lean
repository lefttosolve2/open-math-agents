import OMAReductions.R_mo_418507_R1

open OMA.S_mo_418507

namespace OMA.Mo418507H1

/-- Every matrix in `A k 2 (m + m)` has each row either empty or full, so it is uniquely
    determined by its `m`-element set of full rows. -/
private lemma card_A_two (k m : ℕ) :
    (A k 2 (m + m)).card = Nat.choose k m := by
  have hbij : ((Finset.univ : Finset (Fin k)).powersetCard m).card = (A k 2 (m + m)).card := by
    refine Finset.card_bij
      (fun R _ => R ×ˢ (Finset.univ : Finset (Fin 2))) ?_ ?_ ?_
    · intro R hR
      have hRm : R.card = m := (Finset.mem_powersetCard.mp hR).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_product, hRm, Finset.card_univ, Fintype.card_fin]
        omega
      · intro r
        by_cases hr : r ∈ R
        · have hrow : (R ×ˢ (Finset.univ : Finset (Fin 2))).filter (fun p => p.1 = r) =
              ({(r, 0), (r, 1)} : Finset (Fin k × Fin 2)) := by
            ext ⟨r', c⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨_, rfl⟩
              fin_cases c <;> simp
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨hr, rfl⟩
          rw [hrow, Finset.card_pair (by simp)]
          exact ⟨1, rfl⟩
        · have hrow : (R ×ˢ (Finset.univ : Finset (Fin 2))).filter (fun p => p.1 = r) = ∅ := by
            ext ⟨r', c⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
              Finset.notMem_empty, iff_false]
            rintro ⟨hr', rfl⟩
            exact hr hr'
          rw [hrow, Finset.card_empty]
          exact ⟨0, rfl⟩
    · intro R₁ _ R₂ _ heq
      ext r
      have hmem : (r, (0 : Fin 2)) ∈ R₁ ×ˢ (Finset.univ : Finset (Fin 2)) ↔
          (r, (0 : Fin 2)) ∈ R₂ ×ˢ (Finset.univ : Finset (Fin 2)) := by rw [heq]
      simpa using hmem
    · intro S hS
      obtain ⟨hSc, hrows⟩ := Finset.mem_filter.mp hS
      have hScard : S.card = m + m := (Finset.mem_powersetCard.mp hSc).2
      let R : Finset (Fin k) := Finset.univ.filter fun r => (r, (0 : Fin 2)) ∈ S
      have hpair : ∀ r : Fin k, ((r, (0 : Fin 2)) ∈ S ↔ (r, (1 : Fin 2)) ∈ S) := by
        intro r
        have hsub : S.filter (fun p => p.1 = r) ⊆ ({(r, 0), (r, 1)} : Finset (Fin k × Fin 2)) := by
          intro ⟨r', c⟩ hp
          obtain ⟨_, hrr⟩ := Finset.mem_filter.mp hp
          subst hrr
          fin_cases c <;> simp
        have hle : (S.filter (fun p => p.1 = r)).card ≤ 2 :=
          (Finset.card_le_card hsub).trans (Finset.card_le_two)
        obtain ⟨t, ht⟩ := hrows r
        have h02 : (S.filter (fun p => p.1 = r)).card = 0 ∨
            (S.filter (fun p => p.1 = r)).card = 2 := by omega
        rcases h02 with h0 | h2
        · have hemp : S.filter (fun p => p.1 = r) = ∅ := Finset.card_eq_zero.mp h0
          have hnot0 : (r, (0 : Fin 2)) ∉ S := fun h => by
            have : (r, (0 : Fin 2)) ∈ S.filter (fun p => p.1 = r) := Finset.mem_filter.mpr ⟨h, rfl⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          have hnot1 : (r, (1 : Fin 2)) ∉ S := fun h => by
            have : (r, (1 : Fin 2)) ∈ S.filter (fun p => p.1 = r) := Finset.mem_filter.mpr ⟨h, rfl⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          exact iff_of_false hnot0 hnot1
        · have hfull : S.filter (fun p => p.1 = r) = ({(r, 0), (r, 1)} : Finset (Fin k × Fin 2)) :=
            Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_pair (by simp), h2])
          have hmem0 : (r, (0 : Fin 2)) ∈ S :=
            (Finset.mem_filter.mp (hfull ▸ Finset.mem_insert_self _ _)).1
          have h1in : (r, (1 : Fin 2)) ∈ ({(r, 0), (r, 1)} : Finset (Fin k × Fin 2)) := by simp
          have hmem1 : (r, (1 : Fin 2)) ∈ S :=
            (Finset.mem_filter.mp (hfull ▸ h1in)).1
          exact iff_of_true hmem0 hmem1
      have hSeq : R ×ˢ (Finset.univ : Finset (Fin 2)) = S := by
        ext ⟨r, c⟩
        simp only [R, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        fin_cases c
        · rfl
        · exact hpair r
      have hRcard : R.card = m := by
        have hc := congrArg Finset.card hSeq
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hScard] at hc
        omega
      exact ⟨R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hRcard⟩, hSeq⟩
  rw [← hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Any pair of even column sizes summing to `i` embeds into `B k 2 i`. -/
private lemma choose_mul_le_card_B_two {k i a b : ℕ}
    (ha : Even a) (hb : Even b) (hab : a + b = i) :
    Nat.choose k a * Nat.choose k b ≤ (B k 2 i).card := by
  let f : Finset (Fin k) × Finset (Fin k) → Finset (Fin k × Fin 2) := fun p =>
    p.1.image (fun r => (r, (0 : Fin 2))) ∪ p.2.image (fun r => (r, (1 : Fin 2)))
  let dom := ((Finset.univ : Finset (Fin k)).powersetCard a) ×ˢ
    ((Finset.univ : Finset (Fin k)).powersetCard b)
  have hdisj : ∀ R₁ R₂ : Finset (Fin k),
      Disjoint (R₁.image (fun r => (r, (0 : Fin 2)))) (R₂.image (fun r => (r, (1 : Fin 2)))) := by
    intro R₁ R₂
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨r₂, _, hEq⟩ := Finset.mem_image.mp hx₂
    have h01 : (1 : Fin 2) = 0 := congrArg Prod.snd hEq
    exact absurd h01 (by decide)
  have hinj0 : Function.Injective (fun r : Fin k => (r, (0 : Fin 2))) :=
    fun _ _ h => congrArg Prod.fst h
  have hinj1 : Function.Injective (fun r : Fin k => (r, (1 : Fin 2))) :=
    fun _ _ h => congrArg Prod.fst h
  have hmaps : ∀ p ∈ dom, f p ∈ B k 2 i := by
    rintro ⟨R₁, R₂⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hc1 : R₁.card = a := (Finset.mem_powersetCard.mp h1).2
    have hc2 : R₂.card = b := (Finset.mem_powersetCard.mp h2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · dsimp [f]
      rw [Finset.card_union_of_disjoint (hdisj R₁ R₂), Finset.card_image_of_injective _ hinj0,
        Finset.card_image_of_injective _ hinj1, hc1, hc2, hab]
    · intro c
      fin_cases c
      · have hcol : (f (R₁, R₂)).filter (fun p => p.2 = (0 : Fin 2)) =
            R₁.image (fun r => (r, (0 : Fin 2))) := by
          ext ⟨r, c'⟩
          simp only [f, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨r', hr', rfl, rfl⟩ | ⟨r', _, _, h10⟩, hc'⟩
            · exact ⟨r', hr', rfl, rfl⟩
            · exact absurd (h10.trans hc') (by decide)
          · rintro ⟨r', hr', rfl, rfl⟩
            exact ⟨Or.inl ⟨r', hr', rfl, rfl⟩, rfl⟩
        change Even ((f (R₁, R₂)).filter (fun p => p.2 = (0 : Fin 2))).card
        rw [hcol, Finset.card_image_of_injective _ hinj0, hc1]
        exact ha
      · have hcol : (f (R₁, R₂)).filter (fun p => p.2 = (1 : Fin 2)) =
            R₂.image (fun r => (r, (1 : Fin 2))) := by
          ext ⟨r, c'⟩
          simp only [f, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨r', _, _, h01⟩ | ⟨r', hr', rfl, rfl⟩, hc'⟩
            · exact absurd (h01.trans hc') (by decide)
            · exact ⟨r', hr', rfl, rfl⟩
          · rintro ⟨r', hr', rfl, rfl⟩
            exact ⟨Or.inr ⟨r', hr', rfl, rfl⟩, rfl⟩
        change Even ((f (R₁, R₂)).filter (fun p => p.2 = (1 : Fin 2))).card
        rw [hcol, Finset.card_image_of_injective _ hinj1, hc2]
        exact hb
  have hfinj : Set.InjOn f dom := by
    rintro ⟨R₁, R₂⟩ _ ⟨S₁, S₂⟩ _ heq
    have h1 : R₁ = S₁ := by
      ext r
      have hm : (r, (0 : Fin 2)) ∈ f (R₁, R₂) ↔ (r, (0 : Fin 2)) ∈ f (S₁, S₂) := by rw [heq]
      simpa [f] using hm
    have h2 : R₂ = S₂ := by
      ext r
      have hm : (r, (1 : Fin 2)) ∈ f (R₁, R₂) ↔ (r, (1 : Fin 2)) ∈ f (S₁, S₂) := by rw [heq]
      simpa [f] using hm
    exact Prod.ext h1 h2
  have hle : dom.card ≤ (B k 2 i).card :=
    Finset.card_le_card_of_injOn f hmaps hfinj
  simpa [dom, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    using hle

end OMA.Mo418507H1

theorem OMA.solution : OMA.R_mo_418507_R1.H1 := by
  intro k i hk he hik
  obtain ⟨m, rfl⟩ := he
  rw [OMA.Mo418507H1.card_A_two k m]
  by_cases hm : Even m
  · have hpos : 1 ≤ Nat.choose k m := Nat.choose_pos (by omega)
    have hle : Nat.choose k m ≤ Nat.choose k m * Nat.choose k m :=
      Nat.le_mul_of_pos_right _ hpos
    exact hle.trans (OMA.Mo418507H1.choose_mul_le_card_B_two hm hm rfl)
  · have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact False.elim (hm ⟨0, rfl⟩)
      · exact h
    obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := by
      rcases Nat.even_or_odd m with h | ⟨t, ht⟩
      · exact False.elim (hm h)
      · exact ⟨t, ht⟩
    have ha : Even (m - 1) := ⟨t, by omega⟩
    have hb : Even (m + 1) := ⟨t + 1, by omega⟩
    have hsucc := Nat.choose_succ_right_eq k m
    have hcm : Nat.choose k m ≤ Nat.choose k (m + 1) := by
      have hmul : Nat.choose k m * (m + 1) ≤ Nat.choose k (m + 1) * (m + 1) := by
        rw [hsucc]
        exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hpos : 1 ≤ Nat.choose k (m - 1) := Nat.choose_pos (by omega)
    have hle : Nat.choose k m ≤ Nat.choose k (m - 1) * Nat.choose k (m + 1) :=
      calc
        Nat.choose k m ≤ Nat.choose k (m + 1) := hcm
        _ = 1 * Nat.choose k (m + 1) := (one_mul _).symm
        _ ≤ Nat.choose k (m - 1) * Nat.choose k (m + 1) := Nat.mul_le_mul_right _ hpos
    exact hle.trans (OMA.Mo418507H1.choose_mul_le_card_B_two ha hb (by omega))

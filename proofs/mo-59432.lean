import OMAStatements.S_mo_59432

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A hA
  constructor
  · let m := A.min' hA
    let M := A.max' hA
    have hm : m ∈ A := Finset.min'_mem A hA
    have hM : M ∈ A := Finset.max'_mem A hA
    let S₁ := A.image (fun x => m + x)
    let S₂ := A.image (fun x => x + M)
    have hS₁ : S₁ ⊆ A + A := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact Finset.add_mem_add hm hx
    have hS₂ : S₂ ⊆ A + A := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact Finset.add_mem_add hx hM
    have hcard₁ : S₁.card = A.card := Finset.card_image_of_injective A (fun _ _ h => add_left_cancel h)
    have hcard₂ : S₂.card = A.card := Finset.card_image_of_injective A (fun _ _ h => add_right_cancel h)
    have hinter : S₁ ∩ S₂ ⊆ {m + M} := by
      intro z hz
      rw [Finset.mem_inter] at hz
      rcases Finset.mem_image.mp hz.1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hz.2 with ⟨y, hy, hyz⟩
      have hxM : x ≤ M := Finset.le_max' A x hx
      have hmy : m ≤ y := Finset.min'_le A y hy
      rw [Finset.mem_singleton]
      omega
    have hcard_inter : (S₁ ∩ S₂).card ≤ 1 := by
      simpa using Finset.card_le_card hinter
    have hunion : (S₁ ∪ S₂).card ≤ (A + A).card := Finset.card_le_card (Finset.union_subset hS₁ hS₂)
    have hadd := Finset.card_union_add_card_inter S₁ S₂
    omega
  · let P := (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ≤ p.2)
    let Q := (A ×ˢ A).filter (fun p : ℤ × ℤ => p.2 ≤ p.1)
    have hsub : A + A ⊆ P.image (fun p => p.1 + p.2) := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
      rw [Finset.mem_image]
      by_cases hab : a ≤ b
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, le_of_not_ge hab⟩, add_comm b a⟩
    have hleP : (A + A).card ≤ P.card := le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hPQ : Q.card = P.card := by
      refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.swap_injective h
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩, Prod.swap_swap p⟩
    have hunion : P ∪ Q = A ×ˢ A := by
      ext ⟨a, b⟩
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases le_total a b with hab | hba
        · exact Or.inl ⟨h, hab⟩
        · exact Or.inr ⟨h, hba⟩
    have hinter : P ∩ Q = A.image (fun a => (a, a)) := by
      ext ⟨a, b⟩
      simp only [P, Q, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨ha, _⟩, hab⟩, ⟨_, hba⟩⟩
        exact ⟨a, ha, Prod.ext rfl (le_antisymm hab hba)⟩
      · rintro ⟨x, hx, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hx, hx⟩, le_rfl⟩, ⟨⟨hx, hx⟩, le_rfl⟩⟩
    have hcard_inter : (P ∩ Q).card = A.card := by
      rw [hinter]
      exact Finset.card_image_of_injective A (fun _ _ h => (Prod.mk.inj h).1)
    have hadd := Finset.card_union_add_card_inter P Q
    rw [hunion, Finset.card_product, hcard_inter, hPQ] at hadd
    have hmul : A.card * (A.card + 1) = A.card * A.card + A.card := by ring
    omega

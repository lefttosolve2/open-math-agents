import OMAStatements.S_mo_219896

open groupHomology

theorem OMA.H1_bound {H : Type} [Group H] [Finite H] (A : Rep ℤ H) [Finite A] :
    Finite (H1 A) ∧ Nat.card (H1 A) ≤ Nat.card A ^ (Nat.card H - 1) := by
  classical
  have hsurj : Function.Surjective (H1π A) := fun x =>
    H1_induction_on x (fun y => ⟨y, rfl⟩)
  have : Finite (H →₀ A) :=
    Finite.of_injective (fun x : H →₀ A => (x : H → A)) DFunLike.coe_injective
  have : Finite (cycles₁ A) := Subtype.finite
  have hfin : Finite (H1 A) := Finite.of_surjective _ hsurj
  refine ⟨hfin, ?_⟩
  let f : cycles₁ A → ({g : H // g ≠ 1} → A) := fun x g => x.1 g.1
  have key : ∀ x y : cycles₁ A, f x = f y → H1π A x = H1π A y := by
    intro x y hxy
    rw [H1π_eq_iff]
    have : x.1 - y.1 = Finsupp.single 1 ((x.1 - y.1) 1) := by
      ext g
      by_cases hg : g = 1
      · subst hg; simp
      · have := congrFun hxy ⟨g, hg⟩
        simp only [f] at this
        simp [Finsupp.single_apply, Ne.symm hg, this]
    rw [this]
    exact single_one_mem_boundaries₁ _
  let s : Set.range f → H1 A := fun v => H1π A (Classical.choose v.2)
  have hs : Function.Surjective s := by
    intro z
    obtain ⟨x, rfl⟩ := hsurj z
    refine ⟨⟨f x, x, rfl⟩, ?_⟩
    apply key
    exact Classical.choose_spec (⟨x, rfl⟩ : ∃ y, f y = f x)
  calc Nat.card (H1 A) ≤ Nat.card (Set.range f) := Nat.card_le_card_of_surjective s hs
    _ ≤ Nat.card ({g : H // g ≠ 1} → A) := Nat.card_mono (Set.toFinite _) (Set.subset_univ _) |>.trans_eq (by simp)
    _ = Nat.card A ^ (Nat.card H - 1) := by
      rw [Nat.card_fun]
      congr 1
      have := Fintype.ofFinite H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]

theorem OMA.solution : type_of% @OMA.S_mo_219896.main := by
  intro G _ _ p _ _ N _
  have hA : Finite (Abelianization N) := by
    obtain ⟨_⟩ := (inferInstance : Finite N)
    exact Finite.of_surjective _ (QuotientGroup.mk_surjective (s := commutator N))
  have hA' : Finite (Additive (Abelianization N)) := hA
  have h1 := OMA.H1_bound (Rep.of (OMA.S_mo_219896.conjRep N))
  have h2 := OMA.H1_bound (Rep.of (OMA.S_mo_219896.quotientConjRep N))
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

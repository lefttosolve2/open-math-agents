import OMAReductions.R_mo_513849_R1

-- Credit: @SOL644
-- Hall's theorem with m - |A| dummy vertices. For U inside B, the set
-- U ∪ (A ∖ N(U)) is independent, so |U| ≤ |N(U)| + m - |A|.

open Finset

theorem OMA.solution : OMA.R_mo_513849_R1.H1 := by
  classical
  intro n m R sym cap A B hd hA hB
  have hA' := cap A hA
  let t (y : B) := (A.filter fun x => R x y).disjSum (univ : Finset (Fin (m - A.card)))
  have hall (U : Finset B) : U.card ≤ (U.biUnion t).card := by
    rcases U.eq_empty_or_nonempty with h|⟨y₀,hy₀⟩
    · simp [h]
    let X := U.image (fun y : B => y.val)
    let N := (U.biUnion t).toLeft
    have hX : X ⊆ B := by
      intro y hy
      obtain ⟨z, -, rfl⟩ := mem_image.mp hy
      exact z.property
    have hn (x y : Fin n) (hx : x ∈ A \ N) (hy : y ∈ X) : ¬ R x y := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      intro he
      exact (mem_sdiff.mp hx).2 (mem_toLeft.mpr (mem_biUnion.mpr
        ⟨z,hz,inl_mem_disjSum.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)⟩))
    have hsmall := cap ((A \ N) ∪ X) (by
      intro x hx y hy hne
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
      · exact hA x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hne
      · exact hn x y hx hy
      · exact fun h => hn y x hy hx (sym x y h)
      · exact hB x (hX hx) y (hX hy) hne)
    rw [card_union_of_disjoint (hd.mono sdiff_subset hX)] at hsmall
    have hxcard : X.card = U.card := card_image_of_injective _ Subtype.val_injective
    have hright : (U.biUnion t).toRight = univ := by
      apply eq_univ_of_forall
      intro b
      exact mem_toRight.mpr (mem_biUnion.mpr ⟨y₀,hy₀,inr_mem_disjSum.mpr (mem_univ b)⟩)
    have ha : A.card ≤ (A \ N).card + N.card :=
      calc
        _ ≤ ((A \ N) ∪ N).card := card_le_card (by grind)
        _ ≤ _ := card_union_le _ _
    rw [← card_toLeft_add_card_toRight, hright, card_univ, Fintype.card_fin]
    change U.card ≤ N.card + (m - A.card)
    omega
  obtain ⟨p,hp,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let E := univ.image p
  have pick (x : Fin n) : ∃ y : Fin n, x ∈ E.toLeft → ∃ h : y ∈ B, p ⟨y,h⟩ = .inl x := by
    by_cases hx : x ∈ E.toLeft
    · obtain ⟨y, -, hy⟩ := mem_image.mp (mem_toLeft.mp hx)
      exact ⟨y.val,fun _ => ⟨y.property,hy⟩⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose f hf using pick
  have pick' (x : Fin n) (hx : x ∈ E.toLeft) : x ∈ A ∧ f x ∈ B ∧ R x (f x) := by
    obtain ⟨h,he⟩ := hf x hx
    have ht' := ht ⟨f x,h⟩
    rw [he] at ht'
    obtain ⟨ha,hr⟩ := mem_filter.mp (inl_mem_disjSum.mp ht')
    exact ⟨ha,h,hr⟩
  refine ⟨E.toLeft,fun x hx => (pick' x hx).1,f,?_,fun x hx => (pick' x hx).2,?_⟩
  · intro x hx y hy h
    obtain ⟨ha,he⟩ := hf x hx
    obtain ⟨hb,he'⟩ := hf y hy
    have e : (⟨f x,ha⟩ : B) = ⟨f y,hb⟩ := Subtype.ext h
    exact Sum.inl.inj (he.symm.trans ((congrArg p e).trans he'))
  · have hc : E.card = B.card := by simp [E,card_image_of_injective _ hp]
    have hs : E.toRight.card ≤ m - A.card := by
      simpa using card_le_univ E.toRight
    have ht' : E.toLeft.card + E.toRight.card = E.card := card_toLeft_add_card_toRight
    omega

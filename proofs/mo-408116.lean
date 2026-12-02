import OMAStatements.S_mo_408116

open OMA.S_mo_408116

theorem OMA.solution : type_of% @OMA.S_mo_408116.main := by
  classical
  have mono (S : Type) [Finite S] (f₁ f₂ : S → S)
      (h : ∀ x y, f₁ x = f₁ y → f₂ x = f₂ y) : numFact f₁ ≤ numFact f₂ := by
    let u (z : S) : S :=
      if hz : ∃ x, f₁ x = z then f₂ (Classical.choose hz) else z
    have hu (x : S) : u (f₁ x) = f₂ x := by
      have hx : ∃ y, f₁ y = f₁ x := ⟨x, rfl⟩
      unfold u
      rw [dif_pos hx]
      exact h _ _ (Classical.choose_spec hx)
    let lift (p : {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₁}) :
        {p : (S → S) × (S → S) // p.1 ∘ p.2 = f₂} :=
      ⟨(fun z => if z ∈ Set.range p.val.2 then u (p.val.1 z) else p.val.1 z, p.val.2), by
        funext x
        have hp : p.val.1 (p.val.2 x) = f₁ x := congrFun p.property x
        change (if p.val.2 x ∈ Set.range p.val.2 then u (p.val.1 (p.val.2 x))
          else p.val.1 (p.val.2 x)) = f₂ x
        rw [if_pos ⟨x, rfl⟩, hp, hu]⟩
    apply Nat.card_le_card_of_injective lift
    rintro ⟨⟨g, k⟩, hk⟩ ⟨⟨g', k'⟩, hk'⟩ he
    have he₂ : k = k' := congrArg Prod.snd (congrArg Subtype.val he)
    subst k'
    apply Subtype.ext
    apply Prod.ext
    · funext z
      by_cases hz : z ∈ Set.range k
      · obtain ⟨x, rfl⟩ := hz
        exact (congrFun hk x).trans (congrFun hk' x).symm
      · have he₁ := congrArg (fun p : (S → S) × (S → S) => p.1 z) (congrArg Subtype.val he)
        change (if z ∈ Set.range k then u (g z) else g z) =
          (if z ∈ Set.range k then u (g' z) else g' z) at he₁
        simpa only [if_neg hz] using he₁
    · rfl
  exact ⟨mono, fun S _ f c => mono S f (fun _ => c) (fun _ _ _ => rfl)⟩
import OMAStatements.S_mo_349745

open CategoryTheory OMA.S_mo_349745 in
theorem OMA.solution : type_of% @OMA.S_mo_349745.main := by
  intro V _ r
  refine ⟨?_, ?_⟩
  · refine ⟨CategoryTheory.Quotient r, inferInstance, Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor, ?_, ?_⟩
    · intro x y a b hab
      have e : Paths.lift (Paths.of V ⋙q (CategoryTheory.Quotient.functor r).toPrefunctor) = CategoryTheory.Quotient.functor r :=
        (Paths.lift_unique _ _ rfl).symm
      rw [e]
      exact CategoryTheory.Quotient.sound r hab
    · intro D _ p hp0
      have hp : ∀ (x y : Paths V) (f₁ f₂ : x ⟶ y), r f₁ f₂ →
          (Paths.lift p).map f₁ = (Paths.lift p).map f₂ := hp0
      refine ⟨CategoryTheory.Quotient.lift r (Paths.lift p) hp, ?_, ?_⟩
      · show Paths.of V ⋙q (CategoryTheory.Quotient.functor r ⋙ CategoryTheory.Quotient.lift r (Paths.lift p) hp).toPrefunctor = p
        rw [CategoryTheory.Quotient.lift_spec]
        exact Paths.lift_spec p
      · intro F hF
        apply CategoryTheory.Quotient.lift_unique
        exact Paths.lift_unique p _ hF
  · intro C D _ _ i j hi hj
    obtain ⟨F, hF, -⟩ := hi.2 D j hj.1
    obtain ⟨G, hG, -⟩ := hj.2 C i hi.1
    refine ⟨F, G, hF, hG, ?_, ?_⟩
    · obtain ⟨K, -, hK⟩ := hi.2 C i hi.1
      have h1 : F ⋙ G = K := by
        apply hK
        show (i ⋙q F.toPrefunctor) ⋙q G.toPrefunctor = i
        rw [hF, hG]
      have h2 : 𝟭 C = K := hK _ rfl
      rw [h1, h2]
    · obtain ⟨K, -, hK⟩ := hj.2 D j hj.1
      have h1 : G ⋙ F = K := by
        apply hK
        show (j ⋙q G.toPrefunctor) ⋙q F.toPrefunctor = j
        rw [hG, hF]
      have h2 : 𝟭 D = K := hK _ rfl
      rw [h1, h2]

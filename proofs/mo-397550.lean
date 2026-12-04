import OMAStatements.S_mo_397550

open OMA.S_mo_397550

theorem OMA.solution : type_of% @OMA.S_mo_397550.main := by
  intro X Y _ _ f
  constructor
  · intro h x x' he
    let A := ({x} : Set X)
    let a₀ : A := ⟨x, Set.mem_singleton x⟩
    have hsingle (a : A) : a = a₀ := Subtype.ext a.property
    have hA : LiftsAgainstTerminal f A := by
      intro g y hg
      exact ⟨g a₀, hg _, fun a => congrArg g (hsingle a)⟩
    let g : C(A ⊕ A, X) :=
      ⟨Sum.elim (fun _ => x) (fun _ => x'), continuous_const.sumElim continuous_const⟩
    have hg : ∀ a, f (g a) = f x := by
      rintro (a | a)
      · rfl
      · exact he.symm
    obtain ⟨z, _, hz⟩ := h A A hA hA g (f x) hg
    exact (hz (.inl a₀)).trans (hz (.inr a₀)).symm
  · intro hf A B _ _ hA _ g y hg
    let gA : C(A, X) := ⟨g ∘ Sum.inl, g.continuous.comp continuous_inl⟩
    obtain ⟨x, hx, _⟩ := hA gA y (fun a => hg (.inl a))
    exact ⟨x, hx, fun a => hf ((hg a).trans hx.symm)⟩

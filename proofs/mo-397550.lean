import OMAStatements.S_mo_397550

open OMA.S_mo_397550

universe u

private theorem punit_lifts {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : LiftsAgainstTerminal f PUnit.{u + 1} := by
  intro g y hg
  exact ⟨g PUnit.unit, hg _, fun a => congrArg g (Subsingleton.elim a PUnit.unit)⟩

private theorem lifting_criterion : type_of% @OMA.S_mo_397550.main.{u} := by
  intro X Y _ _ f
  constructor
  · intro good x x' hxx'
    let g : C(PUnit.{u + 1} ⊕ PUnit.{u + 1}, X) :=
      ⟨Sum.elim (fun _ => x) (fun _ => x'), continuous_const.sumElim continuous_const⟩
    have hg (a : PUnit.{u + 1} ⊕ PUnit.{u + 1}) : f (g a) = f x' := by
      cases a with
      | inl a => exact hxx'
      | inr a => rfl
    obtain ⟨z, _, hz⟩ := good PUnit PUnit (punit_lifts f) (punit_lifts f) g (f x') hg
    exact (hz (.inl .unit)).trans (hz (.inr .unit)).symm
  · intro hf A B _ _ hA _ g y hy
    by_cases h : Nonempty (A ⊕ B)
    · obtain ⟨a⟩ := h
      exact ⟨g a, hy a, fun b => hf ((hy b).trans (hy a).symm)⟩
    · let gA : C(A, X) := g.comp ⟨Sum.inl, continuous_inl⟩
      obtain ⟨x, hx, _⟩ := hA gA y (fun a => hy (.inl a))
      exact ⟨x, hx, fun a => (h ⟨a⟩).elim⟩

theorem OMA.solution : type_of% @OMA.S_mo_397550.main := lifting_criterion

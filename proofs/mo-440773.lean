import OMAStatements.S_mo_440773

namespace D8ComponentRange

lemma whole : ∀ (X : Type) [TopologicalSpace X] [Finite (ConnectedComponents X)]
    (f : X → ℝ),
    (∀ x y,x ∈ connectedComponent y → f x=f y) → (Set.range f).Finite := by
  intro X _ _ f hf
  let F : ConnectedComponents X → ℝ := Quotient.lift f
    (fun x y h => hf x y (connectedComponent_eq_iff_mem.1 h))
  apply (Set.finite_range F).subset
  rintro z ⟨x,rfl⟩
  exact ⟨ConnectedComponents.mk x,rfl⟩

end D8ComponentRange

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := D8ComponentRange.whole

import OMAStatements.S_mo_232760

-- Uniform elimination of imaginaries gives uniform quotients of definable relations.
theorem OMA.solution : type_of% @OMA.S_mo_232760.main := by
  intro D hEI
  intro X Y φ hφ
  let E : Y → Y → Prop := fun a b => ∀ x, φ x a ↔ φ x b
  have hEquiv : Equivalence E := by
    constructor
    · intro a x; exact Iff.rfl
    · intro a b hab x; exact (hab x).symm
    · intro a b c hab hbc x; exact (hab x).trans (hbc x)
  obtain ⟨Z, f, hf, hker⟩ := hEI E hEquiv (D.definable_kernel φ hφ)
  have htheta (y : Y) (x : X) :
      (∃ y' : Y, f y' = f y ∧ φ x y') ↔ φ x y := by
    constructor
    · rintro ⟨y', hy', hyx⟩
      exact ((hker y' y).mpr hy' x).mp hyx
    · intro hyx
      exact ⟨y, rfl, hyx⟩
  refine ⟨Z, Set.range f, (fun x z => ∃ y, f y = z ∧ φ x y), ?_, ?_, ?_⟩
  · exact D.definable_range f hf
  · exact D.definable_exists_preimage f φ hf hφ
  · intro y
    refine ⟨f y, ?_, ?_⟩
    · constructor
      · exact ⟨y, rfl⟩
      · intro x
        exact (htheta y x).symm
    · intro z hz
      obtain ⟨y', rfl⟩ := hz.1
      have hy : E y y' := by
        intro x
        exact (hz.2 x).trans (htheta y' x)
      exact ((hker y y').mp hy).symm



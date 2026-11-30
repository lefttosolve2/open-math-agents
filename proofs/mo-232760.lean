import OMAStatements.S_mo_232760

open OMA.S_mo_232760

theorem OMA.solution : type_of% @OMA.S_mo_232760.main := by
  intro D hEI X Y φ hφ
  have hE : Equivalence (fun y₁ y₂ : Y => ∀ x, φ x y₁ ↔ φ x y₂) :=
    ⟨fun _ _ => Iff.rfl, fun h x => (h x).symm, fun h1 h2 x => (h1 x).trans (h2 x)⟩
  obtain ⟨Z, f, hf, hfE⟩ := hEI _ hE (D.definable_kernel φ hφ)
  refine ⟨Z, Set.range f, fun x z => ∃ y, f y = z ∧ φ x y, D.definable_range f hf,
    D.definable_exists_preimage f φ hf hφ, ?_⟩
  intro y
  have key : ∀ x, φ x y ↔ ∃ y', f y' = f y ∧ φ x y' := by
    intro x
    constructor
    · intro h; exact ⟨y, rfl, h⟩
    · rintro ⟨y', hy', h⟩
      exact ((hfE y' y).2 hy' x).1 h
  refine ⟨f y, ⟨⟨y, rfl⟩, key⟩, ?_⟩
  rintro z ⟨⟨y', rfl⟩, hz⟩
  have : ∀ x, φ x y ↔ φ x y' := by
    intro x
    rw [hz x]
    constructor
    · rintro ⟨y'', hy'', h⟩
      exact ((hfE y'' y').2 hy'' x).1 h
    · intro h; exact ⟨y', rfl, h⟩
  exact ((hfE y y').1 this).symm

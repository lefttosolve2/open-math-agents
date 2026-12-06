import OMAStatements.S_mo_274992

theorem OMA.solution : type_of% @OMA.S_mo_274992.main := by
  intro a b f g hf hg
  have h : ∀ x y, f x * g y = f y * g x := by
    intro x y
    rw [hf x, hf y, hg x, hg y]
    ring
  refine ⟨h, ?_⟩
  rintro ⟨z, hz⟩
  refine ⟨f z / g z, fun x => ?_⟩
  have hx := h x z
  field_simp
  exact hx
import OMAStatements.S_mo_482783

open Set

theorem OMA.solution : type_of% @OMA.S_mo_482783.main := by
  intro X
  classical
  constructor
  · rintro ⟨f,hf,h⟩
    let a := f ∅
    have hU : f univ = a := by simpa [a] using h ∅
    refine ⟨⟨a⟩,⟨?_⟩⟩
    have hy (y : X) : y = a := by
      have h₁ := h ({(∅ : Set X),{y}} : Set (Set X))
      have h₂ := h ({(univ : Set X),{y}} : Set (Set X))
      rw [sInter_pair,empty_inter,image_pair,hf] at h₁
      rw [sInter_pair,univ_inter,image_pair,hU,hf] at h₂
      exact h₂.trans h₁.symm
    exact fun x y => (hy x).trans (hy y).symm
  · rintro ⟨⟨x⟩,h⟩
    exact ⟨fun _ => x,fun _ => h.elim _ _,fun _ => rfl⟩

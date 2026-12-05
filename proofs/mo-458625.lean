import OMAStatements.S_mo_458625

open OMA.S_mo_458625

theorem OMA.solution : type_of% @OMA.S_mo_458625.main := by
  intro x y u z K h
  have compose (a b c : Sphere) (v : H) : rot a b v * rot b c 1 = rot a c v := by
    have nz : b.val ≠ 0 := fun e => (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [e] using b.property)
    simp [rot, ← mul_assoc, inv_mul_cancel_right₀ nz]
  constructor
  · rintro ⟨a,b,c,f,g,rfl⟩ v
    rw [f,g,compose]
  · intro product
    obtain ⟨w,align⟩ : ∃ w, rot u z = rot y w := by
      rcases h with h | h
      · exact ⟨z, by rw [Subtype.ext h]⟩
      · exact ⟨⟨-z.val, by simpa using z.property⟩, funext fun v => by simp [rot,h]⟩
    exact ⟨x,y,w,rfl,align,funext fun v => by rw [product,align,compose]⟩

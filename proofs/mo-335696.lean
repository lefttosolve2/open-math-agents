import OMAStatements.S_mo_335696

private theorem projection_pair (a b c r : ℝ) (hb : b ≠ 0)
    (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ)
    (hl₁ : a*x₁+b*y₁=c) (hl₂ : a*x₂+b*y₂=c) (hl₃ : a*x₃+b*y₃=c)
    (hc₁ : x₁^2+y₁^2=r^2) (hc₂ : x₂^2+y₂^2=r^2) (hc₃ : x₃^2+y₃^2=r^2) :
    (x₁=x₂ ∧ y₁=y₂) ∨ (x₁=x₃ ∧ y₁=y₃) ∨ (x₂=x₃ ∧ y₂=y₃) := by
  let Q (x : ℝ) := (a^2+b^2)*x^2 - 2*a*c*x + c^2 - b^2*r^2
  have hQ (x y : ℝ) (hl : a*x+b*y=c) (hc : x^2+y^2=r^2) : Q x = 0 := by
    dsimp [Q]
    linear_combination (a*x + b*y - c) * hl - 2*b*y*hl + b^2*hc
  have hsum (x x' : ℝ) (hx : Q x = 0) (hx' : Q x' = 0) (hne : x ≠ x') :
      (a^2+b^2)*(x+x') = 2*a*c := by
    have hmul : (x-x') * ((a^2+b^2)*(x+x') - 2*a*c) = 0 := by
      dsimp [Q] at hx hx'
      linear_combination hx - hx'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne))
  have hy (x y y' : ℝ) (hl : a*x+b*y=c) (hl' : a*x+b*y'=c) : y=y' := by
    have hm : b*(y-y')=0 := by linear_combination hl - hl'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hb)
  by_cases h₁₂ : x₁=x₂
  · exact Or.inl ⟨h₁₂, hy x₁ y₁ y₂ hl₁ (h₁₂.symm ▸ hl₂)⟩
  by_cases h₁₃ : x₁=x₃
  · exact Or.inr (Or.inl ⟨h₁₃, hy x₁ y₁ y₃ hl₁ (h₁₃.symm ▸ hl₃)⟩)
  have hs₁ := hsum x₁ x₂ (hQ x₁ y₁ hl₁ hc₁) (hQ x₂ y₂ hl₂ hc₂) h₁₂
  have hs₂ := hsum x₁ x₃ (hQ x₁ y₁ hl₁ hc₁) (hQ x₃ y₃ hl₃ hc₃) h₁₃
  have hm : (a^2+b^2)*(x₂-x₃)=0 := by linear_combination hs₁ - hs₂
  have hn : a^2+b^2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb))
  have h₃ : x₂=x₃ := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hn)
  exact Or.inr (Or.inr ⟨h₃, hy x₂ y₂ y₃ hl₂ (h₃.symm ▸ hl₃)⟩)

theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x₁ y₁ x₂ y₂ x₃ y₃ hab hl₁ hl₂ hl₃ hc₁ hc₂ hc₃
  rcases hab with ha | hb
  · have h := projection_pair b a c r ha y₁ x₁ y₂ x₂ y₃ x₃
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    rcases h with h | h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
  · exact projection_pair a b c r hb x₁ y₁ x₂ y₂ x₃ y₃ hl₁ hl₂ hl₃ hc₁ hc₂ hc₃
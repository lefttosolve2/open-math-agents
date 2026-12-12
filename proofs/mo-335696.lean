import OMAStatements.S_mo_335696

theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x₁ y₁ x₂ y₂ x₃ y₃ hab h₁ h₂ h₃ q₁ q₂ q₃
  have ht₂ : (a*y₁-b*x₁)^2 = (a*y₂-b*x₂)^2 := by
    have h := congrArg (fun z : ℝ => (a^2+b^2)*z) (q₁.trans q₂.symm)
    have k := congrArg (fun z : ℝ => z^2) (h₁.trans h₂.symm)
    nlinarith
  have ht₃ : (a*y₁-b*x₁)^2 = (a*y₃-b*x₃)^2 := by
    have h := congrArg (fun z : ℝ => (a^2+b^2)*z) (q₁.trans q₃.symm)
    have k := congrArg (fun z : ℝ => z^2) (h₁.trans h₃.symm)
    nlinarith
  have hs : a^2+b^2 ≠ 0 := by
    rcases hab with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  have heq : ∀ x y x' y' : ℝ, a*x+b*y=c → a*x'+b*y'=c → a*y-b*x=a*y'-b*x' → x=x' ∧ y=y' := by
    intro x y x' y' hx hx' ht
    constructor
    · apply mul_left_cancel₀ hs
      linear_combination a*hx - a*hx' - b*ht
    · apply mul_left_cancel₀ hs
      linear_combination b*hx - b*hx' + a*ht
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp ht₂) with h₂' | h₂'
  · exact Or.inl (heq _ _ _ _ h₁ h₂ h₂')
  · rcases (sq_eq_sq_iff_eq_or_eq_neg.mp ht₃) with h₃' | h₃'
    · exact Or.inr (Or.inl (heq _ _ _ _ h₁ h₃ h₃'))
    · exact Or.inr (Or.inr (heq _ _ _ _ h₂ h₃ (by linarith)))
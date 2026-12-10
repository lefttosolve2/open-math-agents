import OMAStatements.S_mo_335696
import Mathlib

theorem mo335696_key (a b c r x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) (ha : a ≠ 0)
    (l1 : a*x₁+b*y₁=c) (l2 : a*x₂+b*y₂=c) (l3 : a*x₃+b*y₃=c)
    (c1 : x₁^2+y₁^2=r^2) (c2 : x₂^2+y₂^2=r^2) (c3 : x₃^2+y₃^2=r^2) :
    (x₁=x₂ ∧ y₁=y₂) ∨ (x₁=x₃ ∧ y₁=y₃) ∨ (x₂=x₃ ∧ y₂=y₃) := by
  have K : 0 < a^2+b^2 := by
    have := pow_pos (abs_pos.2 ha) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg b]
  have hx : ∀ x y x' y' : ℝ, a*x+b*y=c → a*x'+b*y'=c → y = y' → x = x' := by
    intro x y x' y' h h' e
    subst e
    apply mul_left_cancel₀ ha
    linarith
  have f1 : (a^2+b^2)*y₁^2 - 2*b*c*y₁ + c^2 - a^2*r^2 = 0 := by
    linear_combination a^2 * c1 - (c - b*y₁ + a*x₁) * l1
  have f2 : (a^2+b^2)*y₂^2 - 2*b*c*y₂ + c^2 - a^2*r^2 = 0 := by
    linear_combination a^2 * c2 - (c - b*y₂ + a*x₂) * l2
  have f3 : (a^2+b^2)*y₃^2 - 2*b*c*y₃ + c^2 - a^2*r^2 = 0 := by
    linear_combination a^2 * c3 - (c - b*y₃ + a*x₃) * l3
  by_cases h12 : y₁ = y₂
  · exact Or.inl ⟨hx _ _ _ _ l1 l2 h12, h12⟩
  by_cases h13 : y₁ = y₃
  · exact Or.inr (Or.inl ⟨hx _ _ _ _ l1 l3 h13, h13⟩)
  by_cases h23 : y₂ = y₃
  · exact Or.inr (Or.inr ⟨hx _ _ _ _ l2 l3 h23, h23⟩)
  exfalso
  have g12 : (a^2+b^2)*(y₁+y₂) - 2*b*c = 0 := by
    have : (y₁ - y₂) * ((a^2+b^2)*(y₁+y₂) - 2*b*c) = 0 := by linear_combination f1 - f2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h12
    · exact h
  have g13 : (a^2+b^2)*(y₁+y₃) - 2*b*c = 0 := by
    have : (y₁ - y₃) * ((a^2+b^2)*(y₁+y₃) - 2*b*c) = 0 := by linear_combination f1 - f3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h13
    · exact h
  have : (a^2+b^2)*(y₂-y₃) = 0 := by linear_combination g12 - g13
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact h23 (sub_eq_zero.1 h)

theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x₁ y₁ x₂ y₂ x₃ y₃ hab l1 l2 l3 c1 c2 c3
  rcases hab with ha | hb
  · exact mo335696_key a b c r x₁ y₁ x₂ y₂ x₃ y₃ ha l1 l2 l3 c1 c2 c3
  · have := mo335696_key b a c r y₁ x₁ y₂ x₂ y₃ x₃ hb (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)

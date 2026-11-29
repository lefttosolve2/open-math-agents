import OMAStatements.S_mo_335696
import Mathlib

/-!
With `w = -b x + a y` one has `(a² + b²)(x² + y²) = (a x + b y)² + w²`, so the three points have
the same `w²`; two of them then have the same `w`, and `(a x + b y, w)` determines `(x, y)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x₁ y₁ x₂ y₂ x₃ y₃ hab h1 h2 h3 c1 c2 c3
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have : 0 < a ^ 2 := by positivity
      nlinarith [sq_nonneg b]
    · have : 0 < b ^ 2 := by positivity
      nlinarith [sq_nonneg a]
  have hw : ∀ x y : ℝ, a * x + b * y = c → x ^ 2 + y ^ 2 = r ^ 2 →
      (-b * x + a * y) ^ 2 = (a ^ 2 + b ^ 2) * r ^ 2 - c ^ 2 := by
    intro x y h h'
    rw [← h, ← h']
    ring
  have heq : ∀ x y x' y' : ℝ, a * x + b * y = c → a * x' + b * y' = c →
      -b * x + a * y = -b * x' + a * y' → x = x' ∧ y = y' := by
    intro x y x' y' h h' hw'
    have hx : (a ^ 2 + b ^ 2) * (x - x') = 0 := by
      linear_combination a * h - a * h' - b * hw'
    have hy : (a ^ 2 + b ^ 2) * (y - y') = 0 := by
      linear_combination b * h - b * h' + a * hw'
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hpos.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hpos.ne')⟩
  have k1 := hw x₁ y₁ h1 c1
  have k2 := hw x₂ y₂ h2 c2
  have k3 := hw x₃ y₃ h3 c3
  by_cases h12 : -b * x₁ + a * y₁ = -b * x₂ + a * y₂
  · exact Or.inl (heq _ _ _ _ h1 h2 h12)
  · by_cases h13 : -b * x₁ + a * y₁ = -b * x₃ + a * y₃
    · exact Or.inr (Or.inl (heq _ _ _ _ h1 h3 h13))
    · have e12 : (-b * x₁ + a * y₁ - (-b * x₂ + a * y₂)) *
          (-b * x₁ + a * y₁ + (-b * x₂ + a * y₂)) = 0 := by
        linear_combination k1 - k2
      have e13 : (-b * x₁ + a * y₁ - (-b * x₃ + a * y₃)) *
          (-b * x₁ + a * y₁ + (-b * x₃ + a * y₃)) = 0 := by
        linear_combination k1 - k3
      have s12 := (mul_eq_zero.mp e12).resolve_left (sub_ne_zero.mpr h12)
      have s13 := (mul_eq_zero.mp e13).resolve_left (sub_ne_zero.mpr h13)
      exact Or.inr (Or.inr (heq _ _ _ _ h2 h3 (by linarith)))

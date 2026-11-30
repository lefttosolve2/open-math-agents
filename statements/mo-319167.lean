import Mathlib

/-! The strict tower from MathOverflow 319167. For negative bases we use
ordinary real rational powers in lowest terms with odd denominator, requiring
every term to be real. At zero we use 0^0 = 1 and positive powers equal zero.
Source: https://mathoverflow.net/questions/319167
Contributed by @ihor-sokoliuk. -/

namespace OMA.S_mo_319167

/-- A termwise real power. On negative bases the odd-root rule is encoded
by an odd denominator d and the uniquely determined equation y^d = x^m. -/
def realPower (x r y : ℝ) : Prop :=
  (0 < x ∧ y = x ^ r) ∨
  (x = 0 ∧ ((r = 0 ∧ y = 1) ∨ (0 < r ∧ y = 0))) ∨
  (x < 0 ∧ ∃ (m : ℤ) (d : ℕ), Odd d ∧ r = (m : ℝ) / (d : ℝ) ∧ y ^ d = x ^ m)

/-- Roots of nonempty finite generalized polynomials with distinct exponents. -/
def generalizedRoots (F : Set ℝ) : Set ℝ :=
  {x | ∃ (n : ℕ) (a r y : Fin (n+1) → ℝ), Function.Injective r ∧
    (∀ i, a i ∈ F ∧ a i ≠ 0 ∧ r i ∈ F ∧ realPower x (r i) (y i)) ∧
    ∑ i, a i * y i = 0}

def tower : ℕ → Set ℝ
  | 0 => Set.range ((↑) : ℚ → ℝ)
  | n+1 => generalizedRoots (tower n)

theorem main :
    ∀ n : ℕ, tower n ⊂ tower (n+1) := by
  sorry

end OMA.S_mo_319167

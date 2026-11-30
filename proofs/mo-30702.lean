import OMAStatements.S_mo_30702
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Problem: Unprovability of the Steiner-Lehmus theorem (MathOverflow 30702)
-- Credit: @yhay81
-- (t_A^2 - t_C^2) (a+b)^2 (b+c)^2 / b = (a+b+c) (c-a) (a c^2 + (a^2+3ab+b^2) c + b^2 (a+b)),
-- and the factors a+b+c, the cubic and b, (a+b)^2 (b+c)^2 are positive.

namespace OMA.P30702

theorem sol :
    ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      ((b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
          (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0) ∧
        (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2) → a = c) := by
  intro a b c ha hb hc
  have hbc : b + c ≠ 0 := by positivity
  have hab : a + b ≠ 0 := by positivity
  have key : b * c * (1 - (a / (b + c)) ^ 2) - a * b * (1 - (c / (a + b)) ^ 2)
      = b * (a + b + c) / ((a + b) ^ 2 * (b + c) ^ 2) *
        ((c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b))) := by
    field_simp
    ring
  have hpos : 0 < b * (a + b + c) / ((a + b) ^ 2 * (b + c) ^ 2) := by positivity
  have hcub : 0 < a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b) := by
    positivity
  have iff1 : (b * c * (1 - (a / (b + c)) ^ 2) = a * b * (1 - (c / (a + b)) ^ 2)) ↔
      (c - a) * (a * c ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * c + b ^ 2 * (a + b)) = 0 := by
    rw [← sub_eq_zero, key, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h hpos.ne'
      · exact h
    · intro h; exact Or.inr h
  refine ⟨iff1, fun h => ?_⟩
  have h2 := iff1.1 h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact absurd h3 hcub.ne'

end OMA.P30702

theorem OMA.solution : type_of% @OMA.S_mo_30702.main := OMA.P30702.sol

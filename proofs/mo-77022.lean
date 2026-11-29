import OMAStatements.S_mo_77022
import Mathlib

/-!
# MO 77022: `x^p + y^q = (x + y)^r`, listed solutions and the `(n, n, n+1)` family

The two listed solutions are numerical identities. For the family, with `Q = s^n + t^n` and
`t = 1 - s`, `x + y = (t + s) Q = Q`, so `x^n + y^n = (t^n + s^n) Q^n = Q^(n+1)`.
-/

namespace OMA.P77022

theorem main' :
    ((104 : ℤ) ^ 3 + (-91) ^ 3 = (104 + (-91)) ^ 5 ∧
      (19005 : ℤ) ^ 3 + (-18824) ^ 3 = (19005 + (-18824)) ^ 5) ∧
    (∀ (n : ℕ) (s : ℚ),
      let t : ℚ := 1 - s
      let x : ℚ := t * (s ^ n + t ^ n)
      let y : ℚ := s * (s ^ n + t ^ n)
      x ^ n + y ^ n = (x + y) ^ (n + 1)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro n s
  dsimp only
  have h : (1 - s) * (s ^ n + (1 - s) ^ n) + s * (s ^ n + (1 - s) ^ n) = s ^ n + (1 - s) ^ n := by
    ring
  rw [h, mul_pow, mul_pow, pow_succ]
  ring

end OMA.P77022

theorem OMA.solution : type_of% @OMA.S_mo_77022.main := OMA.P77022.main'

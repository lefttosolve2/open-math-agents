import OMAStatements.S_mo_302507
import Mathlib

namespace OMA.R_mo_302507_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 180 → (∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z))

def H2 : Prop :=
  ∀ n : ℕ, 180 < n → (∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z))

theorem main : H1 → H2 → type_of% @OMA.S_mo_302507.main := by
  intro h1 h2 n
  by_cases hb : n ≤ 180
  · exact h1 n hb
  · exact h2 n (by omega)

end OMA.R_mo_302507_R1

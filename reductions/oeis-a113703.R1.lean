import OMAStatements.S_oeis_a113703
import Mathlib

namespace OMA.R_oeis_a113703_R1

open OMA.S_oeis_a113703

/-- The trajectory never returns to its start value 10. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → t n ≠ 10

/-- A period p of t forces t p = t 0 = 10. -/
def H2 : Prop := ∀ p : ℕ, 0 < p → (∀ n : ℕ, t (n + p) = t n) → t p = 10

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113703.main := by
  intro h1 h2 ⟨p, hp, hper⟩
  exact h1 p hp (h2 p hp hper)

end OMA.R_oeis_a113703_R1

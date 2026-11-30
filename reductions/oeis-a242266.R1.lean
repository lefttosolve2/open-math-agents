import OMAStatements.S_oeis_a242266
import Mathlib

/-!
Reduction of oeis-a242266: split Sun's two order-of-sum conjectures.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a242266_R1

open OMA.S_oeis_a242266

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k, 1 ≤ k ∧ S k < p ∧ orderOf (S k : ZMod p) = p - 1

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k, 1 ≤ k ∧ k ≤ n ∧
    orderOf (T k : ZMod (prime n)) = prime n - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242266.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a242266_R1

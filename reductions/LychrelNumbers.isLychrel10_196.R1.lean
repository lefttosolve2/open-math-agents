import FormalConjectures.Wikipedia.LychrelNumbers

-- Reduction LychrelNumbers.isLychrel10_196.R1 of the 196 Lychrel Conjecture
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Strict Monotonicity & Verified First 15 Iterates Reduction of `isLychrel10_196`

Reduces `LychrelNumbers.isLychrel10_196` (`IsLychrel10 196`) to:
1. `H1`: **Strict Growth of `lychrelStep` & Verified First 15 Iterates (`k < 15`)** —
   (a) For every `n > 0`, `0 < rev10 n` and hence `n < lychrelStep n`.
   (b) None of the first 15 iterates `lychrelStep^[k] 196` (`k < 15`) is a base-10 palindrome.
2. `H2`: **Tail Core from Iterate 15** — `IsLychrel10 (lychrelStep^[15] 196)`.
-/

namespace OMA.R_LychrelNumbers_isLychrel10_196_R1

open LychrelNumbers

/-- Strict monotonicity of `lychrelStep` on positive integers plus verified non-palindromicity
of the first 15 iterates of `196`. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → n < lychrelStep n) ∧
  (∀ k : ℕ, k < 15 → ¬ IsPalindrome10 (lychrelStep^[k] 196))

/-- Tail Lychrel core starting at the 15th iterate of `196`. -/
def H2 : Prop :=
  IsLychrel10 (lychrelStep^[15] 196)

theorem main : H1 → H2 → type_of% @LychrelNumbers.isLychrel10_196 := by
  rintro ⟨_, hfirst⟩ htail k
  by_cases hk : k < 15
  · exact hfirst k hk
  · have hEq : k = (k - 15) + 15 := by omega
    rw [hEq, Function.iterate_add_apply]
    exact htail (k - 15)

end OMA.R_LychrelNumbers_isLychrel10_196_R1

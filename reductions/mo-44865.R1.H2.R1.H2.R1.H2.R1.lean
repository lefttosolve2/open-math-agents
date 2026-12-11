import OMAReductions.R_mo_44865_R1_H2_R1_H2_R1
import Mathlib

/-!
# mo-44865.R1.H2.R1.H2.R1.H2: split the deficit-at-least-three case

Same setting as `R1.H2.R1`: `a` is the last integer below `n` attaining the maximal divisor count
`M = d a` of the integers below `n`, and `d n + 3 ≤ M`. We split three ways:
* `H1`: deficit exactly three. When `M` is even, `d n` is odd, so `n` is a perfect square; when `M`
  is odd, `a` is a perfect square.
* `H2`: deficit at least four and `4 ∤ M`. Then `a` has at most one prime with an odd exponent. Such
  numbers are not divisor-count records beyond small exceptions, whatever the deficit.
* `H3`: deficit at least four and `4 ∣ M` (the residual case).
-/

namespace OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1

open OMA.S_mo_44865

/-- Deficit three: `d n + 3 = d a`. -/
def H1 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 3 = d a → n ^ d n < a ^ d a

/-- Deficit at least four, and `d a` not divisible by four. -/
def H2 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 4 ≤ d a → ¬ 4 ∣ d a → n ^ d n < a ^ d a

/-- Deficit at least four, and `d a` divisible by four. -/
def H3 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 4 ≤ d a → 4 ∣ d a → n ^ d n < a ^ d a

theorem main : H1 → H2 → H3 → OMA.R_mo_44865_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 a n ha han hcount hlast hdef
  rcases Nat.lt_or_ge (d n + 3) (d a) with h | h
  · by_cases h4 : 4 ∣ d a
    · exact h3 a n ha han hcount hlast (by omega) h4
    · exact h2 a n ha han hcount hlast (by omega) h4
  · exact h1 a n ha han hcount hlast (by omega)

end OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1

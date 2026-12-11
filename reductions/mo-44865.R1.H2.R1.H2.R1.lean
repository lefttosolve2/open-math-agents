import OMAReductions.R_mo_44865_R1_H2_R1
import Mathlib

/-!
# mo-44865.R1.H2.R1.H2: split the deficit-at-least-two case once more

Same setting as `R1.H2.R1`: `a` is the last integer below `n` attaining the maximal divisor count
`M = d a` of the integers below `n`, and `d n + 2 ≤ M`. We split on the deficit `M - d n`:
* `H1`: deficit exactly two. A 2-adic argument shows that either `n` or `a` has at most one prime
  with an odd exponent (`d n ≡ 2 (mod 4)` when `4 ∣ M`, otherwise `M ≢ 0 (mod 4)`), and such
  numbers are far from divisor-count records.
* `H2`: deficit at least three.
-/

namespace OMA.R_mo_44865_R1_H2_R1_H2_R1

open OMA.S_mo_44865

/-- Deficit two: `d n + 2 = d a`. -/
def H1 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 2 = d a → n ^ d n < a ^ d a

/-- Deficit at least three: `d n + 3 ≤ d a`. -/
def H2 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 3 ≤ d a → n ^ d n < a ^ d a

theorem main : H1 → H2 → OMA.R_mo_44865_R1_H2_R1.H2 := by
  intro h1 h2 a n ha han hcount hlast hdef
  rcases Nat.lt_or_ge (d n + 2) (d a) with h | h
  · exact h2 a n ha han hcount hlast (by omega)
  · exact h1 a n ha han hcount hlast (by omega)

end OMA.R_mo_44865_R1_H2_R1_H2_R1

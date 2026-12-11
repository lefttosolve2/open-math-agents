import OMAReductions.R_mo_44865_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# mo-44865.R1.H2.R1.H2.R1.H2.R1.H3: split the residual case by the parity of `d n`

Setting: `a` is the last maximiser of `d` below `n`, `M = d a`, `d n + 4 ≤ M` and `4 ∣ M`.
* `H1`: `d n` odd, so `n` is a perfect square and the deficit `M - d n` is odd. A square has a smaller
  integer with proportionally more divisors (ratio at least `1 + 1/m` with `2^(m+1) ≤ n`), while
  `n ≤ 2a` and `n^(d n) ≥ a^M` force `a^(M - d n) ≤ 2^(d n)`. Together these bound every deficit.
* `H2`: `d n` even (the deficit is even and `4 ∣ M`).
-/

namespace OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1

open OMA.S_mo_44865

/-- `d n` odd. -/
def H1 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 4 ≤ d a → 4 ∣ d a → Odd (d n) → n ^ d n < a ^ d a

/-- `d n` even. -/
def H2 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 4 ≤ d a → 4 ∣ d a → Even (d n) → n ^ d n < a ^ d a

theorem main : H1 → H2 → OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 a n ha han hcount hlast hdef h4
  rcases Nat.even_or_odd (d n) with h | h
  · exact h2 a n ha han hcount hlast hdef h4 h
  · exact h1 a n ha han hcount hlast hdef h4 h

end OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1

import OMAReductions.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# mo-44865.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2: split even `d n` by `d n mod 4`

Setting: `a` is the last maximiser of `d` below `n`, `M = d a`, `d n + 4 ≤ M`, `4 ∣ M` and `d n` even.
* `H1`: `d n ≡ 2 mod 4`, i.e. `n` has exactly one prime with an odd exponent, and `n` is not one of the
  four exceptional values. A ratio witness (`j < n` with `(m+1) d n < m d j` and `2^(m+1) ≤ n`)
  combined with `a^(M - d n) ≤ 2^(d n)` bounds every deficit.
* `H2`: `4 ∣ d n`.
* `H3`: the exceptions `n ∈ {25200, 35280, 39600, 100800}`, where no smaller integer has
  proportionally more divisors.
-/

namespace OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open OMA.S_mo_44865

/-- `d n ≡ 2 mod 4`, `n` not exceptional. -/
def H1 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 4 ≤ d a → 4 ∣ d a → d n % 4 = 2 →
    n ≠ 25200 → n ≠ 35280 → n ≠ 39600 → n ≠ 100800 → n ^ d n < a ^ d a

/-- `4 ∣ d n`. -/
def H2 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 4 ≤ d a → 4 ∣ d a → 4 ∣ d n → n ^ d n < a ^ d a

/-- The four exceptional values of `n`. -/
def H3 : Prop :=
  ∀ a n : ℕ, 0 < a → a < n →
    (∀ j, 0 < j → j < n → d j ≤ d a) → (∀ j, 0 < j → j < n → d j = d a → j ≤ a) →
    d n + 4 ≤ d a → 4 ∣ d a → (n = 25200 ∨ n = 35280 ∨ n = 39600 ∨ n = 100800) → n ^ d n < a ^ d a

theorem main : H1 → H2 → H3 → OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 a n ha han hcount hlast hdef h4 hev
  by_cases h4n : 4 ∣ d n
  · exact h2 a n ha han hcount hlast hdef h4 h4n
  by_cases hx : n = 25200 ∨ n = 35280 ∨ n = 39600 ∨ n = 100800
  · exact h3 a n ha han hcount hlast hdef h4 hx
  push Not at hx
  obtain ⟨k, hk⟩ := hev
  exact h1 a n ha han hcount hlast hdef h4 (by omega) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

end OMA.R_mo_44865_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

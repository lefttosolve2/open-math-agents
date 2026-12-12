import OMAReductions.R_oeis_a365368_R1_H1_R1
import Mathlib

/-!
# A365368, step `oeis-a365368.R1.H1.R1.H4`: split by stopping time modulo `3^8`
Write `n = 3^s q + r` with `s = 8`. For the map `g(c) = round(5 c / 3)` one has
`g(y + 3^s t) = g(y) + 5 * 3^{s-1} t`, so for `j` small enough, `3` divides `g^j(n)`
exactly when it divides `g^j(r)`. Then `orb n (j+1)` is an integer above `n`, since
`orb n (j+1) = (5/3) * g^j(n)`.

* `H1`: the 65 lifts modulo `6561` of the class `13` with some
  `g^j(r)` divisible by `3` for `j < 8`;
* `H2`: the remaining 16 lifts (the open core).
-/
-- Credit: @EtienneLefranc

namespace OMA.R_oeis_a365368_R1_H1_R1_H4_R1

open OMA.S_oeis_a365368

/-- Lifts with a uniform settlement at modulus 6561. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 81 = 13 →
    n % 6561 ∈ ({94, 175, 256, 337, 418, 499, 580, 661,
      742, 823, 904, 985, 1066, 1147, 1228, 1390,
      1633, 1714, 1795, 1876, 2038, 2119, 2200, 2281,
      2362, 2443, 2524, 2605, 2767, 2848, 2929, 3091,
      3172, 3253, 3334, 3415, 3577, 3739, 3820, 3901,
      3982, 4063, 4144, 4306, 4468, 4549, 4630, 4711,
      4792, 4954, 5035, 5116, 5278, 5359, 5440, 5521,
      5602, 5683, 5764, 5845, 6007, 6088, 6169, 6250,
      6493} : Finset ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 81 = 13 →
    n % 6561 ∉ ({94, 175, 256, 337, 418, 499, 580, 661,
      742, 823, 904, 985, 1066, 1147, 1228, 1390,
      1633, 1714, 1795, 1876, 2038, 2119, 2200, 2281,
      2362, 2443, 2524, 2605, 2767, 2848, 2929, 3091,
      3172, 3253, 3334, 3415, 3577, 3739, 3820, 3901,
      3982, 4063, 4144, 4306, 4468, 4549, 4630, 4711,
      4792, 4954, 5035, 5116, 5278, 5359, 5440, 5521,
      5602, 5683, 5764, 5845, 6007, 6088, 6169, 6250,
      6493} : Finset ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m

set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a365368_R1_H1_R1.H4 := by
  intro h1' h2'
  intro n hn h81
  by_cases c : n % 6561 ∈ ({94, 175, 256, 337, 418, 499, 580, 661,
      742, 823, 904, 985, 1066, 1147, 1228, 1390,
      1633, 1714, 1795, 1876, 2038, 2119, 2200, 2281,
      2362, 2443, 2524, 2605, 2767, 2848, 2929, 3091,
      3172, 3253, 3334, 3415, 3577, 3739, 3820, 3901,
      3982, 4063, 4144, 4306, 4468, 4549, 4630, 4711,
      4792, 4954, 5035, 5116, 5278, 5359, 5440, 5521,
      5602, 5683, 5764, 5845, 6007, 6088, 6169, 6250,
      6493} : Finset ℕ)
  · exact h1' n hn h81 c
  · exact h2' n hn h81 c

end OMA.R_oeis_a365368_R1_H1_R1_H4_R1

import OMAReductions.R_oeis_a002385_R2

-- Reduction oeis-a002385.R2.H1.R1 of step oeis-a002385.R2.H1
-- Credit: @PetrouilFan

/-!
Equal-length case of A002385: what is left is a prime-counting bound.

The parent hypothesis `H1` says: for a palindromic prime `p` whose index
`q = pi p` is a palindromic prime of the same decimal length `d <= 13`, get a
contradiction.  Since `p < 10^d` and `d` digits for `q` means `q >= 10^(d-1)`,
any bound `pi (10^d) < 10^(d-1)` closes that case at once.  This reduction
isolates exactly that bound:

* `H1`: `pi (10^d) < 10^(d-1)` for `5 <= d <= 13` (a pure prime-counting
  statement, independent of palindromes),
* `H2`: the parent hypothesis in the finite range `d <= 5`.

`H2` is a finite check (`p < 10^5`).  For `H1`, `d >= 9` follows from
Chebyshev's `theta` bound by summing it over the intervals `[10^(i+1), 10^i]`,
while `d = 5` and `d = 7` are concrete computations of `pi (10^d)`.
-/

namespace OMA.R_oeis_a002385_R2_H1_R1

open OMA.S_oeis_a002385

/-- Prime-counting bound: `pi (10^d) < 10^(d-1)` for `5 <= d <= 13`. -/
def H1 : Prop := ∀ d : ℕ, 5 ≤ d → d ≤ 13 → Nat.primeCounting (10 ^ d) < 10 ^ (d - 1)

/-- The parent hypothesis in the finite range `d <= 5`. -/
def H2 : Prop := ∀ p : ℕ, 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
  (Nat.digits 10 p).length = (Nat.digits 10 p.primeCounting).length →
  (Nat.digits 10 p).length ≤ 13 →
  (Nat.digits 10 p).length ≤ 5 → False

theorem main : H1 → H2 → OMA.R_oeis_a002385_R2.H1 := by
  intro h1 h2 p hp100 hpp hpq heq hd13
  by_cases h5 : (Nat.digits 10 p).length ≤ 5
  · exact h2 p hp100 hpp hpq heq hd13 h5
  · have h6 : 6 ≤ (Nat.digits 10 p).length := by omega
    have hlt := h1 (Nat.digits 10 p).length (by omega) hd13
    have hp_lt : p < 10 ^ (Nat.digits 10 p).length :=
      Nat.lt_base_pow_length_digits (b := 10) (m := p) (by norm_num)
    have hmono : Nat.primeCounting p ≤ Nat.primeCounting (10 ^ (Nat.digits 10 p).length) :=
      Nat.monotone_primeCounting (le_of_lt hp_lt)
    have hq_ge : 10 ^ ((Nat.digits 10 p).length - 1) ≤ Nat.primeCounting p := by
      have hd1 : (Nat.digits 10 p).length - 1 < (Nat.digits 10 p.primeCounting).length := by omega
      exact (Nat.lt_digits_length_iff (b := 10) (k := (Nat.digits 10 p).length - 1)
        (by norm_num) (Nat.primeCounting p)).mp hd1
    omega

end OMA.R_oeis_a002385_R2_H1_R1

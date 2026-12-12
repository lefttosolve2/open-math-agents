import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1
import Mathlib

/-!
# A087707, step `oeis-a087707.R1.H2.R1.H2.R1.H4`: split by stopping time modulo `3^10`
Write `n = 3^s q + r` with `s = 10`. For `j < s` the iterate `g^j(n)` is divisible by `3`
exactly when `g^j(r)` is, where `g(k) = (5 k + 2) / 3`, as in
reductions/oeis-a087707.R1.H2.R1.H2.R1.lean. The parent already settled every lift in
which some `g^j` with `j < 9` is divisible by `3`. Among the remaining lifts,
40 have `g^9(r)` divisible by `3` (so `f^[10] n` is an integer above `n`);
the rest are the open core. Parent filters (`n % 729` in the step's eight residues,
`n % 9 = 8`, and the first nine `g`-iterates at `n % 19683` not divisible by `3`)
are kept.

* `H1`: the 40 lifts modulo `59049` with a uniform settlement at step 9;
* `H2`: the remaining lifts (the open core).
-/
-- Credit: @EtienneLefranc

namespace OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H4_R1

open OMA.S_oeis_a087707

/-- Lifts with a uniform settlement at modulus 59049. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({557, 593, 632, 647, 704, 713, 719, 728} : Finset ℕ) → n % 9 = 8 →
    (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
    n % 59049 ∈ ({1376, 4238, 4931, 5696, 6389, 6479, 7937, 11492,
      12950, 15866, 17324, 21869, 22427, 23327, 23885, 26234,
      27692, 28430, 29888, 32795, 32804, 34253, 34262, 37169,
      38627, 39365, 40823, 43730, 45188, 45791, 47249, 48032,
      49490, 52352, 53810, 54593, 56051, 56726, 58184, 58967} : Finset ℕ) →
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ)

/-- The remaining lifts. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    n % 729 ∈ ({557, 593, 632, 647, 704, 713, 719, 728} : Finset ℕ) → n % 9 = 8 →
    (∀ j < 9, (fun k : ℕ => (5 * k + 2) / 3)^[j] (n % 19683) % 3 ≠ 0) →
    n % 59049 ∉ ({1376, 4238, 4931, 5696, 6389, 6479, 7937, 11492,
      12950, 15866, 17324, 21869, 22427, 23327, 23885, 26234,
      27692, 28430, 29888, 32795, 32804, 34253, 34262, 37169,
      38627, 39365, 40823, 43730, 45188, 45791, 47249, 48032,
      49490, 52352, 53810, 54593, 56051, 56726, 58184, 58967} : Finset ℕ) →
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a087707_R1_H2_R1_H2_R1.H4 := by
  intro h1' h2'
  intro n hn h729 h9 hper
  by_cases c : n % 59049 ∈ ({1376, 4238, 4931, 5696, 6389, 6479, 7937, 11492,
      12950, 15866, 17324, 21869, 22427, 23327, 23885, 26234,
      27692, 28430, 29888, 32795, 32804, 34253, 34262, 37169,
      38627, 39365, 40823, 43730, 45188, 45791, 47249, 48032,
      49490, 52352, 53810, 54593, 56051, 56726, 58184, 58967} : Finset ℕ)
  · exact h1' n hn h729 h9 hper c
  · exact h2' n hn h729 h9 hper c

end OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H4_R1

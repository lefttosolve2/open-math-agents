import OMAReductions.R_oeis_a380609_R1
import Mathlib

/-! The trajectory of `2`: `2 → 5 → 11 → 23 → 47 → 19 → 13 → 3`, since `2 p + 1` is
`5, 11, 23, 47` (primes), then `95 = 5 · 19`, `39 = 3 · 13`, `27 = 3 ^ 3`. -/

namespace A380609H1

open OMA.S_oeis_a380609

theorem gpf_prime (p : ℕ) (hp : p.Prime) : gpf p = p := by
  simp [gpf, hp.primeFactors]

theorem gpf_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) : gpf (p * q) = q := by
  rw [gpf, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  simp [hpq]

end A380609H1

theorem OMA.solution : OMA.R_oeis_a380609_R1.H1 := by
  refine ⟨7, ?_⟩
  have h1 : OMA.S_oeis_a380609.f 2 = 5 := by
    rw [OMA.S_oeis_a380609.f]; exact A380609H1.gpf_prime 5 (by norm_num)
  have h2 : OMA.S_oeis_a380609.f 5 = 11 := by
    rw [OMA.S_oeis_a380609.f]; exact A380609H1.gpf_prime 11 (by norm_num)
  have h3 : OMA.S_oeis_a380609.f 11 = 23 := by
    rw [OMA.S_oeis_a380609.f]; exact A380609H1.gpf_prime 23 (by norm_num)
  have h4 : OMA.S_oeis_a380609.f 23 = 47 := by
    rw [OMA.S_oeis_a380609.f]; exact A380609H1.gpf_prime 47 (by norm_num)
  have h5 : OMA.S_oeis_a380609.f 47 = 19 := by
    rw [OMA.S_oeis_a380609.f, show 2 * 47 + 1 = 5 * 19 by norm_num]
    exact A380609H1.gpf_mul 5 19 (by norm_num) (by norm_num) (by norm_num)
  have h6 : OMA.S_oeis_a380609.f 19 = 13 := by
    rw [OMA.S_oeis_a380609.f, show 2 * 19 + 1 = 3 * 13 by norm_num]
    exact A380609H1.gpf_mul 3 13 (by norm_num) (by norm_num) (by norm_num)
  have h7 : OMA.S_oeis_a380609.f 13 = 3 := by
    rw [OMA.S_oeis_a380609.f, show 2 * 13 + 1 = 3 ^ 3 by norm_num, OMA.S_oeis_a380609.gpf,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    simp
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3, h4, h5, h6, h7]

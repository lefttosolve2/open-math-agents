import Mathlib

/-!
# Rearranging a spherical-harmonics expansion into cosine and sine terms
Source: https://mathoverflow.net/questions/212523

The asker checks equation (3) of Meleard-Pott-Bouvrais-Ipsen against equation (2): the sum
`sum_{n >= 2, |m| <= n} U_n^m Y_n^m` with `Y_n^m = P_n^m(cos theta) e^{i m phi}` and
`U_n^m = (a_n^m - i b_n^m) / 2`, and cannot reproduce the real form
`sum a_n^0 P_n^0 + sum_{0<m<=n} (a_n^m cos(m phi) + b_n^m sin(m phi)) P_n^m`.

Here `P n m` stands for the real number `P_n^m(cos theta)` at the fixed polar angle.  The
hypotheses are exactly the conventions of the paper and the conjugation relation the asker
derives from eq (4): `P_n^{-m} = P_n^m` (the real, even-in-`m` normalisation giving
`Y_n^{-m} = conj Y_n^m`), `U_n^{-m} = conj U_n^m` (reality of the field), `U_n^m = (a - i b)/2`
for `m >= 1`, and `U_n^0 = a_n^0`.  The claim is that, with these, the rearrangement of the paper
holds, for every `phi` and every cutoff `nmax`.
-/

namespace OMA.S_mo_212523

open Complex

theorem main : ∀ (nmax : ℕ) (U : ℕ → ℤ → ℂ) (P : ℕ → ℤ → ℝ) (a b : ℕ → ℤ → ℝ),
    (∀ n m, P n (-m) = P n m) →
    (∀ n m, U n (-m) = (starRingEnd ℂ) (U n m)) →
    (∀ n (m : ℤ), 1 ≤ m → U n m = ((a n m : ℂ) - Complex.I * (b n m : ℂ)) / 2) →
    (∀ n, U n 0 = (a n 0 : ℂ)) → ∀ φ : ℝ,
    (∑ n ∈ Finset.Icc 2 nmax, ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        U n m * (P n m : ℂ) * Complex.exp (((m : ℝ) * φ : ℝ) * Complex.I))
      = ∑ n ∈ Finset.Icc 2 nmax,
          ((a n 0 * P n 0 : ℝ) + ∑ m ∈ Finset.Icc (1 : ℤ) n,
            (a n m * Real.cos ((m : ℝ) * φ) + b n m * Real.sin ((m : ℝ) * φ)) * P n m) := by
  sorry

end OMA.S_mo_212523

import Mathlib

open scoped BigOperators ArithmeticFunction.Moebius

/-!
# Exact decomposition of the Möbius-weighted GCD form

Source: https://arxiv.org/abs/2611.00525, Lemma 2.1, equation (5),
Ahmadreza Azimifard.

The quadratic form with kernel given by the square of the greatest common
divisor decomposes into a sum of squared Möbius sums. The second Jordan
totient is the Dirichlet convolution of the square function with Möbius.
-/

namespace OMA.S_arxiv_2611_00525

noncomputable def jordanTwo : ArithmeticFunction ℤ :=
  (ArithmeticFunction.pow 2 : ArithmeticFunction ℤ) * μ

noncomputable def gcdForm (N : ℕ) : ℚ :=
  ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
    (μ m : ℚ) / m * ((μ n : ℚ) / n) * (m.gcd n : ℚ)^2

theorem main : ∀ N : ℕ, 0 < N →
    gcdForm N = ∑ d ∈ Finset.Icc 1 N, (jordanTwo d : ℚ) / (d : ℚ)^2 *
      (∑ k ∈ Finset.Icc 1 (N / d), (μ (d*k) : ℚ) / k)^2 := by
  sorry

end OMA.S_arxiv_2611_00525
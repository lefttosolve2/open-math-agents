import Mathlib

/-!
# The reduced affine chart of the integer relation scheme

CryptoZiddy, Integers as polynomials in infinite variables.
https://mathoverflow.net/questions/473454

On the chart where the degree-one variable evaluating to one is invertible,
write the remaining coordinates as variables indexed by primes. The homogeneous
signed relations become the signed relations in these affine coordinates.
Conversely each signed affine relation can be homogenized without changing
its coefficients, by padding each monomial with powers of the first variable.
The answer identifies this chart as a single reduced complex point.
-/

namespace OMA.S_mo_473454

abbrev PrimeIndex := {p : ℕ // p.Prime}
abbrev CoordinateRing := MvPolynomial PrimeIndex ℂ

noncomputable def atPrimes : CoordinateRing →+* ℂ :=
  MvPolynomial.eval fun p => (p.val : ℂ)

noncomputable def chartIdeal : Ideal CoordinateRing :=
  Ideal.span {f | atPrimes f = 0 ∧
    ∀ m, MvPolynomial.coeff m f = -1 ∨ MvPolynomial.coeff m f = 0 ∨
      MvPolynomial.coeff m f = 1}

theorem main : chartIdeal = RingHom.ker atPrimes := by
  sorry

end OMA.S_mo_473454

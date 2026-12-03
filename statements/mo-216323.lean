import Mathlib

/-!
# Functional equation or analytic continuation of certain approximations to zeta^z(s)

Source: https://mathoverflow.net/questions/216323
Credit: @pankajarm

What is stated:
For every complex number z and every integer N >= 1, the Estermann-Dahlquist factorization of
F_z(s) = sum_{n=1}^infty |mu(n)| z^{omega(n)} / n^s = prod_p (1 + z p^{-s}) holds:
setting c_m(z) = (1/m) sum_{d | m} mu(d) (-1)^{m/d + 1} z^{m/d}, the remainder Euler product
H_{N,z}(s) = prod_p [(1 + z p^{-s}) prod_{m=1}^N (1 - p^{-ms})^{c_m(z)}]
is holomorphic on the half-plane Re s > 1/(N + 1), and on Re s > 1 we have
F_z(s) = H_{N,z}(s) prod_{m=1}^N exp(c_m(z) logZeta(m s)),
where exp(logZeta(m s)) = zeta(m s) for all 1 <= m <= N.

Reading choices:
- |mu(n)| is represented by ((ArithmeticFunction.moebius n).natAbs : C) (which is 0 at n = 0,
  1 at squarefree n >= 1, and 0 at non-squarefree n >= 1), and omega(n) is n.primeFactors.card.
- Each factor (1 - p^{-ms})^{c_m(z)} on Re s > 0 is given by the principal-branch logarithm
  exp(c_m(z) * log(1 - p^{-ms})), matching the convergent logarithmic series
  exp(-c_m(z) sum_{k >= 1} p^{-mks} / k) since ||p^{-ms}|| < 1 for Re s > 0.
- The holomorphic logarithm of zeta(w) on Re w > 1 is defined by the Euler-product log series
  logZeta(w) = sum_p -log(1 - p^{-w}), which satisfies exp(logZeta(w)) = riemannZeta(w).
- The theorem holds for all z in C (not merely |z| < 2) and all N >= 1, giving the explicit
  analytic continuation formula on Re s > 1/(N + 1) for arbitrarily large N.

Asks left out:
- Multivalued monodromy around s = 1 for non-integer z and explicit pathwise continuation
  along curves avoiding zeros/poles of zeta(ms) follow directly from this factorization
  together with the meromorphic continuation of riemannZeta, and are not separately stated.

How it is settled:
Proved via the multiplicative Euler product of F_z(s) on Re s > 1, Mobius inversion on the
logarithmic power series of (1 + z X) prod_{m=1}^N (1 - X^m)^{c_m(z)} = 1 + O(X^{N+1}),
and Weierstrass uniform convergence of the logarithmic tail sum on Re s > 1/(N + 1).
-/

namespace OMA.S_mo_216323

/-- The Dirichlet series `F_z(s) = ∑_{n=1}^∞ |μ(n)| z^{ω(n)} / n^s`. -/
noncomputable def F (z s : ℂ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.moebius n).natAbs : ℂ) * z ^ n.primeFactors.card / (n : ℂ) ^ s

/-- The Estermann-Dahlquist exponent
`c_m(z) = (1/m) ∑_{d ∣ m} μ(d) (-1)^{m/d + 1} z^{m/d}`. -/
noncomputable def estCoeff (z : ℂ) (m : ℕ) : ℂ :=
  (m : ℂ)⁻¹ *
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) * (-1 : ℂ) ^ (m / d + 1) * z ^ (m / d)

/-- The `N`-th Estermann-Dahlquist remainder Euler product
`H_{N,z}(s) = ∏_p [(1 + z p^{-s}) ∏_{m=1}^N (1 - p^{-ms})^{c_m(z)}]`. -/
noncomputable def estProd (N : ℕ) (z s : ℂ) : ℂ :=
  ∏' p : Nat.Primes,
    (1 + z * (p : ℂ) ^ (-s)) *
      ∏ m ∈ Finset.Icc 1 N,
        Complex.exp (estCoeff z m * Complex.log (1 - (p : ℂ) ^ (-(m : ℂ) * s)))

/-- The Euler-product logarithm `L(w) = ∑_p -log(1 - p^{-w})` of `ζ(w)` for `Re w > 1`. -/
noncomputable def logZeta (w : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-w))

theorem main :
    ∀ (z : ℂ) (N : ℕ), 1 ≤ N →
      DifferentiableOn ℂ (estProd N z) {s : ℂ | (1 : ℝ) / (N + 1 : ℝ) < s.re} ∧
      ∀ (s : ℂ), 1 < s.re →
        F z s = estProd N z s *
          ∏ m ∈ Finset.Icc 1 N, Complex.exp (estCoeff z m * logZeta ((m : ℂ) * s)) ∧
        ∀ m ∈ Finset.Icc 1 N, Complex.exp (logZeta ((m : ℂ) * s)) = riemannZeta ((m : ℂ) * s) := by
  sorry

end OMA.S_mo_216323

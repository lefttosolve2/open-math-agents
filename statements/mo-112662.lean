import Mathlib

/-!
# Forbidden polynomial identities by the abc conjecture

Source: https://mathoverflow.net/questions/112662
-- Credit: @max-otc

Claim (Peter Mueller's claim, quoted in the question's EDIT, which an answer-thread
comment refutes): there are no relatively prime polynomials `a, b, c` with integer
coefficients in `x, y` such that `a + b = c`, `x y (x^2 - y^2)` divides `a b`, and
`deg(c) = deg(rad(abc)) - 2`.

Conventions: polynomials are elements of `MvPolynomial (Fin 2) ℤ` with `x = X 0`, `y = X 1`.
"Relatively prime" is pairwise `IsRelPrime`. `deg` is `MvPolynomial.totalDegree`.
`rad(abc)` is a squarefree polynomial `r` having exactly the same prime divisors as `a * b * c`
(unique up to a unit, so its total degree is well defined). The degree equation
`deg(c) = deg(rad(abc)) - 2` is written as `deg(c) + 2 = deg(r)`.
Here `a` and `b` are taken nonzero.
-/

namespace OMA.S_mo_112662

open MvPolynomial in
theorem main :
    ¬ ∃ a b c : MvPolynomial (Fin 2) ℤ,
      a ≠ 0 ∧ b ≠ 0 ∧
      IsRelPrime a b ∧ IsRelPrime a c ∧ IsRelPrime b c ∧
      a + b = c ∧
      (X 0 * X 1 * (X 0 ^ 2 - X 1 ^ 2) : MvPolynomial (Fin 2) ℤ) ∣ a * b ∧
      ∃ r : MvPolynomial (Fin 2) ℤ,
        Squarefree r ∧
        (∀ p : MvPolynomial (Fin 2) ℤ, Prime p → (p ∣ r ↔ p ∣ a * b * c)) ∧
        c.totalDegree + 2 = r.totalDegree := by
  sorry

end OMA.S_mo_112662

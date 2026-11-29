import Mathlib

/-!
# A206716: (1/5)A206715

Source: https://oeis.org/A206716 (related entries: https://oeis.org/A206715 and
https://oeis.org/A131853)

Conjecture (Clark Kimberling, Feb 11 2012, comment section of A206716):
"It is conjectured that all the terms of this sequence are integers; this may be equivalent to
the conjecture at A131853."

A206715 is "Numbers matched to polynomials divisible by x^2+1": "The polynomials having
coefficients in {0,1} are enumerated as in A206074. The sequence A206715 shows the numbers of
those satisfying p(n,i)=0." The Mathematica program of A206715 and A206716 makes the enumeration
explicit: p(n,x) is the polynomial whose coefficients are the binary digits of n (the last digit
is the constant term), A206715 lists the n >= 1 with p(n,i) = 0 (i the imaginary unit), and
A206716 is that list divided by 5.

Conventions and interpretation choices.
* `z n` is p(n,i) as a Gaussian integer: z(0) = 0 and z(n) = (n mod 2) + i*z(floor(n/2)) (in
  coordinates, i*(u + v*i) = -v + u*i). This is the definition used in the merged statement
  `statements/oeis-a131853.lean` (the conjecture of A131853, "a(n) mod 5 = 0", about the same
  zero set with 0 included), copied unchanged.
* "All the terms of this sequence are integers" says that every term of A206715 is divisible
  by 5: for every n >= 1 with p(n,i) = 0, 5 divides n. That is the statement. The remark "this
  may be equivalent to the conjecture at A131853" is not a separate claim.

Data check (by `#eval`, with a digit-loop copy of `z` that agrees with `z` for all n < 200): the
n >= 1 with p(n,i) = 0, in increasing order, start with the 53 DATA terms of A206715 (5, 10, 15,
20, 30, ..., 470); divided by 5 they start with the 66 DATA terms of A206716 (1, 2, 3, 4, 6, ...,
128); and all of them below 2000 are multiples of 5.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a206716

/-- p(n,i): the binary digits of `n` read as the coefficients of a polynomial, evaluated at the
imaginary unit. Appending the low bit multiplies the previous Gaussian integer by `i` and adds
that bit. -/
def z (n : ℕ) : GaussianInt :=
  if _h : n = 0 then 0 else
    let w := z (n / 2)
    ⟨(↑(n % 2) : ℤ) - w.im, w.re⟩
termination_by n
decreasing_by omega

/-- Every term of A206715 is a multiple of 5, i.e. all terms of A206716 are integers. -/
theorem main : ∀ n : ℕ, 1 ≤ n → z n = 0 → 5 ∣ n := by
  sorry

end OMA.S_oeis_a206716

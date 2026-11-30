import Mathlib

/-!
# Ramanujan--Fine integrals for level 10

Source: https://arxiv.org/abs/2410.19186
Credit: @myonlinecode1988

S. Cooper, T. Huber and J. Opoku, *Ramanujan--Fine integrals for level 10* (arXiv v2, 2025;
The Ramanujan Journal 66 (2025)). The abstract says the authors «give reasons for why it is
reasonable to conjecture that the list is complete for level 10»; in the paper this is made
precise as Conjecture 5.1 (numbering of arXiv v2; LaTeX label Conj:1), quoted verbatim:

> Suppose $a_1$, $a_2$ and $a_3$ are integers. Then
> $$\int \frac{(1-k^2)^{a_1}(1+k-k^2)^{a_2}(1-4k-k^2)^{a_3}}{k^{a_1+a_2+a_3+1}}\, dk$$
> is a rational function of $k$ if and only if $(a_1,a_2,a_3)$ is one of the 12 sets of
> parameters in Table 4 or belongs to one of the four infinite families in Table 5.

Table 4 (LaTeX label Table:8) lists, with labels 1.0, 2.0, 3.0, 4.0, 5, ..., 12, the triples
`(a₁, a₂, a₃)` = (0,-2,1), (1,0,0), (-2,0,0), (0,1,-2), (1,-4,0), (0,2,1), (-4,1,2), (2,0,-4),
(0,-5,1), (1,3,0), (-5,0,3), (3,1,-5). Table 5 (LaTeX label Table:9) lists, for every nonnegative
integer `m`, the families
`1.m : (0, -2m-2, 2m+1)`, `2.m : (2m+1, 0, 0)`, `3.m : (-2m-2, 0, 0)`, `4.m : (0, 2m+1, -2m-2)`.

The paper proves the if direction (Theorem 5.2); the conjecture is the equivalence, whose open
part is the only if direction (completeness of the list). The search behind it tested
`-40 ≤ a₁, a₂, a₃ ≤ 40`.

Formalization choices.
* The integrand is an element of the field `RatFunc ℂ` of rational functions in `k`, with integer
  exponents taken via `zpow`.
* The indefinite integral of a rational function `R` is a rational function of `k` exactly when
  `R` has an antiderivative in the field of rational functions: there are polynomials `P` and
  `Q ≠ 0` with `(P / Q)' = R`, where the derivative of `P / Q` is written out by the quotient rule
  as `(P' Q - P Q') / Q ^ 2` (this does not depend on the chosen representation `P / Q`).
  Mathlib has no derivation on `RatFunc`, hence the quotient-rule formulation.
  Taking coefficients in `ℂ` is the most permissive reading; for rational functions with
  rational coefficients it is equivalent to asking for an antiderivative over `ℚ` (Hermite
  reduction).
-/

namespace OMA.S_arxiv_2410_19186

open Polynomial

/-- The integrand of Conjecture 5.1, as a rational function of `k`:
`(1 - k^2)^a₁ (1 + k - k^2)^a₂ (1 - 4k - k^2)^a₃ / k^(a₁ + a₂ + a₃ + 1)`. -/
noncomputable def integrand (a₁ a₂ a₃ : ℤ) : RatFunc ℂ :=
  (1 - RatFunc.X ^ 2) ^ a₁ * (1 + RatFunc.X - RatFunc.X ^ 2) ^ a₂ *
      (1 - 4 * RatFunc.X - RatFunc.X ^ 2) ^ a₃ /
    RatFunc.X ^ (a₁ + a₂ + a₃ + 1)

/-- The indefinite integral of the rational function `R` is a rational function: there are
polynomials `P` and `Q ≠ 0` such that the derivative of `P / Q`, computed by the quotient rule,
equals `R`. -/
def HasRationalAntiderivative (R : RatFunc ℂ) : Prop :=
  ∃ P Q : ℂ[X], Q ≠ 0 ∧
    R = algebraMap ℂ[X] (RatFunc ℂ) (derivative P * Q - P * derivative Q) /
      algebraMap ℂ[X] (RatFunc ℂ) (Q ^ 2)

/-- The 12 triples `(a₁, a₂, a₃)` of Table 4 (labels 1.0, 2.0, 3.0, 4.0, 5, ..., 12). -/
def table4 : Set (ℤ × ℤ × ℤ) :=
  {(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2), (1, -4, 0), (0, 2, 1), (-4, 1, 2),
    (2, 0, -4), (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)}

/-- The four infinite families `1.m`, `2.m`, `3.m`, `4.m` of Table 5, `m` a nonnegative
integer. -/
def table5 : Set (ℤ × ℤ × ℤ) :=
  {t | ∃ m : ℕ,
    t = (0, -2 * (m : ℤ) - 2, 2 * (m : ℤ) + 1) ∨
    t = (2 * (m : ℤ) + 1, 0, 0) ∨
    t = (-2 * (m : ℤ) - 2, 0, 0) ∨
    t = (0, 2 * (m : ℤ) + 1, -2 * (m : ℤ) - 2)}

/-- Conjecture 5.1 of Cooper--Huber--Opoku: for integers `a₁, a₂, a₃`, the integral of
`(1-k^2)^a₁ (1+k-k^2)^a₂ (1-4k-k^2)^a₃ / k^(a₁+a₂+a₃+1)` with respect to `k` is a rational
function of `k` if and only if `(a₁, a₂, a₃)` is in Table 4 or in one of the families of
Table 5. -/
theorem main :
    ∀ a₁ a₂ a₃ : ℤ,
      HasRationalAntiderivative (integrand a₁ a₂ a₃) ↔
        (a₁, a₂, a₃) ∈ table4 ∨ (a₁, a₂, a₃) ∈ table5 := by
  sorry

end OMA.S_arxiv_2410_19186

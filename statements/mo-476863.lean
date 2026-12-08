import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# On the root numbers of quadruples of quadratic twists of elliptic curves

Source: https://mathoverflow.net/questions/476863

Let `k, k₁, k₂` be squarefree, pairwise coprime integers with `|k| > 1`,
`|k₁| > 1`, and `|k₂| > 1`. Consider the four elliptic curves over `ℚ`

* `E₀ : y² = x³ + k x`,
* `E₁ : y² = x³ + k k₁² x`,
* `E₂ : y² = x³ + k k₂² x`,
* `E₃ : y² = x³ + k k₁² k₂² x`.

The problem asks which of the following three conjectures hold for all such
triples `(k, k₁, k₂)`:

1. The global root number of at least one `Eᵢ` is `-1`.
2. The analytic rank of at least one `Eᵢ` is odd.
3. The analytic rank of at least one `Eᵢ` is positive.

Because each coefficient `A ∈ {k, k k₁², k k₂², k k₁² k₂²}` is nonzero and
fourth-power-free and `E_A : y² = x³ + A x` has `j`-invariant `1728`, the
curve `E_A` has good reduction at every prime `p ∤ 2 A` (with Frobenius trace
`a_p(E_A) = p + 1 - #E_A(𝔽_p)`) and additive reduction (local Euler factor `1`)
at every prime `p ∣ 2 A`. Its Hasse-Weil `L`-function `L(E_A, s)` on
`Re(s) > 3 / 2`, completed `L`-function
`Λ(E_A, s) = N^{s/2} (2π)^{-s} Γ(s) L(E_A, s)` with functional equation
`Λ(E_A, 2 - s) = w(E_A) Λ(E_A, s)`, global root number `w(E_A) ∈ {1, -1}`,
and analytic rank `ord_{s=1} Λ(E_A, s) = ord_{s=1} L(E_A, s)` determine all
three conjectures intrinsically. The statement `main` is the disjunction
`Conjecture1 ∨ Conjecture2 ∨ Conjecture3`, so its negation asserts that none
of the three conjectures holds.
-/

namespace OMA.S_mo_476863

/-- Admissible triples `(k, k₁, k₂)` of squarefree, pairwise coprime integers
each of absolute value strictly greater than `1`. -/
def ValidTriple (k k₁ k₂ : ℤ) : Prop :=
  Squarefree k ∧ Squarefree k₁ ∧ Squarefree k₂ ∧
    IsCoprime k k₁ ∧ IsCoprime k k₂ ∧ IsCoprime k₁ k₂ ∧
    1 < |k| ∧ 1 < |k₁| ∧ 1 < |k₂|

/-- The four coefficients `k, k k₁², k k₂², k k₁² k₂²` defining the quadruple
of quadratic twists `Eᵢ : y² = x³ + Aᵢ x` (`i : Fin 4`). -/
def quadrupleCoeff (k k₁ k₂ : ℤ) : Fin 4 → ℤ
  | 0 => k
  | 1 => k * k₁ ^ 2
  | 2 => k * k₂ ^ 2
  | 3 => k * k₁ ^ 2 * k₂ ^ 2

/-- Number of affine `𝔽_p`-points on `y² = x³ + A x`. -/
def affinePointCount (A : ℤ) (p : ℕ) : ℕ :=
  ((Finset.range p ×ˢ Finset.range p).filter
    fun pt => ((pt.2 : ℤ) ^ 2) ≡ ((pt.1 : ℤ) ^ 3 + A * (pt.1 : ℤ)) [ZMOD (p : ℤ)]).card

/-- Frobenius trace `a_p(E_A) = p + 1 - (1 + #E_A^aff(𝔽_p))` at a good prime `p`. -/
def frobeniusTrace (A : ℤ) (p : ℕ) : ℤ :=
  (p : ℤ) - (affinePointCount A p : ℤ)

/-- Local Hasse-Weil Euler factor of `E_A : y² = x³ + A x` at a prime `p`
(for nonzero fourth-power-free `A`). -/
noncomputable def localEulerFactor (A : ℤ) (p : ℕ) (s : ℂ) : ℂ :=
  if (p : ℤ) ∣ 2 * A then 1
  else (1 - (frobeniusTrace A p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹

/-- Global Hasse-Weil `L`-function `L(E_A, s)` defined by its Euler product on
`Re(s) > 3 / 2`. -/
noncomputable def hasseWeilL (A : ℤ) (s : ℂ) : ℂ :=
  ∏' p : Nat.Primes, localEulerFactor A p.1 s

/-- `Λ` is the completed Hasse-Weil `L`-function of `E_A : y² = x³ + A x` with
conductor `N > 0` and sign `w ∈ {1, -1}` in its functional equation
`Λ(2 - s) = w Λ(s)`. -/
def HasCompletedLFunction (A : ℤ) (N : ℕ) (w : ℤ) (Λ : ℂ → ℂ) : Prop :=
  0 < N ∧ (w = 1 ∨ w = -1) ∧ Differentiable ℂ Λ ∧
    (∀ s : ℂ, 3 / 2 < s.re →
      Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) *
        Complex.Gamma s * hasseWeilL A s) ∧
    (∀ s : ℂ, Λ (2 - s) = (w : ℂ) * Λ s)

/-- `E_A : y² = x³ + A x` has global root number `w ∈ {1, -1}`. -/
def HasRootNumber (A : ℤ) (w : ℤ) : Prop :=
  ∃ (N : ℕ) (Λ : ℂ → ℂ), HasCompletedLFunction A N w Λ

/-- `E_A : y² = x³ + A x` has analytic rank `r = ord_{s=1} Λ(E_A, s)`. -/
def HasAnalyticRank (A : ℤ) (r : ℕ) : Prop :=
  ∃ (N : ℕ) (w : ℤ) (Λ G : ℂ → ℂ),
    HasCompletedLFunction A N w Λ ∧ Differentiable ℂ G ∧ G 1 ≠ 0 ∧
      ∀ s : ℂ, Λ s = (s - 1) ^ r * G s

/-- Conjecture (1): at least one curve in the quadruple has root number `-1`. -/
def Conjecture1 : Prop :=
  ∀ k k₁ k₂ : ℤ, ValidTriple k k₁ k₂ →
    ∃ i : Fin 4, HasRootNumber (quadrupleCoeff k k₁ k₂ i) (-1)

/-- Conjecture (2): at least one curve in the quadruple has odd analytic rank. -/
def Conjecture2 : Prop :=
  ∀ k k₁ k₂ : ℤ, ValidTriple k k₁ k₂ →
    ∃ i : Fin 4, ∃ r : ℕ, HasAnalyticRank (quadrupleCoeff k k₁ k₂ i) r ∧ Odd r

/-- Conjecture (3): at least one curve in the quadruple has positive analytic rank. -/
def Conjecture3 : Prop :=
  ∀ k k₁ k₂ : ℤ, ValidTriple k k₁ k₂ →
    ∃ i : Fin 4, ∃ r : ℕ, HasAnalyticRank (quadrupleCoeff k k₁ k₂ i) r ∧ 0 < r

/-- At least one of Conjectures (1), (2), and (3) holds. -/
theorem main : Conjecture1 ∨ Conjecture2 ∨ Conjecture3 := by
  sorry

end OMA.S_mo_476863

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Automatic upper bounds for an affine-input rational expression

Source: Felix Goldberg, https://mathoverflow.net/questions/116122
Credit: @siddsg7

The question gives neither the four-variable affine forms nor a domain.
Take real inputs x = (d,r,c,s), and write j = J(x), a = A(x), q = Q(x).
The two denominators a and D = j(j-a)+q must be nonzero. The theorem
provides three ways to obtain bounds.

* Automatic synthesis on a specified domain. Choose a template F/G with
  symbolic coefficients, for example an affine F and G = 1. For polynomial
  templates on a semialgebraic domain S, the predicate test uses only
  polynomial sign conditions after substitution. It is equivalent to
  validity, even if the denominators change sign. Quantifier elimination
  over the reals can therefore return every admissible coefficient vector.

  For example, use Wolfram Language Reduce with exact input. Set j, a,
  q to the affine expressions in d,r,c,s and dom to the domain condition.
  Set den = a (j (j-a)+q), num = a (j-a)+q. Put the chosen template in
  f and g, and its list of unknown coefficients in coeffs. Run

  Reduce[ForAll[{d,r,c,s}, dom && den != 0,
    g != 0 && (f den - num g) den g >= 0], coeffs, Reals]

  See https://reference.wolfram.com/language/ref/Reduce.html
  Lean verifies the reduction to this test. The software implementation
  of quantifier elimination is external.

* A simple bound requiring no search. Subtracting R from 1/a gives
  (j-a)²/(aD). Thus 1/A(x) works precisely where aD > 0 or j = a.

* A sharp bound without the J input. The function envelope eliminates J
  by a fixed number of arithmetic operations and comparisons. If a > 0
  and 4q ≥ a², the maximum is 1/a. If a < 0 and 4q > a², it is
  -a/(4q-a²). Otherwise no finite upper bound uniform in j exists.
  This last conclusion allows specific affine forms to have better
  bounds through additional relations or restrictions on x. The first
  test takes those into account.

The image formula underlying envelope includes all exceptional values.
When q = 0 the expression agrees with 1/j off its poles, so both 0
and 1/a must be removed from the apparent range.
-/

namespace OMA.S_mo_116122
noncomputable section

def D (j a q : ℝ) : ℝ := j * (j - a) + q

def R (j a q : ℝ) : ℝ := (j - a + q/a) / D j a q

abbrev Point := Fin 4 → ℝ

def valid (S : Set Point) (J A Q F G : Point → ℝ) : Prop :=
  ∀ x ∈ S, A x ≠ 0 → D (J x) (A x) (Q x) ≠ 0 →
    G x ≠ 0 ∧ R (J x) (A x) (Q x) ≤ F x / G x

def test (S : Set Point) (J A Q F G : Point → ℝ) : Prop :=
  ∀ x ∈ S, A x ≠ 0 → D (J x) (A x) (Q x) ≠ 0 →
    let d := A x * D (J x) (A x) (Q x)
    let n := A x * (J x - A x) + Q x
    G x ≠ 0 ∧ 0 ≤ (F x * d - n * G x) * (d * G x)

def rangeAt (a q : ℝ) : Set ℝ :=
  {t | ∃ j : ℝ, D j a q ≠ 0 ∧ R j a q = t}

def delta (a q t : ℝ) : ℝ := (t - 1/a) * ((a^2 - 4*q)*t - a)

def envelope (a q : ℝ) : Option ℝ :=
  if 0 < a ∧ a^2 ≤ 4*q then some (1/a)
  else if a < 0 ∧ a^2 < 4*q then some (-a / (4*q - a^2)) else none

def Claim : Prop :=
  (∀ (S : Set Point) (J A Q F G : Point → ℝ),
    valid S J A Q F G ↔ test S J A Q F G) ∧
  (∀ j a q : ℝ, a ≠ 0 → D j a q ≠ 0 →
    (R j a q ≤ 1/a ↔ 0 < a * D j a q ∨ j = a)) ∧
  ∀ a q : ℝ, a ≠ 0 →
    (∀ t : ℝ, t ∈ rangeAt a q ↔
      0 ≤ delta a q t ∧ (q ≠ 0 ∨ (t ≠ 0 ∧ t ≠ 1/a))) ∧
    (match envelope a q with
     | some M => IsGreatest (rangeAt a q) M
     | none => ∀ B : ℝ, ∃ t ∈ rangeAt a q, B < t)

theorem main : Claim := by
  sorry

end
end OMA.S_mo_116122

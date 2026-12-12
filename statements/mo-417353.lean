import Mathlib

/-!
# Majorizing the periodic tent by trigonometric polynomials

Source: https://mathoverflow.net/questions/417353
Credit: @treybeathard-jpg

The degree bound allows coefficients at the highest frequency to vanish.
The competitors are real-valued trigonometric polynomials, written in the real sine and
cosine basis. The answer is specified by contact equations in the cosine variable.
-/

namespace OMA.S_mo_417353

open scoped BigOperators
open Polynomial

noncomputable section

/-- The periodic tent from the question. -/
def tent (x : ℝ) : ℝ := |Int.fract x - 1 / 2|

/-- A real trigonometric polynomial with frequencies at most n. -/
def trig (n : ℕ) (c : ℝ) (a b : Fin n → ℝ) (x : ℝ) : ℝ :=
  c + ∑ k : Fin n, (a k * Real.cos (2 * Real.pi * (k.val + 1 : ℝ) * x) +
    b k * Real.sin (2 * Real.pi * (k.val + 1 : ℝ) * x))

def mean (F : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, F x

def majorizes (F : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, tent x ≤ F x

/-- The mean is minimal among all real sine-and-cosine competitors of degree at most n. -/
def minimizesMean (n : ℕ) (F : ℝ → ℝ) : Prop :=
  (∃ (c : ℝ) (a b : Fin n → ℝ), F = trig n c a b) ∧
  majorizes F ∧
  ∀ (c : ℝ) (a b : Fin n → ℝ), majorizes (trig n c a b) → mean F ≤ mean (trig n c a b)

def fromPolynomial (P : ℝ[X]) (x : ℝ) : ℝ :=
  P.eval (Real.cos (2 * Real.pi * x))

def tentInCosine (t : ℝ) : ℝ := 1 / 4 + Real.arcsin t / (2 * Real.pi)

/-- Value matching at 1 and Hermite matching at the interior sites. -/
def contacts {k : ℕ} (nodes : Fin k → ℝ) (P : ℝ[X]) : Prop :=
  P.eval 1 = tentInCosine 1 ∧ ∀ j,
    P.eval (nodes j) = tentInCosine (nodes j) ∧
    P.derivative.eval (nodes j) = deriv tentInCosine (nodes j)

def evenNodes (m : ℕ) (j : Fin m) : ℝ :=
  Real.cos (2 * Real.pi * (j.val + 1 : ℝ) / (2 * (m : ℝ) + 1))

def evenInterpolant (m : ℕ) (P : ℝ[X]) : Prop :=
  P.natDegree ≤ 2 * m ∧ contacts (evenNodes m) P

/-- The common scalar normalization of the nodal polynomial is immaterial for its roots. -/
def oddNodal (m : ℕ) (s : ℝ) : ℝ[X] :=
  C (1 - s) * Chebyshev.T ℝ ((m : ℤ) + 1) + C s * (X + 1) * Chebyshev.U ℝ (m : ℤ)

def oddNodes (m : ℕ) (s : ℝ) (nodes : Fin (m + 1) → ℝ) : Prop :=
  ∀ j, Real.cos (Real.pi * (j.val + 1 : ℝ) / (m + 1 : ℝ)) < nodes j ∧
    nodes j < Real.cos (Real.pi * (2 * (j.val : ℝ) + 1) / (2 * (m + 1 : ℝ))) ∧
    (oddNodal m s).IsRoot (nodes j)

/-- The unique parameter makes the Hermite interpolant lose its highest possible degree. -/
def oddInterpolant (m : ℕ) (s : ℝ) (nodes : Fin (m + 1) → ℝ) (P : ℝ[X]) : Prop :=
  s ∈ Set.Ioo (0 : ℝ) 1 ∧ oddNodes m s nodes ∧ P.natDegree ≤ 2 * m + 1 ∧
    contacts nodes P

/-- Positive quadrature in the cosine variable, exact for the indicated degree. -/
def positiveQuadrature {k : ℕ} (N : ℕ) (nodes : Fin k → ℝ)
    (wOne : ℝ) (weights : Fin k → ℝ) : Prop :=
  0 < wOne ∧ (∀ j, 0 < weights j) ∧
  ∀ Q : ℝ[X], Q.natDegree ≤ N →
    mean (fromPolynomial Q) = wOne * Q.eval 1 + ∑ j, weights j * Q.eval (nodes j)

theorem main :
    (∀ m : ℕ, ∃! P : ℝ[X], evenInterpolant m P) ∧
    (∀ m P, evenInterpolant m P →
      minimizesMean (2 * m) (fromPolynomial P) ∧
      mean (fromPolynomial P) = 1 / 4 + 1 / (4 * (2 * (m : ℝ) + 1) ^ 2)) ∧
    (∀ m : ℕ, ∃! s : ℝ, ∃ nodes P, oddInterpolant m s nodes P) ∧
    (∀ m s nodes P, oddInterpolant m s nodes P →
      minimizesMean (2 * m + 1) (fromPolynomial P) ∧
      ∃ (wOne : ℝ) (weights : Fin (m + 1) → ℝ),
        positiveQuadrature (2 * m + 1) nodes wOne weights ∧
        mean (fromPolynomial P) =
          wOne * tentInCosine 1 + ∑ j, weights j * tentInCosine (nodes j)) := by
  sorry

end

end OMA.S_mo_417353

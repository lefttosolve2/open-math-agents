import Mathlib

/-!
# Finding roots of an equation with gamma functions

Source https://mathoverflow.net/questions/388583 by user824530
Credit @cole-dexter and GPT-6 via Codex
Related desk note 829412 on the reciprocal gamma residual and even case.

Use z for γ. As a ≠ 0 is necessary, divide each linear factor by a
and put d = i c/a, e = (1-b)/a, f = -b/a. These parameters can be
arbitrary with e ≠ f, since a = 1/(e-f), b = -a f, c = -i a d.
For all n ≥ 1 the source equation has exactly the admissible roots below.
We exclude poles of every displayed gamma factor and zeros of explicit
denominators in the original question, before cancellations.

An analytic answer here means recovering the solution set by polynomial
roots with a proved limit rule. Every neighborhood of a solution contains
a zero of every sufficiently long Taylor truncation. For even n the
answer is a single explicit polynomial, with no limiting process.
The two numerical plots in the question are motivation.
-/

namespace OMA.S_mo_388583
noncomputable section
open Polynomial Filter

def regular (x : ℂ) : Prop := ∀ j : ℕ, x ≠ -(j : ℂ)

def admissible (n : ℕ) (d e f z : ℂ) : Prop :=
  regular (1 - z - d) ∧ regular (1 - z + d) ∧
  regular (1 - z - d + n/2) ∧ regular (1 - z + d + n/2) ∧
  z - (f - d/2) ≠ 0 ∧ z - (e - d/2) ≠ 0

def solves (n : ℕ) (d e f z : ℂ) : Prop :=
  Complex.Gamma (1-z-d) * Complex.Gamma (1-z+d+n/2) /
    (Complex.Gamma (1-z+d) * Complex.Gamma (1-z-d+n/2)) =
  (z - (f + d/2)) * ((z - (e + d/2)) / (z - (e - d/2)))^n / (z - (f - d/2))

def linearProd (m : ℕ) (d : ℂ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range m, (X - C ((j : ℂ) + 1 + d))

def rhsProd (n : ℕ) (e f d : ℂ) : Polynomial ℂ :=
  (X - C (f + d/2)) * (X - C (e + d/2)) ^ n

def evenPoly (m : ℕ) (e f d : ℂ) :=
  linearProd m d * rhsProd (2*m) e f (-d) - linearProd m (-d) * rhsProd (2*m) e f d

def residual (n : ℕ) (d e f z : ℂ) : ℂ :=
  (rhsProd n e f (-d)).eval z * (Complex.Gamma (1-z+d))⁻¹ *
    (Complex.Gamma (1-z-d+n/2))⁻¹ -
  (rhsProd n e f d).eval z * (Complex.Gamma (1-z-d))⁻¹ *
    (Complex.Gamma (1-z+d+n/2))⁻¹

def trunc (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, (iteratedDeriv j f 0 / (j.factorial : ℂ)) * z ^ j

theorem main :
    ∀ d e f : ℂ, e ≠ f →
    (∀ n : ℕ, 0 < n → ∀ z : ℂ, admissible n d e f z →
      (solves n d e f z ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∃ w : ℂ, dist w z < ε ∧ trunc (residual n d e f) j w = 0)) ∧
    ∀ m : ℕ, 0 < m →
      (∀ z : ℂ, admissible (2*m) d e f z →
        (solves (2*m) d e f z ↔ (evenPoly m e f d).eval z = 0)) ∧
      (d ≠ 0 → (evenPoly m e f d).natDegree = 3*m ∧
        (evenPoly m e f d).coeff (3*m) = d) := by
  sorry

end
end OMA.S_mo_388583

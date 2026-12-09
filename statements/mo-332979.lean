import Mathlib

/-!
# Irrational closed orbits of vector fields on S²
Source: https://mathoverflow.net/questions/332979

The post asks for a closed orbit on the base of the standard Hopf fibration
whose preimage contains no closed orbit of the unit-vertical-plus-horizontal lift.
It also asks for an example obtained by Poincaré compactifying a polynomial
planar field. A linear rotation provides such an example, answering both
questions. Sebastian Goette suggested varying the speed in the comments.
There is no posted answer giving this polynomial example.

We use the usual unit sphere models in ℂ × ℂ and ℂ × ℝ. The normalized embedding
of the plane into the upper hemisphere gives the compactification rule for
a degree-one field, with the antipodal rule on the lower hemisphere and smooth
extension everywhere. The ambient derivative and real Euclidean scalar product
specify the requested horizontal lift. The base orbit is the image of a
nonconstant periodic integral curve, and the globally defined lifted flow has
no nonzero return over that image.
-/

namespace OMA.S_mo_332979

noncomputable section

def square (z : ℂ) : ℝ := Complex.normSq z

def sphere3 : Set (ℂ × ℂ) := {p | square p.1 + square p.2 = 1}

def sphere2 : Set (ℂ × ℝ) := {q | square q.1 + q.2 ^ 2 = 1}

def hopf (p : ℂ × ℂ) : ℂ × ℝ :=
  (2 * p.1 * (star p.2), square p.1 - square p.2)

def vertical (p : ℂ × ℂ) : ℂ × ℂ := (Complex.I * p.1, Complex.I * p.2)

def dot3 (p v : ℂ × ℂ) : ℝ :=
  (star p.1 * v.1).re + (star p.2 * v.2).re

def dot2 (p v : ℂ × ℝ) : ℝ :=
  (star p.1 * v.1).re + p.2 * v.2

def central (z : ℂ) : ℂ × ℝ :=
  (z / (Real.sqrt (1 + square z) : ℂ), (Real.sqrt (1 + square z))⁻¹)

theorem main :
    ∃ w : ℝ, w ≠ 0 ∧
    ∃ X : (ℂ × ℝ) → (ℂ × ℝ), ∃ Y : (ℂ × ℂ) → (ℂ × ℂ),
    ∃ γ : ℝ → ℂ × ℝ, ∃ Φ : ℝ → (ℂ × ℂ) → (ℂ × ℂ),
      ContDiff ℝ ⊤ X ∧ ContDiff ℝ ⊤ Y ∧
      (∀ z : ℂ,
        X (central z) = fderiv ℝ central z ((w : ℂ) * Complex.I * z) ∧
        X (-central z) = -fderiv ℝ central z ((w : ℂ) * Complex.I * z)) ∧
      (∀ q ∈ sphere2, dot2 q (X q) = 0) ∧
      (∀ p ∈ sphere3,
        hopf p ∈ sphere2 ∧ dot3 p (Y p) = 0 ∧
        dot3 (vertical p) (Y p - vertical p) = 0 ∧
        fderiv ℝ hopf p (Y p - vertical p) = X (hopf p)) ∧
      (∀ t, γ t ∈ sphere2 ∧ HasDerivAt γ (X (γ t)) t) ∧
      (∃ T > 0, Function.Periodic γ T) ∧ (∃ t, γ t ≠ γ 0) ∧
      (∀ p ∈ sphere3, Φ 0 p = p ∧
        (∀ s t, Φ (s + t) p = Φ s (Φ t p)) ∧
        (∀ t, Φ t p ∈ sphere3 ∧ HasDerivAt (fun s => Φ s p) (Y (Φ t p)) t)) ∧
      (∀ p ∈ sphere3, hopf p ∈ Set.range γ →
        (∀ t, hopf (Φ t p) ∈ Set.range γ) ∧ (∀ T, T ≠ 0 → Φ T p ≠ p)) := by
  sorry

end

end OMA.S_mo_332979

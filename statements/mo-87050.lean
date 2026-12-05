import Mathlib
/-! # Linearization of singular foliation in the plane
https://mathoverflow.net/questions/87050 -/
namespace OMA.S_mo_87050
open scoped ContDiff
abbrev P := ℝ × ℝ
noncomputable def J (X : P → P) := fderiv ℝ X 0
def wedge (p q : P) : ℝ := p.1*q.2-p.2*q.1
def Hyperbolic (L : P →L[ℝ] P) : Prop :=
  ∀ z : ℂ, z.re = 0 →
    (((L (1,0)).1 : ℂ) - z) * (((L (0,1)).2 : ℂ) - z) -
      ((L (0,1)).1 : ℂ) * ((L (1,0)).2 : ℂ) ≠ 0
theorem main : ∀ X : P → P, ContDiff ℝ ∞ X → X 0 = 0 →
    Hyperbolic (J X) →
    ∃ (U V : Set P) (f g : P → P), IsOpen U ∧ IsOpen V ∧ (0 : P) ∈ U ∧
      f 0 = 0 ∧ Set.MapsTo f U V ∧ Set.MapsTo g V U ∧ Set.LeftInvOn g f U ∧
      Set.LeftInvOn f g V ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ g V ∧
      ∀ p ∈ U, wedge (fderiv ℝ f p (J X p)) (X (f p)) = 0 := by sorry
end OMA.S_mo_87050

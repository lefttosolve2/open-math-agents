import Mathlib

/-!
# An analytic flow displacing every Hopf fiber

Source: https://mathoverflow.net/questions/514683

The source asks whether there exists a real-analytic vector field whose flow
moves each Hopf fiber disjointly from itself at every nonzero time. We state
this existence question using the equivalent formulation by a real-analytic
flow. Such a flow has no fixed points or periodic orbits.
-/

namespace OMA.S_mo_514683

open Filter Topology

/-- The unit three-sphere in the standard complex coordinates. -/
abbrev Sphere3 := {z : ℂ × ℂ // Complex.normSq z.1 + Complex.normSq z.2 = 1}

/-- A Hopf fiber is an orbit of simultaneous multiplication by a unit complex number. -/
def hopfFiber (x : Sphere3) : Set Sphere3 :=
  {y | ∃ a : ℂ, Complex.normSq a = 1 ∧
      y.val.1 = a * x.val.1 ∧ y.val.2 = a * x.val.2}

/-- Joint real analyticity in time and position, expressed by local analytic
extensions from the embedded sphere to the ambient space. -/
def IsAnalyticFlow (φ : ℝ → Sphere3 → Sphere3) : Prop :=
  (∀ x, φ 0 x = x) ∧
  (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
  ∀ (t : ℝ) (x : Sphere3),
    ∃ F : ℝ × (ℂ × ℂ) → ℂ × ℂ,
      AnalyticAt ℝ F (t, x.val) ∧
      ∀ᶠ p in 𝓝 ((t, x) : ℝ × Sphere3), F (p.1, p.2.val) = (φ p.1 p.2).val

theorem main : ∃ φ : ℝ → Sphere3 → Sphere3, IsAnalyticFlow φ ∧
    ∀ (t : ℝ), t ≠ 0 → ∀ x : Sphere3,
      Disjoint (φ t '' hopfFiber x) (hopfFiber x) := by
  sorry

end OMA.S_mo_514683

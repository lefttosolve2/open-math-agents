import Mathlib

/-!
# Hodge star on the product of two pseudo-Riemannian manifolds
Source: https://mathoverflow.net/questions/82866

Counterexample in the Riemannian subclass: take two positively oriented Euclidean
lines, the constant 0-form 1 on the first, and the unit 1-form on the second.
Use constant forms (equivalently, compute in each cotangent space). On a unit
line the star interchanges 1 and the oriented unit covector. The proposed RHS
is therefore dx, whereas the input to the product star is dy. We characterize
the product star by the defining wedge/inner-product equation, rather than
assuming a sign convention for rotation in coordinates.
-/

namespace OMA.S_mo_82866

abbrev Cov := (ℝ × ℝ) →ₗ[ℝ] ℝ

def dx : Cov := LinearMap.fst ℝ ℝ ℝ
def dy : Cov := LinearMap.snd ℝ ℝ ℝ

/-- Coefficient of the wedge in the product volume form dx ∧ dy. -/
def wedge (a b : Cov) : ℝ := a (1,0) * b (0,1) - a (0,1) * b (1,0)

/-- Induced inner product on covectors in the Euclidean product metric. -/
def pairing (a b : Cov) : ℝ := a (1,0) * b (1,0) + a (0,1) * b (0,1)

def IsProductStar (s : Cov → Cov) : Prop := ∀ a b, wedge a (s b) = pairing a b

theorem main : (∃ s, IsProductStar s) ∧ ∀ s, IsProductStar s → s dy ≠ dx := by
  sorry

end OMA.S_mo_82866

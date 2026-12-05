import Mathlib

/-!
# Is the strict transform of a smooth subvariety under iterated blowup still smooth?

Source: https://mathoverflow.net/questions/64037

We formalize the displayed affine example.  Write the coordinates of
`Y = A^6` as a pair `(x,y)` with `x y : Fin 3 → ℚ`.  The three centers are
`D i = {x i = y i = 0}` and `X` is the hyperplane `sum x = sum y`.
On the standard chart of the successive blowups in which `y i = u i x i`,
the chart map is `(x,u) ↦ (x,u*x)`.  Pulling back the equation of `X` gives
`∑ i, (1-u i)x i`; since this has no exceptional-coordinate factor, it is
also the strict-transform equation on this chart.  For a hypersurface, the
Jacobian criterion says that this chart is smooth at `(x,u)` exactly when
some `1-u i` or `x i` is nonzero.
-/
namespace OMA.S_mo_64037

open scoped BigOperators

abbrev Y := (Fin 3 → ℚ) × (Fin 3 → ℚ)
abbrev Chart := (Fin 3 → ℚ) × (Fin 3 → ℚ)

def X : Set Y := {p | (∑ i, p.1 i) = ∑ i, p.2 i}

def D (i : Fin 3) : Set Y := {p | p.1 i = 0 ∧ p.2 i = 0}

def blowupChartMap (x u : Fin 3 → ℚ) : Y := (x, fun i => u i * x i)

def properTransformEquation (x u : Fin 3 → ℚ) : ℚ :=
  ∑ i, (1 - u i) * x i

def strictTransformChart : Set Chart :=
  {q | blowupChartMap q.1 q.2 ∈ X}

def jacobianRegularAt (x u : Fin 3 → ℚ) : Prop :=
  ∃ i : Fin 3, (1 - u i) ≠ 0 ∨ x i ≠ 0

def StrictTransformChartSmooth : Prop :=
  ∀ q : Chart, q ∈ strictTransformChart → jacobianRegularAt q.1 q.2

theorem main : StrictTransformChartSmooth := by sorry

end OMA.S_mo_64037

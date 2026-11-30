import Mathlib

/-!
# A conjecture on shape optimization for the Dirichlet Laplacian

Source: https://mathoverflow.net/questions/248770

We take the box to be an open rectangle and read sufficiently smooth
boundary as smooth boundary. Domains are nonempty open sets, with disconnected
sets allowed as in the spectral range problem cited in the question
(https://doi.org/10.1098/rspa.2010.0444).
-/

open MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_248770

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def openBox (lower upper : Plane) : Set Plane :=
  {x | ∀ i, lower i < x i ∧ x i < upper i}

/-- At each boundary point the domain is locally the negative side of a
smooth function with nonzero differential. -/
def HasSmoothBoundary (Ω : Set Plane) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set Plane) (g : Plane → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ g x = 0 ∧
      fderiv ℝ g x ≠ 0 ∧ Ω ∩ U = {y ∈ U | g y < 0}

/-- The operator norm of the differential is the Euclidean gradient norm. -/
noncomputable def rayleighQuotient (Ω : Set Plane) (u : Plane → ℝ) : ℝ :=
  (∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 ∂volume) /
    (∫ x in Ω, (u x) ^ 2 ∂volume)

/-- The min–max characterization on smooth compactly supported test spaces
gives the Dirichlet eigenvalues, indexed from one and counted with multiplicity. -/
noncomputable def dirichletEigenvalue (Ω : Set Plane) (k : ℕ) : ℝ :=
  sInf {r | ∃ V : Submodule ℝ (Plane → ℝ),
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V = k ∧
      (∀ u ∈ V, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω) ∧
      r = sSup {q | ∃ u ∈ V, u ≠ 0 ∧ q = rayleighQuotient Ω u}}

noncomputable def attainablePairs (D : Set Plane) (α : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ Ω : Set Plane,
    IsOpen Ω ∧ Ω.Nonempty ∧ HasSmoothBoundary Ω ∧ Ω ⊆ D ∧
      volume Ω ≤ ENNReal.ofReal α ∧ p = (dirichletEigenvalue Ω 1, dirichletEigenvalue Ω 2)}

theorem main :
    ∀ (lower upper : Plane), (∀ i, lower i < upper i) →
      ∀ α : ℝ, 0 < α → Convex ℝ (attainablePairs (openBox lower upper) α) := by
  sorry

end OMA.S_mo_248770

import Mathlib

namespace OMA.S_mo_26276

open scoped BigOperators

noncomputable def quintic (ε : ℂ) (x : Fin 5 → ℂ) : ℂ :=
  (∑ i, x i ^ 5) + (5 + ε) * ∏ i, x i

/-- The projective zero locus of the quintic and all five homogeneous partial derivatives. -/
def singularPoints (ε : ℂ) : Set (Projectivization ℂ (Fin 5 → ℂ)) :=
  {p | ∃ (x : Fin 5 → ℂ) (hx : x ≠ 0),
    Projectivization.mk ℂ x hx = p ∧ quintic ε x = 0 ∧
      ∀ i, 5 * x i ^ 4 + (5 + ε) * (∏ j ∈ Finset.univ.erase i, x j) = 0}

/-- The affine chart with fifth homogeneous coordinate normalized to one.
Every singular point belongs to this chart, since a zero coordinate forces
every other coordinate to vanish by the partial derivative equations. -/
noncomputable def chartPoint (u : Fin 4 → ℂ) : Projectivization ℂ (Fin 5 → ℂ) :=
  Projectivization.mk ℂ (Fin.snoc u 1) (by
    intro h
    have hlast := congrFun h (Fin.last 4)
    rw [Fin.snoc_last] at hlast
    exact one_ne_zero hlast)

noncomputable def quadric (z : Fin 4 → ℂ) : ℂ :=
  ∑ i, z i ^ 2

def quadricLink : Set (Fin 4 → ℂ) :=
  {z | quadric z = 0 ∧ (∑ i, Complex.normSq (z i)) = 1}

theorem main :
    Nat.card ↥(singularPoints 0) = 125 ∧
      (∀ p ∈ singularPoints 0, ∃ u : Fin 4 → ℂ, chartPoint u = p ∧
        ∃ e : OpenPartialHomeomorph (Fin 4 → ℂ) (Fin 4 → ℂ),
          u ∈ e.source ∧ e u = 0 ∧
          AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
          ∀ v ∈ e.source, quintic 0 (Fin.snoc v 1) = 0 ↔ quadric (e v) = 0) ∧
      Nonempty (↥quadricLink ≃ₜ
        (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ×
         ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by sorry

end OMA.S_mo_26276

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Real.Basic

/-!
# The linear and affine degeneracy predicates

Source: https://mathoverflow.net/questions/456910

This answers the independent second question about what LDT tests.
The ordered tuples of distinct input indices are the candidate points
in coordinate space. For nonzero weights, LDT detects a hit on the
codimension-one kernel of the specified linear functional. For zero
weights every available tuple is a witness.

For comparison, on triples (0,0), (1,s), (t,u), the planar affine
degeneracy locus is u = s*t. Even an arbitrary family of affine-linear
zero tests on these parameters, with acceptance by any test, cannot
represent this locus. The cubic-curve identity explains the connection
of 3-SUM to collinearity for distinct inputs. These facts concern the
predicates and leave the general algorithmic reduction question open.
-/

namespace OMA.S_mo_456910

open Set

theorem main :
    (∀ (n k : ℕ) (a : Fin k → ℝ) (x : Fin n → ℝ),
      (a = 0 → ((∃ e : Fin k ↪ Fin n, ∑ j, a j * x (e j) = 0) ↔
        Nonempty (Fin k ↪ Fin n))) ∧
      (a ≠ 0 → ∃ L : (Fin k → ℝ) →ₗ[ℝ] ℝ,
        (∀ y, L y = ∑ j, a j * y j) ∧
        Module.finrank ℝ ((Fin k → ℝ) ⧸ LinearMap.ker L) = 1 ∧
        ((∃ e : Fin k ↪ Fin n, ∑ j, a j * x (e j) = 0) ↔
          ∃ e : Fin k ↪ Fin n, (fun j => x (e j)) ∈ LinearMap.ker L))) ∧
    (∀ (s t u : ℝ), Collinear ℝ ({(0,0), (1,s), (t,u)} : Set (ℝ × ℝ)) ↔ u = s * t) ∧
    (¬ ∃ (ι : Type) (a b c d : ι → ℝ), ∀ s t u : ℝ,
      u = s * t ↔ ∃ i, a i * s + b i * t + c i * u + d i = 0) ∧
    (∀ a b c : ℝ, a ≠ b → a ≠ c → b ≠ c →
      (Collinear ℝ ({(a,a^3), (b,b^3), (c,c^3)} : Set (ℝ × ℝ)) ↔ a + b + c = 0)) := by
  sorry

end OMA.S_mo_456910

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

namespace OMA.S_mo_199839

abbrev Vector (ι : Type) := ℂ × ℂ × (ι → ℂ)
abbrev Phase := {a : ℂ // ‖a‖ = 1}

noncomputable def gaugePow {ι : Type} [Fintype ι] (p : ℝ) (x : Vector ι) : ℝ :=
  ‖x.1‖ ^ p + ‖x.2.1‖ ^ p + ∑ i, ‖x.2.2 i‖ ^ p

noncomputable def phaseDist {ι : Type} [Fintype ι] (p : ℝ) (x y : Vector ι) : ℝ :=
  (⨅ a : Phase, gaugePow p
    (x.1 - a.val * y.1, x.2.1 - a.val * y.2.1, fun i => x.2.2 i - a.val * y.2.2 i)) ^ (1 / p)

def axis₁ (ι : Type) : Vector ι := (1, 0, fun _ => 0)
def axis₂ (ι : Type) : Vector ι := (0, 1, fun _ => 0)

/-- Thomas Klimpel, https://mathoverflow.net/questions/199839.
The question explicitly asks whether either phase-minimized chord formula
can be a projective metric. On the complex projectivization, work with
representatives of q-norm one. The infimum over unit phases is the minimum
by compactness and continuity, and taking the pth root gives the proposed
distance. The two coordinate axes have no metric midpoint for any finite
p,q > 1 in complex dimension at least two. This covers both p = q and
Hölder-conjugate exponents in that range and rules out a minimizing geodesic
for these pairs. The result concerns the proposed chord formulas, with
finite exponents strictly above one. -/
theorem main :
    ∀ (ι : Type) [Fintype ι] (p q : ℝ), 1 < p → 1 < q →
    ¬ ∃ z : Vector ι, gaugePow q z = 1 ∧
      phaseDist p (axis₁ ι) z ≤ phaseDist p (axis₁ ι) (axis₂ ι) / 2 ∧
      phaseDist p (axis₂ ι) z ≤ phaseDist p (axis₁ ι) (axis₂ ι) / 2 := by
  sorry

end OMA.S_mo_199839

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.BoundedVariation
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Length of curves on convex hypersurfaces

Source: https://mathoverflow.net/questions/397004
Credit: @gawydion

Let `γ : [a, b] → ℝⁿ` be a smooth (`C^∞`) curve, and let `fᵢ : ℝⁿ → ℝ` be a sequence of
convex functions converging uniformly on compact subsets of `ℝⁿ` to a convex function `f`.
Let `γ̂(t) = (γ(t), f(γ(t)))` and `γ̂ᵢ(t) = (γ(t), fᵢ(γ(t)))` be the lifts to the graphs of
`f` and `fᵢ`. The question asks whether the arc lengths of `γ̂ᵢ` converge to the arc length
of `γ̂`.

Conventions:
* Arc length on `[a, b]` is formalized via total variation `eVariationOn` in `ℝⁿ × ℝ`.
-/

namespace OMA.S_mo_397004

/-- The lift of a curve `γ : ℝ → ℝⁿ` to the graph of `f : ℝⁿ → ℝ`. -/
def liftCurve {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  (γ t, f (γ t))

theorem main :
    ∀ (n : ℕ) (a b : ℝ), a ≤ b →
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ⊤ γ →
      ∀ (fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ i : ℕ, ConvexOn ℝ Set.univ (fSeq i)) →
        ConvexOn ℝ Set.univ f →
        (∀ K : Set (EuclideanSpace ℝ (Fin n)),
          IsCompact K → TendstoUniformlyOn fSeq f Filter.atTop K) →
        Filter.Tendsto
          (fun i : ℕ => eVariationOn (liftCurve γ (fSeq i)) (Set.Icc a b))
          Filter.atTop
          (nhds (eVariationOn (liftCurve γ f) (Set.Icc a b))) := by
  sorry

end OMA.S_mo_397004

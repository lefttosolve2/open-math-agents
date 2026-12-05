import Mathlib

/-!
# Open embeddings of manifolds modeled on nonseparable Banach spaces

This is the topological analogue of the Henderson conclusion asked for in
the nonseparable setting. The model is a nonseparable complete real normed
space, which also includes real Hilbert models. The manifold is paracompact
and Hausdorff with charts into open subsets of the model space. We use the
countable-components convention discussed in the question, so the possible
cardinality of a disjoint union of components does not decide the issue.
The conclusion is a homeomorphism with an open subset of the same model.

Source question on [MathOverflow](https://mathoverflow.net/questions/512481).
-/

namespace OMA.S_mo_512481

universe u v

theorem main :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ¬ TopologicalSpace.SeparableSpace E →
        ∀ (M : Type v) [TopologicalSpace M] [T2Space M] [ParacompactSpace M] [ChartedSpace E M],
          Countable (ConnectedComponents M) →
            ∃ U : Set E, IsOpen U ∧ Nonempty (M ≃ₜ U) := by
  sorry

end OMA.S_mo_512481

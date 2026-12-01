import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Local finite evaluation coordinates for a manifold in a Banach dual

Source: https://mathoverflow.net/questions/267920
Question by erz (2017), CC BY-SA 3.0.
Formalization: @momiji555 using Codex (gpt-6.1-sol).

This is Question 1, for both real and complex Banach spaces. It includes the
norm-continuous and weakly continuous topological embedding alternatives in
the source. Smooth and holomorphic norm-topological embeddings are included
through their underlying continuous embeddings. The separate holomorphic
inverse question Q2 is not asserted here.

The manifold is connected, Hausdorff, second countable, finite dimensional,
and without boundary. No smoothness, immersion, or injectivity of a derivative
is assumed. The Banach space is not assumed finite dimensional, separable,
or reflexive. Its dual consists of continuous linear functionals.

The source does not specify a dual topology beyond the word weak. Here weak
has its ordinary functional-analytic meaning, sigma(F*, F**), represented by
WeakSpace applied to StrongDual. The norm alternative uses the operator norm.
In either alternative, homeomorphism onto the image is encoded by IsEmbedding
for that ambient topology. No weak-star interpretation is silently substituted.

For each point the finite number of evaluations and the open neighborhood
are chosen afterwards. An open neighborhood is equivalent to the source's
neighborhood formulation by restriction. The coordinate map must be a
homeomorphism onto its image, not just point separating or continuous.
-/

namespace OMA.S_mo_267920

/-- Local coordinates obtained by evaluating the embedded functional at
finitely many vectors of the original Banach space. -/
def HasLocalEvaluationCoordinates {𝕜 : Type*} [RCLike 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {M : Type*} [TopologicalSpace M]
    (i : M → StrongDual 𝕜 F) (x : M) : Prop :=
  ∃ (k : ℕ) (U : Set M), IsOpen U ∧ x ∈ U ∧
    ∃ f : Fin k → F,
      Topology.IsEmbedding (fun y : U => fun j : Fin k => i (y : M) (f j))

theorem main :
    ∀ (𝕜 : Type*) [RCLike 𝕜]
      (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
      (d : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [ConnectedSpace M] (i : M → StrongDual 𝕜 F),
      (Topology.IsEmbedding i ∨
        Topology.IsEmbedding
          (fun x : M => toWeakSpace 𝕜 (StrongDual 𝕜 F) (i x))) →
      ∀ x : M, HasLocalEvaluationCoordinates i x := by
  sorry

end OMA.S_mo_267920

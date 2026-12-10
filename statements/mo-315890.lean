import Mathlib

/-!
# Uniform homeomorphism of Frechet nuclear spaces

Source: https://mathoverflow.net/questions/315890
Credit: @moopmopper

The question (verbatim in substance): given a Fréchet space `X` which is uniformly homeomorphic
with a nuclear (Fréchet) space, does it follow that `X` is also nuclear?
It is formalized in the positive form asked: if `Y` is a nuclear Fréchet space and there is a
uniform homeomorphism (a bijection, not necessarily linear, uniformly continuous in both
directions) between `X` and `Y`, then `X` is nuclear. A disproof would be a counterexample.

Conventions:
* Scalars are real.
* A Fréchet space is a complete metrizable locally convex topological vector space. It is
  encoded by the instances `[UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℝ X]
  [LocallyConvexSpace ℝ X] [TopologicalSpace.MetrizableSpace X] [CompleteSpace X]`; with
  `IsUniformAddGroup` the uniformity is the canonical translation-invariant one, so
  `X ≃ᵤ Y` (Mathlib's `UniformEquiv`) is a uniform homeomorphism for these canonical uniformities.
  Hausdorffness follows from metrizability. The spaces live in `Type`.
* Nuclear: we use Pietsch's characterization as the definition (`IsNuclear`): for every
  continuous seminorm `p` there are a continuous seminorm `q`, continuous linear functionals
  `f n` with `|f n x| ≤ q x`, and nonnegative summable weights `c n`, such that
  `p x ≤ ∑' n, c n * |f n x|` for all `x`. This says that every canonical map from the local
  Banach space of `q` to that of `p` is quasi-nuclear, and the locally convex spaces with this
  property are exactly the nuclear ones (A. Pietsch, Nuclear Locally Convex Spaces, Ch. 4:
  nuclear, quasi-nuclear and absolutely summing canonical maps define the same class). The series
  is summable since its terms are bounded by `c n * q x`.
-/

-- Credit: @moopmopper

namespace OMA.S_mo_315890

/-- Nuclearity of a real topological vector space, in Pietsch's quasi-nuclear form. -/
def IsNuclear (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  ∀ p : Seminorm ℝ E, Continuous p →
    ∃ (q : Seminorm ℝ E) (f : ℕ → E →L[ℝ] ℝ) (c : ℕ → ℝ),
      Continuous q ∧ (∀ n x, |f n x| ≤ q x) ∧ (∀ n, 0 ≤ c n) ∧ Summable c ∧
        ∀ x, p x ≤ ∑' n, c n * |f n x|

/-- The question of the source, positive form: a Fréchet space uniformly homeomorphic to a nuclear
Fréchet space is nuclear. -/
theorem main : ∀ (X Y : Type)
    [AddCommGroup X] [Module ℝ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [TopologicalSpace.MetrizableSpace X] [CompleteSpace X]
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [IsUniformAddGroup Y] [ContinuousSMul ℝ Y]
    [LocallyConvexSpace ℝ Y] [TopologicalSpace.MetrizableSpace Y] [CompleteSpace Y],
    IsNuclear Y → Nonempty (X ≃ᵤ Y) → IsNuclear X := by
  sorry

end OMA.S_mo_315890

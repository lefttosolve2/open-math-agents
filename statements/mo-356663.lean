import Mathlib

/-!
# A quantitative characterization of the bounded approximation property

Source: https://mathoverflow.net/questions/356663
Credit: @Logic61

Dongyang Chen asks whether a uniform estimate for operators out of the dual
of a Banach space implies the bounded approximation property for that space.
-/

namespace OMA.S_mo_356663

universe u

/-- The Hausdorff measure of noncompactness of a bounded nonempty set is the
infimum of the radii of finite covers by closed balls, with centers anywhere
in the ambient normed space. -/
noncomputable def noncompactness {E : Type*} [NormedAddCommGroup E] (A : Set E) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ F : Finset E, ∀ a ∈ A, ∃ b ∈ F, dist a b ≤ r}

/-- Weak-star topology on the source dual, weak topology on the target. -/
def weakStarToWeak {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : StrongDual 𝕜 X →L[𝕜] Y) : Prop :=
  Continuous (fun f : WeakDual 𝕜 X => toWeakSpace 𝕜 Y (T f.toStrongDual))

/-- If the operator-norm distance to the weak-star-to-weak continuous finite-rank
operators is bounded by a fixed multiple of the noncompactness of the Banach
adjoint, uniformly in the target and the operator, must the space have BAP? -/
theorem main : ∀ (𝕜 : Type*) [RCLike 𝕜] (X : Type u)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
    (∃ μ : ℝ, 0 < μ ∧
      ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
        (T : StrongDual 𝕜 X →L[𝕜] Y), weakStarToWeak T →
          Metric.infDist T {S | weakStarToWeak S ∧ Module.Finite 𝕜 S.toLinearMap.range} ≤
            μ * noncompactness ((fun f : StrongDual 𝕜 Y => f.comp T) ''
              Metric.closedBall (0 : StrongDual 𝕜 Y) 1)) →
    ∃ L : ℝ, 1 ≤ L ∧ ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ S : X →L[𝕜] X, Module.Finite 𝕜 S.toLinearMap.range ∧ ‖S‖ ≤ L ∧
        ∀ x ∈ K, ‖S x - x‖ < ε := by
  sorry

end OMA.S_mo_356663

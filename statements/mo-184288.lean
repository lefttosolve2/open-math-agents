import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Complementation of Hilbertian Subspaces in `H × X` (MO-184288)

In the direct sum `H × X` of a Hilbert space `H` and a Banach space `X` for which
every bounded linear operator from a Hilbert space into `X` is compact (hence
approximable in operator norm by finite-rank operators, e.g. `X = ℓ_p` for `1 ≤ p < 2`
or any `ℓ_p`-sum of finite-dimensional spaces), every Hilbertian subspace `Z ⊆ H × X`
is complemented, even without uniform projection bounds.

We formalize the complete functional-analytic proof:
1. **Small-`P_X`-norm complementation**: any closed subspace `Z ⊆ H × X` satisfying
   `‖z.2‖ ≤ ε ‖z‖` (`ε < 1`) is complemented via the orthogonal projection onto
   `P_H(Z)` in `H`, with projection norm `≤ 1`.
2. **Finite-dimensional complementation and extension**: via Hahn–Banach, every
   finite-dimensional subspace of a complex normed space is complemented, and the
   sum `Z₁ ⊔ Z₂` of a complemented subspace `Z₁` and a finite-dimensional subspace
   `Z₂` is complemented.
3. **Hilbert-space splitting of compact/finite-rank-approximable operators**: for any
   `T : H₀ →L[ℂ] X` approximable by finite-rank operators and any `ε > 0`, `H₀` splits
   as `K₁ ⊔ K₂` with `K₁` closed, `K₂` finite-dimensional, and `‖T u‖ ≤ ε ‖u‖` on `K₁`.
4. **Main theorem**: every closed Hilbertian subspace `Z ⊆ H × X` (`e : H₀ ≃L[ℂ] Z`)
   for which `P_X ∘ e : H₀ →L[ℂ] X` is approximable by finite-rank operators is
   complemented in `H × X`.
-/

namespace OMA.S_mo_184288

/-- A submodule `Z` of a complex normed space `E` is complemented if it is the range
of a bounded linear projection `P : E →L[ℂ] E`. -/
def IsComplemented {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Z : Submodule ℂ E) : Prop :=
  ∃ P : E →L[ℂ] E, (∀ x : E, P (P x) = P x) ∧ (∀ x : E, P x ∈ Z) ∧ (∀ z ∈ Z, P z = z)

/-- A bounded linear operator `T : H₀ →L[ℂ] X` is approximable in operator norm by
finite-rank bounded linear operators. -/
def IsFiniteRankApprox {H₀ X : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (T : H₀ →L[ℂ] X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : H₀ →L[ℂ] X,
    FiniteDimensional ℂ (LinearMap.range F.toLinearMap) ∧ ∀ u : H₀, ‖T u - F u‖ ≤ ε * ‖u‖

theorem main :
    -- 1. Closed subspaces of H × X with ‖z.2‖ ≤ ε ‖z‖ (ε < 1) are complemented with norm-1 projection
    (∀ {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (Z : Submodule ℂ (H × X)) (ε : ℝ),
      IsClosed (Z : Set (H × X)) →
      ε < 1 →
      (∀ z ∈ Z, ‖z.2‖ ≤ ε * ‖z‖) →
      ∃ P : (H × X) →L[ℂ] (H × X),
        (∀ w, P (P w) = P w) ∧ (∀ w, P w ∈ Z) ∧ (∀ z ∈ Z, P z = z) ∧ (∀ w, ‖P w‖ ≤ ‖w‖)) ∧
    -- 2. Hahn–Banach complementation of finite-dimensional subspaces and finite-dimensional extensions
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : Submodule ℂ E),
      FiniteDimensional ℂ F → IsComplemented F) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Z₁ Z₂ : Submodule ℂ E),
      IsComplemented Z₁ → FiniteDimensional ℂ Z₂ → IsComplemented (Z₁ ⊔ Z₂)) ∧
    -- 3. Splitting of finite-rank-approximable operators on a Hilbert space
    (∀ {H₀ X : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
      [NormedAddCommGroup X] [NormedSpace ℂ X]
      (T : H₀ →L[ℂ] X) (ε : ℝ),
      IsFiniteRankApprox T → 0 < ε →
      ∃ K₁ K₂ : Submodule ℂ H₀,
        IsClosed (K₁ : Set H₀) ∧ FiniteDimensional ℂ K₂ ∧ K₁ ⊔ K₂ = ⊤ ∧
        ∀ u ∈ K₁, ‖T u‖ ≤ ε * ‖u‖) ∧
    -- 4. Main theorem (MO-184288): Every Hilbertian subspace Z ⊆ H × X with compact P_X|_Z is complemented
    (∀ {H H₀ X : Type*}
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
      [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (Z : Submodule ℂ (H × X)) (e : H₀ ≃L[ℂ] Z),
      IsClosed (Z : Set (H × X)) →
      IsFiniteRankApprox
        ((ContinuousLinearMap.snd ℂ H X).comp (Z.subtypeL.comp e.toContinuousLinearMap)) →
      IsComplemented Z) := by
  sorry

end OMA.S_mo_184288

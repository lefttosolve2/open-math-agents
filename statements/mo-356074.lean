import Mathlib

/-!
# Sufficient conditions for constant solutions

Source: https://mathoverflow.net/questions/356074
-/

open scoped Manifold

namespace OMA.S_mo_356074

/-- The `i`-th partial derivative of a function on `ℝ^N`. -/
noncomputable def partialDeriv {N : ℕ} (i : Fin N)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- The standard Euclidean Laplacian `Δu = ∑ i, ∂²u/∂x_i²` on `ℝ^N`. -/
noncomputable def euclideanLaplacian {N : ℕ}
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, partialDeriv i (partialDeriv i u) x

/-- `u` is constant on some nonempty open subset of `X`. -/
def IsConstantOnNonemptyOpen {X : Type*} [TopologicalSpace X] (u : X → ℝ) : Prop :=
  ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∃ c : ℝ, ∀ x ∈ U, u x = c

/-- `(u, B)` is a smooth solution on `ℝ^N` with `u < 0`, `B > 0`, and
`-f(x) u(x) + B(x) = Δu(x)` everywhere. -/
def IsEuclideanSolution {N : ℕ}
    (f u B : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) B ∧
  (∀ x, u x < 0) ∧ (∀ x, 0 < B x) ∧
  (∀ x, -f x * u x + B x = euclideanLaplacian u x)

/-- Affirmative answer to the `ℝ^N` question of MO 356074: there exist `N ≥ 1` and a smooth
function `f : ℝ^N → ℝ` with at least one zero admitting at least one smooth solution `(u, B)`
such that every smooth solution `u` is constant on some nonempty open subset of `ℝ^N`. -/
def ExistsSufficientEuclidean : Prop :=
  ∃ N : ℕ, 0 < N ∧
    ∃ f : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ (∃ x, f x = 0) ∧
      (∃ u B, IsEuclideanSolution f u B) ∧
      (∀ u B, IsEuclideanSolution f u B → IsConstantOnNonemptyOpen u)

/-- A smooth linear operator on a smooth manifold `M` (for instance, the Laplace-Beltrami
operator of any Riemannian metric on `M`): it maps smooth functions to smooth functions and
is `ℝ`-linear on smooth functions. -/
def IsSmoothLinearOp (N : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin N)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : ℕ∞) M]
    (L : (M → ℝ) → (M → ℝ)) : Prop :=
  (∀ u, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) u →
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (L u)) ∧
  (∀ u v, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) u →
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) v →
    ∀ x, L (u + v) x = L u x + L v x) ∧
  (∀ (c : ℝ) u, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) u →
    ∀ x, L (fun x => c * u x) x = c * L u x)

/-- `(u, B)` is a smooth solution on a smooth manifold `M` with operator `L`, satisfying
`u < 0`, `B > 0`, and `-f(x) u(x) + B(x) = L u(x)` everywhere. -/
def IsManifoldSolution (N : ℕ) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin N)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : ℕ∞) M]
    (L : (M → ℝ) → (M → ℝ)) (f u B : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) u ∧
  ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) B ∧
  (∀ x, u x < 0) ∧ (∀ x, 0 < B x) ∧
  (∀ x, -f x * u x + B x = L u x)

/-- Affirmative answer to the closed-manifold question of MO 356074: there exist a smooth
closed manifold `M` of positive dimension `N`, a smooth linear operator `L` (in particular,
the Laplace-Beltrami operator of any Riemannian metric), and a smooth function `f : M → ℝ`
with at least one zero admitting at least one smooth solution `(u, B)` such that every smooth
solution `u` is constant on some nonempty open subset of `M`. -/
def ExistsSufficientClosedManifold : Prop :=
  ∃ N : ℕ, 0 < N ∧
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : CompactSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin N)) M)
      (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : ℕ∞) M)
      (L : (M → ℝ) → (M → ℝ)),
      IsSmoothLinearOp N L ∧
      ∃ f : M → ℝ,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f ∧
        (∃ x, f x = 0) ∧
        (∃ u B, IsManifoldSolution N L f u B) ∧
        (∀ u B, IsManifoldSolution N L f u B → IsConstantOnNonemptyOpen u)

/-- Does there exist a (non-vacuous) sufficient condition on `f` forcing every smooth
negative solution `u` of `-f u + B = Δ u` (`B > 0`) to be constant on a nonempty open subset,
either on `ℝ^N` or on a smooth closed manifold? -/
theorem main :
    ExistsSufficientEuclidean ∨ ExistsSufficientClosedManifold := by
  sorry

end OMA.S_mo_356074

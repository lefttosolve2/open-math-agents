import Mathlib

/-!
# Smoothness of distance function induced by Finsler metric

Source: https://mathoverflow.net/questions/418543

Consider $\mathbb{R}^N$ endowed with a smooth Finsler metric $\phi$, where
$\phi(x, \cdot)$ is at least $C^{2,1}$ on $\mathbb{R}^N \setminus \{0\}$ and
$\phi(\cdot, p)$ is at least $C^1$. Fix a subset $E \subset \mathbb{R}^N$ whose
boundary $\partial E$ is a smooth hypersurface (codimension $1$). For the signed
Finsler distance function
$$d_E(x) = \inf_{y \in E} \operatorname{dist}(x, y)
  - \inf_{y \notin E} \operatorname{dist}(y, x),$$
where $\operatorname{dist}(x, y) = \inf \{ \int_0^1 \phi(\gamma, \dot\gamma)\,dt :
\gamma \in W^{1,1}([0,1]), \gamma(0) = x, \gamma(1) = y \}$,
is $d_E$ differentiable (i.e. does $\nabla d_E$ exist) at every point of $\partial E$?
-/

namespace OMA.S_mo_418543

/-- A smooth Finsler metric on `ℝ^N`: positively 1-homogeneous, strictly positive away
from `0`, subadditive in the velocity variable, jointly `C^1` away from zero velocity,
and `C^{2,1}` in the velocity variable away from `0`. -/
def IsFinslerMetric {N : ℕ}
    (φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x p, ∀ t : ℝ, 0 ≤ t → φ x (t • p) = t * φ x p) ∧
  (∀ x p, p ≠ 0 → 0 < φ x p) ∧
  (∀ x p q, φ x (p + q) ≤ φ x p + φ x q) ∧
  ContDiffOn ℝ 1 (Function.uncurry φ) (Set.univ ×ˢ ({0}ᶜ)) ∧
  (∀ x, ContDiffOn ℝ 2 (φ x) ({0}ᶜ)) ∧
  (∀ x p, p ≠ 0 → ∃ U ∈ nhds p, ∃ K : NNReal,
    LipschitzOnWith K (iteratedFDeriv ℝ 2 (φ x)) U)

/-- A `W^{1,1}([0, 1])` curve `γ` from `x` to `y` in `ℝ^N` with weak derivative `v`. -/
def IsW11Curve {N : ℕ} (γ v : ℝ → EuclideanSpace ℝ (Fin N))
    (x y : EuclideanSpace ℝ (Fin N)) : Prop :=
  IntervalIntegrable v MeasureTheory.volume 0 1 ∧
  γ 0 = x ∧ γ 1 = y ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = x + ∫ s in (0 : ℝ)..t, v s

/-- The (possibly asymmetric) Finsler geodesic distance from `x` to `y`. -/
noncomputable def finslerDist {N : ℕ}
    (φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sInf {L : ℝ | ∃ γ v, IsW11Curve γ v x y ∧
    L = ∫ t in (0 : ℝ)..1, φ (γ t) (v t)}

/-- The signed Finsler distance function `d_E` from a subset `E ⊆ ℝ^N`. -/
noncomputable def signedFinslerDist {N : ℕ}
    (φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (E : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sInf {d : ℝ | ∃ y ∈ E, d = finslerDist φ x y} -
  sInf {d : ℝ | ∃ y ∉ E, d = finslerDist φ y x}

/-- `E ⊆ ℝ^N` is a domain whose boundary `∂E` is a smooth hypersurface (codimension 1):
locally near every boundary point, `E` is cut out by a smooth defining function with
nonvanishing differential. -/
def HasSmoothHypersurfaceBoundary {N : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ x₀ ∈ frontier E, ∃ U : Set (EuclideanSpace ℝ (Fin N)),
    IsOpen U ∧ x₀ ∈ U ∧
    ∃ f : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ⊤ f ∧ f x₀ = 0 ∧ fderiv ℝ f x₀ ≠ 0 ∧
      (∀ x ∈ U, f x < 0 → x ∈ E) ∧
      (∀ x ∈ U, x ∈ E → f x ≤ 0)

theorem main :
    ∀ (N : ℕ)
      (φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
      (E : Set (EuclideanSpace ℝ (Fin N))),
      IsFinslerMetric φ →
      HasSmoothHypersurfaceBoundary E →
      ∀ x₀ ∈ frontier E, DifferentiableAt ℝ (signedFinslerDist φ E) x₀ := by
  sorry

end OMA.S_mo_418543

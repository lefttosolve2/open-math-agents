import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic

/-!
# Constant-angle totally geodesic foliations on `M × ℝ` (MO 333343)

Formalization of MathOverflow question 333343 (also crossposted at MSE 3237696):
given an orientable smooth Riemannian surface with boundary `(M, g)` and an angle `θ ∈ (0, π)`,
does there exist a smooth Riemannian metric `g_θ` on `M × ℝ` such that:
1. every horizontal slice `M_t = M × {t}` is totally geodesic in `(M × ℝ, g_θ)`,
2. every slice `M_t` meets `∂(M × ℝ) = ∂M × ℝ` at constant angle `θ`
   (i.e. `g_θ(N_t, N̄) = cos θ` along `∂M_t`, where `N_t` is the upward unit normal to `M_t`
   and `N̄` is the outward unit normal to `∂M × ℝ`), and
3. `g_{π/2}` agrees with the product metric `ḡ = g + dt^2`?

We state the complete sharp dichotomy:
- **Part 1 (Existence with explicit `t`-dependent family):** for every orientable smooth
  Riemannian surface with boundary equipped with a Gaussian normal boundary collar atlas, there
  exists a family of smooth Riemannian metrics `g_θ` (`θ ∈ (0, π)`) on `M × ℝ` (jointly `C^∞` in
  `(θ, x, t)` on every chart) satisfying (1), (2), and (3).
- **Part 2 (Obstruction for `t`-invariant metrics):** if `g_θ` is required to be
  `t`-translation-invariant, no such metric exists for any `θ ∈ (0, π) \ {π/2}` even on the flat
  unit disk `D^2 = {x ∈ ℝ^2 | x_0^2 + x_1^2 ≤ 1}` (regardless of the induced metric `h(x)` on the
  slices `D^2 × {t}`).
-/

namespace OMA.S_mo_333343

/-- Partial derivative `∂_i f(x)` on `Fin k → ℝ`. -/
noncomputable def pderiv {k : ℕ} (f : (Fin k → ℝ) → ℝ) (i : Fin k) (x : Fin k → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Symmetric bilinear form check for a `k × k` matrix represented as `Fin k → Fin k → ℝ`. -/
def IsSymm {k : ℕ} (A : Fin k → Fin k → ℝ) : Prop :=
  ∀ i j : Fin k, A i j = A j i

/-- Positive definiteness of a `k × k` matrix `A`. -/
def IsPosDef {k : ℕ} (A : Fin k → Fin k → ℝ) : Prop :=
  ∀ v : Fin k → ℝ, v ≠ 0 → 0 < ∑ i : Fin k, ∑ j : Fin k, v i * A i j * v j

/-- Pullback `J^T G J` of a metric matrix `G` along a Jacobian matrix `J` (`J a i = ∂_i φ^a`). -/
def metricPullback {k : ℕ} (J G : Fin k → Fin k → ℝ) : Fin k → Fin k → ℝ :=
  fun i j => ∑ a : Fin k, ∑ b : Fin k, J a i * G a b * J b j

/-- Jacobian matrix `(Dφ)_x` with entry `(a, i) = ∂_i (φ^a)(x)`. -/
noncomputable def jacobian {k : ℕ} (φ : (Fin k → ℝ) → Fin k → ℝ)
    (x : Fin k → ℝ) : Fin k → Fin k → ℝ :=
  fun a i => pderiv (fun u => φ u a) i x

/-- `2 × 2` determinant of a matrix `J : Fin 2 → Fin 2 → ℝ`. -/
def det2 (J : Fin 2 → Fin 2 → ℝ) : ℝ :=
  J 0 0 * J 1 1 - J 0 1 * J 1 0

/-- Diagonal `2 × 2` matrix `diag(a, b)`. -/
def diag2 (a b : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a
    | ⟨1, _⟩, ⟨1, _⟩ => b
    | _, _ => 0

/-- Block-diagonal `3 × 3` matrix `diag(H, c)` extending a `2 × 2` metric `H` by `c dt^2`. -/
def blockDiag3 (H : Fin 2 → Fin 2 → ℝ) (c : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => H 0 0
    | ⟨0, _⟩, ⟨1, _⟩ => H 0 1
    | ⟨1, _⟩, ⟨0, _⟩ => H 1 0
    | ⟨1, _⟩, ⟨1, _⟩ => H 1 1
    | ⟨2, _⟩, ⟨2, _⟩ => c
    | _, _ => 0

/-- Coordinate lifting of a 2D map `φ` to `φ × id_ℝ` on `Fin 3 → ℝ`. -/
def liftMap3 (φ : (Fin 2 → ℝ) → Fin 2 → ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i =>
    match i with
    | ⟨0, _⟩ => φ (fun j => y j.castSucc) 0
    | ⟨1, _⟩ => φ (fun j => y j.castSucc) 1
    | ⟨2, _⟩ => y 2

/-- Coordinate projection `(x_0, x_1, t) ↦ (x_0, x_1)`. -/
def proj2 (y : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun j => y j.castSucc

/-- Vanishing of the second fundamental form of the horizontal slice `{y_2 = const}` at `x`
with respect to the metric `G`: for every vector `n` `G(x)`-orthogonal to `∂_0, ∂_1`,
`g(∇_{∂_i} ∂_j, n) = 0` for all `i, j ∈ {0, 1}` (by the Koszul formula). -/
def IsSliceTotallyGeodesicAt (G : (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Prop :=
  ∀ n : Fin 3 → ℝ,
    (∑ j : Fin 3, G x 0 j * n j = 0) →
    (∑ j : Fin 3, G x 1 j * n j = 0) →
    ∀ i j : Fin 2,
      ∑ m : Fin 3, n m *
        (pderiv (fun y => G y j.castSucc m) i.castSucc x +
         pderiv (fun y => G y i.castSucc m) j.castSucc x -
         pderiv (fun y => G y i.castSucc j.castSucc) m x) = 0

/-- Constant contact angle `θ` between the horizontal slice `{y_2 = const}` and the vertical
boundary hypersurface `{y · ν = const}` at a boundary point with outward normal direction
`ν : Fin 2 → ℝ`: the unique upward `G`-unit normal `nT` to the slice and outward `G`-unit normal
`nB` to the boundary cylinder satisfy `G(nT, nB) = cos θ`. -/
def HasContactAngleAt (G : Fin 3 → Fin 3 → ℝ) (ν : Fin 2 → ℝ) (θ : ℝ) : Prop :=
  ∃ nT nB : Fin 3 → ℝ,
    (∑ j : Fin 3, G 0 j * nT j = 0) ∧
    (∑ j : Fin 3, G 1 j * nT j = 0) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, nT i * G i j * nT j = 1) ∧
    (0 < nT 2) ∧
    (∑ j : Fin 3, G 2 j * nB j = 0) ∧
    (∀ v : Fin 2 → ℝ, v 0 * ν 0 + v 1 * ν 1 = 0 →
      ∑ i : Fin 2, ∑ j : Fin 3, v i * G i.castSucc j * nB j = 0) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, nB i * G i j * nB j = 1) ∧
    (0 < nB 0 * ν 0 + nB 1 * ν 1) ∧
    ∑ i : Fin 3, ∑ j : Fin 3, nT i * G i j * nB j = Real.cos θ

/-- Smooth orientable Riemannian surface with boundary `(M, g)` presented by a Gaussian normal
boundary collar atlas of width `ε > 0` (collar charts `(p, r) ∈ I_α × (-ε, ε)` with `∂M = {r = 0}`,
`M = {r ≤ 0}`, and `g = a_α(p, r) dp^2 + dr^2`) together with interior charts covering the region
away from the closed `3ε/4`-collar. -/
structure CollaredRiemannianSurface where
  CIdx : Type
  IIdx : Type
  eps : ℝ
  eps_pos : 0 < eps
  collarBase : CIdx → Set ℝ
  collarBase_open : ∀ α, IsOpen (collarBase α)
  collarA : CIdx → (Fin 2 → ℝ) → ℝ
  collarA_smooth : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (collarA α)
    {u : Fin 2 → ℝ | u 0 ∈ collarBase α ∧ |u 1| < eps}
  collarA_pos : ∀ α u, u 0 ∈ collarBase α → |u 1| < eps → 0 < collarA α u
  ccDom : CIdx → CIdx → Set ℝ
  ccDom_open : ∀ α β, IsOpen (ccDom α β)
  ccDom_sub : ∀ α β, ccDom α β ⊆ collarBase α
  ccMap : CIdx → CIdx → ℝ → ℝ
  ccMap_smooth : ∀ α β, ContDiffOn ℝ (⊤ : ℕ∞) (ccMap α β) (ccDom α β)
  ccMap_maps : ∀ α β p, p ∈ ccDom α β → ccMap α β p ∈ collarBase β
  ccMap_deriv_pos : ∀ α β p, p ∈ ccDom α β → 0 < deriv (ccMap α β) p
  ccMetric : ∀ α β p r, p ∈ ccDom α β → |r| < eps →
    collarA α ![p, r] = (deriv (ccMap α β) p) ^ 2 * collarA β ![ccMap α β p, r]
  intDom : IIdx → Set (Fin 2 → ℝ)
  intDom_open : ∀ γ, IsOpen (intDom γ)
  intG : IIdx → (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ
  intG_smooth : ∀ γ, ContDiffOn ℝ (⊤ : ℕ∞) (intG γ) (intDom γ)
  intG_symm : ∀ γ u, u ∈ intDom γ → IsSymm (intG γ u)
  intG_posDef : ∀ γ u, u ∈ intDom γ → IsPosDef (intG γ u)
  iiDom : IIdx → IIdx → Set (Fin 2 → ℝ)
  iiDom_open : ∀ γ δ, IsOpen (iiDom γ δ)
  iiDom_sub : ∀ γ δ, iiDom γ δ ⊆ intDom γ
  iiMap : IIdx → IIdx → (Fin 2 → ℝ) → Fin 2 → ℝ
  iiMap_smooth : ∀ γ δ, ContDiffOn ℝ (⊤ : ℕ∞) (iiMap γ δ) (iiDom γ δ)
  iiMap_maps : ∀ γ δ u, u ∈ iiDom γ δ → iiMap γ δ u ∈ intDom δ
  iiMap_orient : ∀ γ δ u, u ∈ iiDom γ δ → 0 < det2 (jacobian (iiMap γ δ) u)
  iiMetric : ∀ γ δ u, u ∈ iiDom γ δ →
    intG γ u = metricPullback (jacobian (iiMap γ δ) u) (intG δ (iiMap γ δ u))
  ciDom : CIdx → IIdx → Set (Fin 2 → ℝ)
  ciDom_open : ∀ α γ, IsOpen (ciDom α γ)
  ciDom_sub : ∀ α γ, ciDom α γ ⊆
    {u : Fin 2 → ℝ | u 0 ∈ collarBase α ∧ 3 * eps / 4 < |u 1| ∧ |u 1| < eps}
  ciMap : CIdx → IIdx → (Fin 2 → ℝ) → Fin 2 → ℝ
  ciMap_smooth : ∀ α γ, ContDiffOn ℝ (⊤ : ℕ∞) (ciMap α γ) (ciDom α γ)
  ciMap_maps : ∀ α γ u, u ∈ ciDom α γ → ciMap α γ u ∈ intDom γ
  ciMap_orient : ∀ α γ u, u ∈ ciDom α γ → 0 < det2 (jacobian (ciMap α γ) u)
  ciMetric : ∀ α γ u, u ∈ ciDom α γ →
    diag2 (collarA α u) 1 = metricPullback (jacobian (ciMap α γ) u) (intG γ (ciMap α γ u))

/-- Existence of a smooth family of Riemannian metrics `g_θ` (`θ ∈ (0, π)`) on `S × ℝ` whose
horizontal slices `M_t = M × {t}` are totally geodesic, meet `∂M × ℝ` at constant angle `θ`, and
recover the product metric `g + dt^2` at `θ = π / 2`. -/
def HasConstantAngleMetricFamily (S : CollaredRiemannianSurface) : Prop :=
  ∃ (gC : S.CIdx → ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (gI : S.IIdx → ℝ → (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ),
    (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => gC α p.1 p.2)
      {p | p.1 ∈ Set.Ioo 0 Real.pi ∧ p.2 0 ∈ S.collarBase α ∧ |p.2 1| < S.eps}) ∧
    (∀ γ, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 3 → ℝ) => gI γ p.1 p.2)
      {p | p.1 ∈ Set.Ioo 0 Real.pi ∧ proj2 p.2 ∈ S.intDom γ}) ∧
    (∀ α θ y, θ ∈ Set.Ioo 0 Real.pi → y 0 ∈ S.collarBase α → |y 1| < S.eps →
      IsSymm (gC α θ y) ∧ IsPosDef (gC α θ y)) ∧
    (∀ γ θ y, θ ∈ Set.Ioo 0 Real.pi → proj2 y ∈ S.intDom γ →
      IsSymm (gI γ θ y) ∧ IsPosDef (gI γ θ y)) ∧
    (∀ α β θ y, θ ∈ Set.Ioo 0 Real.pi → y 0 ∈ S.ccDom α β → |y 1| < S.eps →
      gC α θ y = metricPullback
        (jacobian (liftMap3 (fun u => ![S.ccMap α β (u 0), u 1])) y)
        (gC β θ (liftMap3 (fun u => ![S.ccMap α β (u 0), u 1]) y))) ∧
    (∀ γ δ θ y, θ ∈ Set.Ioo 0 Real.pi → proj2 y ∈ S.iiDom γ δ →
      gI γ θ y = metricPullback
        (jacobian (liftMap3 (S.iiMap γ δ)) y)
        (gI δ θ (liftMap3 (S.iiMap γ δ) y))) ∧
    (∀ α γ θ y, θ ∈ Set.Ioo 0 Real.pi → proj2 y ∈ S.ciDom α γ →
      gC α θ y = metricPullback
        (jacobian (liftMap3 (S.ciMap α γ)) y)
        (gI γ θ (liftMap3 (S.ciMap α γ) y))) ∧
    (∀ α θ y, θ ∈ Set.Ioo 0 Real.pi → y 0 ∈ S.collarBase α → |y 1| < S.eps →
      IsSliceTotallyGeodesicAt (gC α θ) y) ∧
    (∀ γ θ y, θ ∈ Set.Ioo 0 Real.pi → proj2 y ∈ S.intDom γ →
      IsSliceTotallyGeodesicAt (gI γ θ) y) ∧
    (∀ α θ p t, θ ∈ Set.Ioo 0 Real.pi → p ∈ S.collarBase α →
      HasContactAngleAt (gC α θ ![p, 0, t]) ![0, 1] θ) ∧
    (∀ α y, y 0 ∈ S.collarBase α → |y 1| < S.eps →
      gC α (Real.pi / 2) y = blockDiag3 (diag2 (S.collarA α (proj2 y)) 1) 1) ∧
    (∀ γ y, proj2 y ∈ S.intDom γ →
      gI γ (Real.pi / 2) y = blockDiag3 (S.intG γ (proj2 y)) 1)

/-- Closed unit disk `D^2 = {x ∈ ℝ^2 | x_0^2 + x_1^2 ≤ 1}`. -/
def closedUnitDisk : Set (Fin 2 → ℝ) :=
  {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1}

/-- Obstruction for `t`-translation-invariant metrics: on `D^2 × ℝ`, no smooth `t`-independent
Riemannian metric `G(x)` has totally geodesic horizontal slices meeting `∂D^2 × ℝ` at a constant
angle `θ ∈ (0, π) \ {π / 2}`. -/
def NoTInvariantDiskMetric : Prop :=
  ∀ (U : Set (Fin 2 → ℝ)) (G : (Fin 2 → ℝ) → Fin 3 → Fin 3 → ℝ) (θ : ℝ),
    IsOpen U →
    closedUnitDisk ⊆ U →
    ContDiffOn ℝ (⊤ : ℕ∞) G U →
    (∀ x ∈ U, IsSymm (G x) ∧ IsPosDef (G x)) →
    θ ∈ Set.Ioo 0 Real.pi →
    (∀ x ∈ closedUnitDisk, ∀ t : ℝ,
      IsSliceTotallyGeodesicAt (fun y => G (proj2 y)) ![x 0, x 1, t]) →
    (∀ x : Fin 2 → ℝ, x 0 ^ 2 + x 1 ^ 2 = 1 → HasContactAngleAt (G x) x θ) →
    θ = Real.pi / 2

/-- Main theorem for MO 333343:
1. Allowing `t`-dependence, every orientable collared smooth Riemannian surface with boundary
   admits an explicit smooth family `g_θ` (`θ ∈ (0, π)`) on `M × ℝ` with totally geodesic slices,
   constant boundary contact angle `θ`, and `g_{π/2} = g + dt^2`.
2. Requiring `t`-translation-invariance, no such metric exists for `θ ≠ π / 2` even on the unit
   disk `D^2`. -/
theorem main :
    (∀ S : CollaredRiemannianSurface, HasConstantAngleMetricFamily S) ∧
    NoTInvariantDiskMetric := by
  sorry

end OMA.S_mo_333343

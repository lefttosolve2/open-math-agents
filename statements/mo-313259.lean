import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Is this a 2-cyclic cocycle? Does it have a nontrivial geometric interpretation?

Source: https://mathoverflow.net/questions/313259

For a closed (compact without boundary) oriented smooth regular surface `S` in `ℝ³` with unit
Gauss normal map `N = (f, g, h) : S → S²`, induced Riemannian metric, Hodge star `*`, and
codifferential `d* = -* d *` on `2`-forms, we consider the trilinear functional on `Ω²(S)` given by
`τ(α, β, γ) = ∫_S (*α) (d* β) ∧ (d* γ)`,
where `Ω²(S)` carries the commutative `ℝ`-algebra structure transported from `Ω⁰(S) = C^∞(S)` via
the Hodge star isomorphism `* : Ω⁰(S) → Ω²(S)` (following A. Connes, Noncommutative Geometry,
p. 20, where the fundamental 2-cyclic cocycle on a closed oriented surface is
`∫_S f dg ∧ dh`).

We formalize both questions verbatim:
1. `τ` is a `2`-cyclic cocycle on `Ω²(S)` (trilinear, cyclic `τ(β, γ, α) = τ(α, β, γ)`, and
   Hochschild `2`-cocycle `bτ = 0`), matching `∫_S f dg ∧ dh` under `* : Ω⁰(S) ≃ Ω²(S)`.
2. Evaluating `τ(*f, *g, *h)` on the components of the Gauss normal map `N = (f, g, h) : S → S²`
   yields one-third of the total Gaussian curvature `(1 / 3) ∫_S K dA`, equivalently
   `(1 / 3) ∫_S N* ω_{S²}`, and equals `(4π / 3) deg(N)` for every regular value `y ∈ S²` of `N`.
   On the unit sphere `S²` this gives `4π / 3 ≠ 0`, and `τ` is not a Hochschild `2`-coboundary
   (hence defines a nontrivial class in both Hochschild and cyclic cohomology of `Ω²(S²)`).
-/

namespace OMA.S_mo_313259

/-- Ambient plane `ℝ²` used for local surface parametrizations. -/
abbrev R2 : Type := ℝ × ℝ

/-- Ambient Euclidean space `ℝ³`. -/
abbrev R3 : Type := Fin 3 → ℝ

/-- Standard Euclidean dot product on `ℝ³`. -/
def dot3 (u v : R3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard cross product on `ℝ³`. -/
def cross3 (u v : R3) : R3
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Standard oriented determinant (scalar triple product) `det(u, v, w) = u · (v × w)` on `ℝ³`. -/
def det3 (u v w : R3) : ℝ :=
  dot3 u (cross3 v w)

/-- Orthogonal projection of `v ∈ ℝ³` onto the plane perpendicular to a unit vector `n`. -/
def projT (n v : R3) : R3 :=
  v - dot3 n v • n

/-- Standard basis vector `e_i` of `ℝ³`. -/
def eb (i : Fin 3) : R3 :=
  fun j => if i = j then 1 else 0

/-- A local smooth positively oriented regular parametrization of a surface `S ⊆ ℝ³`
compatible with a unit normal vector field `N`. -/
structure OrientedChart (S : Set R3) (N : R3 → R3) where
  domain : Set R2
  isOpen_domain : IsOpen domain
  map : R2 → R3
  contDiff_map : ContDiffOn ℝ (⊤ : ℕ∞) map domain
  mapsTo_S : Set.MapsTo map domain S
  injOn : Set.InjOn map domain
  isOpen_image : IsOpen {p : S | p.1 ∈ map '' domain}
  inv_cont : ∀ u ∈ domain, ∀ ε > 0, ∃ δ > 0, ∀ v ∈ domain,
    ‖map v - map u‖ < δ → ‖v - u‖ < ε
  normal_perp_e1 : ∀ u ∈ domain, dot3 (N (map u)) (fderiv ℝ map u (1, 0)) = 0
  normal_perp_e2 : ∀ u ∈ domain, dot3 (N (map u)) (fderiv ℝ map u (0, 1)) = 0
  det_pos : ∀ u ∈ domain,
    0 < det3 (N (map u)) (fderiv ℝ map u (1, 0)) (fderiv ℝ map u (0, 1))

/-- A closed (compact without boundary) oriented smooth regular embedded surface in `ℝ³`,
specified by its carrier set and Gauss unit normal map `N : S → S²`. -/
structure ClosedOrientedSurface where
  carrier : Set R3
  isCompact : IsCompact carrier
  normal : R3 → R3
  normal_unit : ∀ p ∈ carrier, dot3 (normal p) (normal p) = 1
  has_chart : ∀ p ∈ carrier, ∃ c : OrientedChart carrier normal, p ∈ c.map '' c.domain

/-- Smooth `0`-forms (`C^∞(S)`) on a closed oriented surface `S ⊆ ℝ³`. -/
def IsSmooth0Form (S : ClosedOrientedSurface) (f : R3 → ℝ) : Prop :=
  ∀ c : OrientedChart S.carrier S.normal,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => f (c.map u)) c.domain

/-- Smooth `2`-forms `Ω²(S)` on `S`, represented pointwise as alternating bilinear forms on
`T_p S = (N(p))ᗮ` extended by zero in the normal direction `N(p)`. -/
def IsSmooth2Form (S : ClosedOrientedSurface) (α : R3 → R3 → R3 → ℝ) : Prop :=
  (∀ p ∈ S.carrier, ∀ v₁ v₂ w, α p (v₁ + v₂) w = α p v₁ w + α p v₂ w) ∧
  (∀ p ∈ S.carrier, ∀ (a : ℝ) v w, α p (a • v) w = a * α p v w) ∧
  (∀ p ∈ S.carrier, ∀ v w₁ w₂, α p v (w₁ + w₂) = α p v w₁ + α p v w₂) ∧
  (∀ p ∈ S.carrier, ∀ (a : ℝ) v w, α p v (a • w) = a * α p v w) ∧
  (∀ p ∈ S.carrier, ∀ v, α p v v = 0) ∧
  (∀ p ∈ S.carrier, ∀ w, α p (S.normal p) w = 0) ∧
  (∀ c : OrientedChart S.carrier S.normal,
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => α (c.map u) (fderiv ℝ c.map u (1, 0)) (fderiv ℝ c.map u (0, 1))) c.domain)

/-- Pointwise agreement of `0`-forms on `S`. -/
def EqOn0 (S : ClosedOrientedSurface) (f g : R3 → ℝ) : Prop :=
  ∀ p ∈ S.carrier, f p = g p

/-- Pointwise agreement of `2`-forms on `S`. -/
def EqOn2 (S : ClosedOrientedSurface) (α β : R3 → R3 → R3 → ℝ) : Prop :=
  ∀ p ∈ S.carrier, ∀ v w, α p v w = β p v w

/-- Standard induced Riemannian area `2`-form `dA_p(v, w) = det(N(p), v, w)` on `S`. -/
def areaForm (S : ClosedOrientedSurface) (p v w : R3) : ℝ :=
  det3 (S.normal p) v w

/-- Standard area `2`-form `ω_{S²} = x dy ∧ dz + y dz ∧ dx + z dx ∧ dy` on `S² ⊆ ℝ³`. -/
def sphereAreaForm (x v w : R3) : ℝ :=
  det3 x v w

/-- Hodge star `* : Ω⁰(S) → Ω²(S)`, sending `f` to `f dA`. -/
def hodge0 (S : ClosedOrientedSurface) (f : R3 → ℝ) (p v w : R3) : ℝ :=
  f p * areaForm S p v w

/-- Hodge star `* : Ω²(S) → Ω⁰(S)`, characterized by `α = (*α) dA` on `T_p S`. -/
def hodge2 (S : ClosedOrientedSurface) (α : R3 → R3 → R3 → ℝ) (p : R3) : ℝ :=
  S.normal p 0 * α p (projT (S.normal p) (eb 1)) (projT (S.normal p) (eb 2)) +
  S.normal p 1 * α p (projT (S.normal p) (eb 2)) (projT (S.normal p) (eb 0)) +
  S.normal p 2 * α p (projT (S.normal p) (eb 0)) (projT (S.normal p) (eb 1))

/-- Hodge star `* : Ω¹(S) → Ω¹(S)`, given by `(*θ)_p(v) = -θ_p(N(p) × v)`, so
`θ ∧ (*η) = ⟨θ, η⟩ dA` on `T_p S`. -/
def hodge1 (S : ClosedOrientedSurface) (θ : R3 → R3 → ℝ) (p v : R3) : ℝ :=
  -(θ p (cross3 (S.normal p) v))

/-- Exterior derivative `d : Ω⁰(S) → Ω¹(S)`, evaluated via local oriented charts and vanishing
in the normal direction `N(p)`. -/
noncomputable def extDeriv0 (S : ClosedOrientedSurface) (f : R3 → ℝ) (p v : R3) : ℝ :=
  Classical.epsilon (fun r : ℝ =>
    ∃ (c : OrientedChart S.carrier S.normal) (u w : R2),
      u ∈ c.domain ∧ c.map u = p ∧
      fderiv ℝ c.map u w = projT (S.normal p) v ∧
      fderiv ℝ (fun t => f (c.map t)) u w = r)

/-- Codifferential `d* = -* d * : Ω²(S) → Ω¹(S)` in dimension `2`. -/
noncomputable def codiff2 (S : ClosedOrientedSurface) (β : R3 → R3 → R3 → ℝ) (p v : R3) : ℝ :=
  -(hodge1 S (extDeriv0 S (hodge2 S β)) p v)

/-- Wedge product `θ ∧ η` of two `1`-forms on `S`. -/
def wedge1 (θ η : R3 → R3 → ℝ) (p v w : R3) : ℝ :=
  θ p v * η p w - θ p w * η p v

/-- Pointwise addition of `2`-forms. -/
def add2 (α β : R3 → R3 → R3 → ℝ) (p v w : R3) : ℝ :=
  α p v w + β p v w

/-- Pointwise scalar multiplication of `2`-forms. -/
def smul2 (a : ℝ) (α : R3 → R3 → R3 → ℝ) (p v w : R3) : ℝ :=
  a * α p v w

/-- Commutative `ℝ`-algebra multiplication on `Ω²(S)` induced via the Hodge star isomorphism
`* : Ω⁰(S) → Ω²(S)`: `α · β = *((∗α)(∗β))`. -/
def mul2 (S : ClosedOrientedSurface) (α β : R3 → R3 → R3 → ℝ) : R3 → R3 → R3 → ℝ :=
  hodge0 S (fun p => hodge2 S α p * hodge2 S β p)

/-- Differential `dF_p : T_p S → ℝ³` of a smooth map `F : S → ℝ³`. -/
noncomputable def diffMap (S : ClosedOrientedSurface) (F : R3 → R3) (p v : R3) : R3 :=
  fun i => extDeriv0 S (fun q => F q i) p v

/-- Pullback `F* ω` of a `2`-form `ω` along a map `F : S → ℝ³`. -/
noncomputable def pullback2 (S : ClosedOrientedSurface) (F : R3 → R3)
    (ω : R3 → R3 → R3 → ℝ) (p v w : R3) : ℝ :=
  ω (F p) (diffMap S F p v) (diffMap S F p w)

/-- Gaussian curvature `K(p) = det(dN_p)` of `S` at `p ∈ S`, satisfying
`det(N(p), d(N ∘ c)_u(e₁), d(N ∘ c)_u(e₂)) = K(p) det(N(p), dc_u(e₁), dc_u(e₂))`. -/
noncomputable def gaussCurvature (S : ClosedOrientedSurface) (p : R3) : ℝ :=
  Classical.epsilon (fun k : ℝ =>
    ∃ (c : OrientedChart S.carrier S.normal) (u : R2),
      u ∈ c.domain ∧ c.map u = p ∧
      det3 (S.normal p)
        (fderiv ℝ (fun t => S.normal (c.map t)) u (1, 0))
        (fderiv ℝ (fun t => S.normal (c.map t)) u (0, 1)) =
      k * det3 (S.normal p)
        (fderiv ℝ c.map u (1, 0))
        (fderiv ℝ c.map u (0, 1)))

/-- Relation asserting that `I` is the oriented surface integral `∫_S ω` computed against every
finite smooth partition of unity subordinate to oriented charts covering `S`. -/
def IsSurfaceIntegral (S : ClosedOrientedSurface) (ω : R3 → R3 → R3 → ℝ) (I : ℝ) : Prop :=
  ∀ (k : ℕ) (c : Fin k → OrientedChart S.carrier S.normal) (ρ : Fin k → R3 → ℝ),
    (∀ i, IsSmooth0Form S (ρ i)) →
    (∀ i, ∃ K : Set R2, IsCompact K ∧ K ⊆ (c i).domain ∧
      ∀ p ∈ S.carrier, ρ i p ≠ 0 → p ∈ (c i).map '' K) →
    (∀ p ∈ S.carrier, ∑ i : Fin k, ρ i p = 1) →
    I = ∑ i : Fin k, ∫ u : R2 in (c i).domain,
      ρ i ((c i).map u) *
        ω ((c i).map u) (fderiv ℝ (c i).map u (1, 0)) (fderiv ℝ (c i).map u (0, 1))

/-- The oriented surface integral `∫_S ω` of a smooth `2`-form on `S`. -/
noncomputable def surfaceIntegral (S : ClosedOrientedSurface) (ω : R3 → R3 → R3 → ℝ) : ℝ :=
  Classical.epsilon (IsSurfaceIntegral S ω)

/-- The trilinear functional `τ(α, β, γ) = ∫_S (*α) (d* β) ∧ (d* γ)` on `Ω²(S)`
from MathOverflow 313259. -/
noncomputable def tau (S : ClosedOrientedSurface)
    (α β γ : R3 → R3 → R3 → ℝ) : ℝ :=
  surfaceIntegral S (fun p v w => hodge2 S α p * wedge1 (codiff2 S β) (codiff2 S γ) p v w)

/-- Connes' fundamental `2`-cyclic cocycle `φ(f, g, h) = ∫_S f dg ∧ dh` on `C^∞(S)`. -/
noncomputable def connesCocycle (S : ClosedOrientedSurface) (f g h : R3 → ℝ) : ℝ :=
  surfaceIntegral S (fun p v w => f p * wedge1 (extDeriv0 S g) (extDeriv0 S h) p v w)

/-- A functional `T` on `Ω²(S)` is a `2`-cyclic cocycle (over `ℝ`, for the algebra structure
`mul2 S`) if it is well-defined up to equality on `S`, `ℝ`-trilinear, cyclic
`T(β, γ, α) = T(α, β, γ)`, and a Hochschild `2`-cocycle `bT = 0`. -/
def IsCyclic2Cocycle (S : ClosedOrientedSurface)
    (T : (R3 → R3 → R3 → ℝ) → (R3 → R3 → R3 → ℝ) → (R3 → R3 → R3 → ℝ) → ℝ) : Prop :=
  (∀ α₁ α₂ β₁ β₂ γ₁ γ₂,
    IsSmooth2Form S α₁ → IsSmooth2Form S β₁ → IsSmooth2Form S γ₁ →
    EqOn2 S α₁ α₂ → EqOn2 S β₁ β₂ → EqOn2 S γ₁ γ₂ →
    T α₁ β₁ γ₁ = T α₂ β₂ γ₂) ∧
  (∀ α₁ α₂ β γ, IsSmooth2Form S α₁ → IsSmooth2Form S α₂ → IsSmooth2Form S β →
    IsSmooth2Form S γ → T (add2 α₁ α₂) β γ = T α₁ β γ + T α₂ β γ) ∧
  (∀ (a : ℝ) α β γ, IsSmooth2Form S α → IsSmooth2Form S β → IsSmooth2Form S γ →
    T (smul2 a α) β γ = a * T α β γ) ∧
  (∀ α β₁ β₂ γ, IsSmooth2Form S α → IsSmooth2Form S β₁ → IsSmooth2Form S β₂ →
    IsSmooth2Form S γ → T α (add2 β₁ β₂) γ = T α β₁ γ + T α β₂ γ) ∧
  (∀ (a : ℝ) α β γ, IsSmooth2Form S α → IsSmooth2Form S β → IsSmooth2Form S γ →
    T α (smul2 a β) γ = a * T α β γ) ∧
  (∀ α β γ₁ γ₂, IsSmooth2Form S α → IsSmooth2Form S β → IsSmooth2Form S γ₁ →
    IsSmooth2Form S γ₂ → T α β (add2 γ₁ γ₂) = T α β γ₁ + T α β γ₂) ∧
  (∀ (a : ℝ) α β γ, IsSmooth2Form S α → IsSmooth2Form S β → IsSmooth2Form S γ →
    T α β (smul2 a γ) = a * T α β γ) ∧
  (∀ α β γ, IsSmooth2Form S α → IsSmooth2Form S β → IsSmooth2Form S γ →
    T β γ α = T α β γ) ∧
  (∀ α₀ α₁ α₂ α₃,
    IsSmooth2Form S α₀ → IsSmooth2Form S α₁ → IsSmooth2Form S α₂ → IsSmooth2Form S α₃ →
    T (mul2 S α₀ α₁) α₂ α₃ - T α₀ (mul2 S α₁ α₂) α₃ +
    T α₀ α₁ (mul2 S α₂ α₃) - T (mul2 S α₃ α₀) α₁ α₂ = 0)

/-- `T` is a Hochschild `2`-coboundary on `(Ω²(S), mul2 S)`. -/
def IsHochschild2Coboundary (S : ClosedOrientedSurface)
    (T : (R3 → R3 → R3 → ℝ) → (R3 → R3 → R3 → ℝ) → (R3 → R3 → R3 → ℝ) → ℝ) : Prop :=
  ∃ ψ : (R3 → R3 → R3 → ℝ) → (R3 → R3 → R3 → ℝ) → ℝ,
    (∀ α₁ α₂ β₁ β₂, IsSmooth2Form S α₁ → IsSmooth2Form S β₁ →
      EqOn2 S α₁ α₂ → EqOn2 S β₁ β₂ → ψ α₁ β₁ = ψ α₂ β₂) ∧
    (∀ α β γ, IsSmooth2Form S α → IsSmooth2Form S β → IsSmooth2Form S γ →
      T α β γ = ψ (mul2 S α β) γ - ψ α (mul2 S β γ) + ψ (mul2 S γ α) β)

/-- A point `y ∈ S²` is a regular value of the Gauss normal map `N : S → S²` if `K(p) ≠ 0`
at every `p ∈ S` with `N(p) = y`. -/
def IsRegularGaussValue (S : ClosedOrientedSurface) (y : R3) : Prop :=
  dot3 y y = 1 ∧ ∀ p ∈ S.carrier, S.normal p = y → gaussCurvature S p ≠ 0

/-- Smooth mapping degree of the Gauss normal map `N : S → S²` at a regular value `y ∈ S²`,
summing local orientation signs `sgn(det dN_p) = sgn(K(p))` over the fiber `N⁻¹(y) ∩ S`. -/
noncomputable def gaussDegree (S : ClosedOrientedSurface) (y : R3) : ℤ :=
  ∑ᶠ p : {p : R3 // p ∈ S.carrier ∧ S.normal p = y},
    if 0 < gaussCurvature S p.1 then (1 : ℤ) else -1

/-- Main theorem settling MathOverflow 313259:
For every closed oriented smooth regular surface `S ⊆ ℝ³` with Gauss normal map
`N = (f, g, h) : S → S²`:
1. Surface integration is uniquely determined by partitions of unity, and `* : Ω⁰(S) → Ω²(S)`
   and `* : Ω²(S) → Ω⁰(S)` are mutual inverses identifying `τ(*f, *g, *h)` with Connes'
   fundamental `2`-cyclic cocycle `∫_S f dg ∧ dh`.
2. `τ(α, β, γ) = ∫_S (*α) (d* β) ∧ (d* γ)` is a `2`-cyclic cocycle on `(Ω²(S), mul2 S)`.
3. For `α = *f, β = *g, γ = *h`, `τ(*f, *g, *h)` equals one-third of the total Gaussian curvature
   `(1 / 3) ∫_S K dA`, equivalently `(1 / 3) ∫_S N* ω_{S²}`, and equals `(4π / 3) deg(N, y)` for
   every regular value `y ∈ S²` of `N` (with finite fiber `N⁻¹(y) ∩ S`).
4. For the unit sphere `S²` with outward normal, `S²` is a closed oriented smooth surface,
   `τ(*f, *g, *h) = 4π / 3 ≠ 0`, and `τ` is not a Hochschild `2`-coboundary (hence nontrivial in
   both `HH²(Ω²(S²))` and `HC²(Ω²(S²))`). -/
theorem main :
    (∀ (S : ClosedOrientedSurface) (ω : R3 → R3 → R3 → ℝ),
      IsSmooth2Form S ω → ∃! I : ℝ, IsSurfaceIntegral S ω I) ∧
    (∀ (S : ClosedOrientedSurface) (f : R3 → ℝ),
      IsSmooth0Form S f →
        IsSmooth2Form S (hodge0 S f) ∧ EqOn0 S (hodge2 S (hodge0 S f)) f) ∧
    (∀ (S : ClosedOrientedSurface) (α : R3 → R3 → R3 → ℝ),
      IsSmooth2Form S α →
        IsSmooth0Form S (hodge2 S α) ∧ EqOn2 S (hodge0 S (hodge2 S α)) α) ∧
    (∀ (S : ClosedOrientedSurface) (f g h : R3 → ℝ),
      IsSmooth0Form S f → IsSmooth0Form S g → IsSmooth0Form S h →
        tau S (hodge0 S f) (hodge0 S g) (hodge0 S h) = connesCocycle S f g h) ∧
    (∀ (S : ClosedOrientedSurface), IsCyclic2Cocycle S (tau S)) ∧
    (∀ (S : ClosedOrientedSurface),
      let f : R3 → ℝ := fun p => S.normal p 0
      let g : R3 → ℝ := fun p => S.normal p 1
      let h : R3 → ℝ := fun p => S.normal p 2
      IsSmooth0Form S f ∧ IsSmooth0Form S g ∧ IsSmooth0Form S h ∧
      tau S (hodge0 S f) (hodge0 S g) (hodge0 S h) =
        (1 / 3 : ℝ) * surfaceIntegral S (fun p v w => gaussCurvature S p * areaForm S p v w) ∧
      tau S (hodge0 S f) (hodge0 S g) (hodge0 S h) =
        (1 / 3 : ℝ) * surfaceIntegral S (pullback2 S S.normal sphereAreaForm) ∧
      ∀ y : R3, IsRegularGaussValue S y →
        Set.Finite {p : R3 | p ∈ S.carrier ∧ S.normal p = y} ∧
        tau S (hodge0 S f) (hodge0 S g) (hodge0 S h) =
          (4 * Real.pi / 3 : ℝ) * (gaussDegree S y : ℝ)) ∧
    (∃ S : ClosedOrientedSurface,
      S.carrier = {p : R3 | dot3 p p = 1} ∧
      (∀ p ∈ S.carrier, S.normal p = p) ∧
      tau S (hodge0 S (fun p => p 0)) (hodge0 S (fun p => p 1)) (hodge0 S (fun p => p 2)) =
        4 * Real.pi / 3 ∧
      ¬ IsHochschild2Coboundary S (tau S)) := by
  sorry

end OMA.S_mo_313259

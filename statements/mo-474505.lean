import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Additive characters from coarse quotient maps

Source: https://mathoverflow.net/questions/474505
Author: Narutaka OZAWA

For a finitely generated amenable group `G`, a coarse quotient map `q : G → ℝ` with associated
bounded `1`-cocycle `σ : G → ℓ^∞(G)` defined by `σ(s)(x) = q(x) - q(s⁻¹ x)`, and an extremal
left-invariant mean `ν` on `ℓ^∞(G)` with induced GNS representation on `L^2(ν)`, is the class
`[σ]` always nonzero in the reduced cohomology `H̄^1(G, L^2(ν))`?
-/

namespace OMA.S_mo_474505

/-- A finite subset `S` of a group `G` is a symmetric generating set if it is closed under
inversion and generates `G`. -/
def IsSymmGenSet {G : Type} [Group G] (S : Finset G) : Prop :=
  (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤

/-- Word length of `g ∈ G` with respect to a finite subset `S ⊆ G`. -/
noncomputable def wordLength {G : Type} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = n ∧ l.prod = g}

/-- The left-invariant word metric `d(x, y) = |x⁻¹ y|_S` on `G`. -/
noncomputable def leftWordDist {G : Type} [Group G] (S : Finset G) (x y : G) : ℝ :=
  (wordLength S (x⁻¹ * y) : ℝ)

/-- A map `q : X → ℝ` from a space equipped with distance `d` is a coarse quotient map if there
exists `K > 0` such that for every `R > 0` there exists `T > 0` such that at every `x ∈ X`, the
image `q(B(x, R))` lies in `B(q(x), T)` and `B(q(x), R)` lies in the `K`-neighborhood of
`q(B(x, T))`. -/
def IsCoarseQuotient {X : Type} (d : X → X → ℝ) (q : X → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∃ T : ℝ, 0 < T ∧ ∀ x : X,
    (∀ y : X, d x y ≤ R → |q y - q x| ≤ T) ∧
    (∀ r : ℝ, |r - q x| ≤ R → ∃ y : X, d x y ≤ T ∧ |r - q y| ≤ K)

/-- The real Banach space `ℓ^∞(G)` of bounded real-valued functions on `G`. -/
abbrev BoundedFunc (G : Type) : Type :=
  lp (fun _ : G => ℝ) ⊤

/-- The constant function `1` in `ℓ^∞(G)`. -/
noncomputable def constOne (G : Type) : BoundedFunc G :=
  ⟨fun _ => 1, memℓp_infty ⟨1, Set.forall_mem_range.2 fun _ => le_of_eq norm_one⟩⟩

/-- Pointwise multiplication on `ℓ^∞(G)`. -/
noncomputable def pointwiseMul {G : Type} (f g : BoundedFunc G) : BoundedFunc G :=
  ⟨fun x => f x * g x, memℓp_infty ⟨‖f‖ * ‖g‖, Set.forall_mem_range.2 fun x =>
    (norm_mul (f x) (g x)).trans_le (mul_le_mul
      (lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero g x)
      (norm_nonneg (g x)) (norm_nonneg f))⟩⟩

/-- Left regular translation `(s · f)(x) = f(s⁻¹ x)` on `ℓ^∞(G)`. -/
noncomputable def leftShift {G : Type} [Group G] (s : G) (f : BoundedFunc G) : BoundedFunc G :=
  ⟨fun x => f (s⁻¹ * x), memℓp_infty ⟨‖f‖, Set.forall_mem_range.2 fun x =>
    lp.norm_apply_le_norm ENNReal.top_ne_zero f (s⁻¹ * x)⟩⟩

/-- A linear functional `ν : ℓ^∞(G) → ℝ` is a left-invariant mean if it is positive, sends `1` to
`1`, and is invariant under left translation. -/
def IsInvariantMean {G : Type} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) : Prop :=
  (∀ f : BoundedFunc G, (∀ x : G, 0 ≤ f x) → 0 ≤ ν f) ∧
  ν (constOne G) = 1 ∧
  ∀ (s : G) (f : BoundedFunc G), ν (leftShift s f) = ν f

/-- A discrete group `G` is amenable if `ℓ^∞(G)` admits a left-invariant mean. -/
def IsAmenable (G : Type) [Group G] : Prop :=
  ∃ ν : BoundedFunc G →ₗ[ℝ] ℝ, IsInvariantMean ν

/-- An extremal left-invariant mean is an extreme point of the convex set of left-invariant means
on `ℓ^∞(G)`. -/
def IsExtremalMean {G : Type} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) : Prop :=
  ν ∈ Set.extremePoints ℝ {μ : BoundedFunc G →ₗ[ℝ] ℝ | IsInvariantMean μ}

/-- Boundedness of the displacement functions `x ↦ q(x) - q(s⁻¹ x)` for every `s ∈ G`. -/
def IsCocycleBounded {G : Type} [Group G] (q : G → ℝ) : Prop :=
  ∀ s : G, BddAbove (Set.range fun x : G => ‖q x - q (s⁻¹ * x)‖)

/-- The `1`-cocycle `σ : G → ℓ^∞(G)` defined by `σ(s)(x) = q(x) - q(s⁻¹ x)`. -/
noncomputable def coarseCocycle {G : Type} [Group G] (q : G → ℝ) (hq : IsCocycleBounded q)
    (s : G) : BoundedFunc G :=
  ⟨fun x => q x - q (s⁻¹ * x), memℓp_infty (hq s)⟩

/-- A Gelfand-Naimark-Segal (GNS) real Hilbert space representation `L^2(ν)` associated with a
left-invariant mean `ν` on `ℓ^∞(G)`. -/
structure GNSRepresentation {G : Type} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) : Type 1 where
  /-- Underlying complete real inner product space `L^2(ν)`. -/
  H : Type
  /-- Normed additive group instance on `H`. -/
  instNormed : NormedAddCommGroup H
  /-- Real inner product space instance on `H`. -/
  instInner : InnerProductSpace ℝ H
  /-- Completeness of `H`. -/
  instComplete : CompleteSpace H
  /-- Canonical linear map `ℓ^∞(G) → L^2(ν)`. -/
  embed : BoundedFunc G →ₗ[ℝ] H
  /-- Density of the image of `ℓ^∞(G)` in `L^2(ν)`. -/
  dense_embed : DenseRange embed
  /-- GNS inner product identity `⟪embed f, embed g⟫ = ν(f g)`. -/
  inner_embed : ∀ f g : BoundedFunc G,
    @inner ℝ H instInner.toInner (embed f) (embed g) = ν (pointwiseMul f g)
  /-- Orthogonal representation of `G` on `L^2(ν)`. -/
  act : G → H →ₗᵢ[ℝ] H
  /-- Identity element acts trivially. -/
  act_one : ∀ ξ : H, act 1 ξ = ξ
  /-- Multiplicativity of the action. -/
  act_mul : ∀ (s t : G) (ξ : H), act (s * t) ξ = act s (act t ξ)
  /-- Equivariance of `embed` with respect to `leftShift`. -/
  act_embed : ∀ (s : G) (f : BoundedFunc G), act s (embed f) = embed (leftShift s f)

/-- Vanishing of a `1`-cocycle `σ : G → ℓ^∞(G)` in the reduced cohomology `H̄^1(G, L^2(ν))`, meaning
that `σ` lies in the pointwise-convergence closure of the `1`-coboundaries `s ↦ ξ - s · ξ`. -/
def IsReducedCoboundaryInGNS {G : Type} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R : GNSRepresentation ν) (σ : G → BoundedFunc G) : Prop :=
  let _ : NormedAddCommGroup R.H := R.instNormed
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ ξ : R.H, ∀ s ∈ F, ‖R.embed (σ s) - (ξ - R.act s ξ)‖ < ε

theorem main :
    ∀ (G : Type) [Group G] (S : Finset G), IsSymmGenSet S → IsAmenable G →
      ∀ (q : G → ℝ), IsCoarseQuotient (leftWordDist S) q →
        ∀ (hq : IsCocycleBounded q) (ν : BoundedFunc G →ₗ[ℝ] ℝ), IsExtremalMean ν →
          ∀ (R : GNSRepresentation ν), ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq) := by
  sorry

end OMA.S_mo_474505

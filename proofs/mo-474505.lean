import OMAStatements.S_mo_474505
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Additive Characters and Reduced Cohomology from Coarse Quotient Maps

We resolve MathOverflow question 474505 (Narutaka Ozawa, 2024) by disproving both questions (1)
and (2), giving a complete three-phase classification of all extremal left-invariant means for
our lamplighter coarse quotient map, and proving sharp positive converse theorems governing
finitely generated groups of at most quadratic growth and finitely generated commutative groups.

Given a finitely generated amenable group `G`, a coarse quotient map `q : G → ℝ` in the sense of
Bates-Johnson-Lindenstrauss-Preiss-Schechtman (1999) and Zhang (2015), its bounded `1`-cocycle
`σ : G → ℓ^∞(G)` defined by `σ(s)(x) = q(x) - q(s⁻¹ x)`, and an extremal left-invariant mean
`ν` on `ℓ^∞(G)` with induced Gelfand-Naimark-Segal (GNS) orthogonal `G`-representation on the
complete real Hilbert space `L^2(ν)`, Ozawa asked:
* (1) Is the class `[σ]` always nonzero in the reduced cohomology `H̄^1(G, L^2(ν))`?
* (2) Is the additive character `ν ∘ σ : G → ℝ` always nonzero on `G`?

## Main results

* `Mathoverflow474505.gnsRepresentation_nonempty_and_unique`: every left-invariant mean `ν` on
  `ℓ^∞(G)` admits a complete real Hilbert space GNS representation `L^2(ν)`, unique up to
  `G`-equivariant linear isometric isomorphism, and both unreduced and reduced `1`-coboundary
  vanishing are independent of the chosen realization.
* `Mathoverflow474505.character_nonzero_implies_reduced_nonzero`: if `ν ∘ σ ≠ 0`, then `[σ] ≠ 0`
  in `H̄^1(G, L^2(ν))`, with the quantitative bound `|(ν ∘ σ)(s)| ≤ ‖σ(s) - (ξ - s • ξ)‖`.
* `Mathoverflow474505.mathoverflow_474505`: on the `2`-generated metabelian amenable lamplighter
  group `(ℤ/3ℤ) ≀ ℤ`, a drift-toward-zero Bass-Serre folding map `q : G → ℝ` is `1`-Lipschitz and
  exact `2`-co-Lipschitz onto `ℤ` (hence a coarse quotient map with constant `K = 1/2` for the
  right-invariant word metric, for which every coarse quotient has bounded `σ`) and admits an
  extremal left-invariant mean `ν` for which `σ` is an exact `1`-coboundary in `L^2(ν)` (with
  unique zero-mean primitive of norm `2` and `‖σ(t)‖^2 = 8/9 > 0`), hence vanishes in both
  `H^1(G, L^2(ν))` and `H̄^1(G, L^2(ν))`, and satisfies `ν ∘ σ = 0` while remaining nontrivial in
  `H^1(G, ℓ^∞(G))`.
* `Mathoverflow474505.mathoverflow_474505_simultaneous_left_right`: on `(ℤ/3ℤ × ℤ/3ℤ) ≀ ℤ`,
  combining left and right Bass-Serre folds yields a single map `Q : G → ℝ` that is simultaneously
  a coarse quotient map for both the left-invariant and right-invariant word metrics with bounded
  cocycle `σ`, and an extremal left-invariant mean `ν` on which `σ` is a nonzero exact
  `1`-coboundary in `L^2(ν)` (hence `[σ] = 0` in `H^1` and `H̄^1`) and `ν ∘ σ = 0`.
* `Mathoverflow474505.mathoverflow_474505_torsionFree`: lifting `Q` to the torsion-free metabelian
  amenable wreath product `(ℤ × ℤ) ≀ ℤ` gives a torsion-free simultaneous counterexample to both
  (1) and (2) under both left-invariant and right-invariant word metrics.
* `Mathoverflow474505.not_mathoverflow_474505`: unconditional disproof of Question (1) (and hence
  of Question (2)) under the left-invariant word metric, and simultaneously under the
  right-invariant word metric.
* `Mathoverflow474505.lamplighter_invariantMean_law_and_trichotomy`: exact birth-death stationary
  law `ν(1_{q=m}) = 2^{-|m|} ν(1_{q=0})`, mass balance `3 p₀ + r₊ + r₋ = 1`, character identity
  `(ν ∘ σ)(t) = (r₊ - r₋) / 3`, and complete three-phase trichotomy of all extremal left-invariant
  means on `((ℤ/3ℤ) ≀ ℤ, q)`, with all three extremal phases proved nonempty.
* `Mathoverflow474505.dihedralProd_universal_separation`: on the virtually abelian group
  `D_∞ × D_∞`, `q((m, ε₁), (n, ε₂)) = |m| - |n|` is a simultaneous left/right coarse quotient map
  for which every left-invariant mean (including every extremal one) satisfies `ν ∘ σ = 0` yet
  `[σ] ≠ 0` in `H̄^1(G, L^2(ν))`, strictly separating (1) from (2) across all invariant means.
* `Mathoverflow474505.quadraticGrowth_unreduced_cohomology_nonzero`: for every finitely generated
  group of at most quadratic ball growth `|B_r| ≤ C (r + 1)^2`, every coarse quotient map
  `q : G → ℝ` for the right-invariant word metric, and every left-invariant mean `ν`, the cocycle
  `σ` is never an exact `1`-coboundary in `L^2(ν)`, showing that superquadratic growth is
  necessary for unreduced vanishing.
* `Mathoverflow474505.abelian_exists_extremal_character_nonzero` and
  `Mathoverflow474505.int_forall_mean_character_nonzero`: for every finitely generated commutative
  group `G` and every coarse quotient map `q : G → ℝ`, there exists an extremal invariant mean `ν`
  with `ν ∘ σ ≠ 0` (and hence `[σ] ≠ 0` in `H̄^1(G, L^2(ν))`); for `G = ℤ`, every invariant mean
  satisfies `(ν ∘ σ)(1) ≠ 0` and `[σ] ≠ 0` in `H̄^1(ℤ, L^2(ν))`.
-/

namespace Mathoverflow474505

universe u

/-- A finite subset `S` of a group `G` is a symmetric generating set if it is closed under
inversion and generates `G`. -/
def IsSymmGenSet {G : Type u} [Group G] (S : Finset G) : Prop :=
  (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤

/-- Word length of `g ∈ G` with respect to a finite subset `S ⊆ G`. -/
noncomputable def wordLength {G : Type u} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = n ∧ l.prod = g}

/-- The left-invariant word metric `d_L(x, y) = |x⁻¹ y|_S` on `G`. -/
noncomputable def leftWordDist {G : Type u} [Group G] (S : Finset G) (x y : G) : ℝ :=
  (wordLength S (x⁻¹ * y) : ℝ)

/-- The right-invariant word metric `d_R(x, y) = |y x⁻¹|_S` on `G`. -/
noncomputable def rightWordDist {G : Type u} [Group G] (S : Finset G) (x y : G) : ℝ :=
  (wordLength S (y * x⁻¹) : ℝ)

/-- A map `q : X → ℝ` from a space equipped with distance `d` is a coarse quotient map if there
exists `K > 0` such that for every `R > 0` there exists `T > 0` satisfying both the uniform
bornological bound `q(B(x, R)) ⊆ B(q(x), T)` and the uniform large-scale openness condition
`B(q(x), R) ⊆ N_K(q(B(x, T)))` at every basepoint `x ∈ X`. -/
def IsCoarseQuotient {X : Type u} (d : X → X → ℝ) (q : X → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∃ T : ℝ, 0 < T ∧ ∀ x : X,
    (∀ y : X, d x y ≤ R → |q y - q x| ≤ T) ∧
    (∀ r : ℝ, |r - q x| ≤ R → ∃ y : X, d x y ≤ T ∧ |r - q y| ≤ K)

/-- The real Banach space `ℓ^∞(G)` of bounded real-valued functions on `G`. -/
abbrev BoundedFunc (G : Type u) : Type u :=
  lp (fun _ : G => ℝ) ⊤

/-- The constant function `1` in `ℓ^∞(G)`. -/
noncomputable def constOne (G : Type u) : BoundedFunc G :=
  ⟨fun _ => 1, memℓp_infty ⟨1, Set.forall_mem_range.2 fun _ => le_of_eq norm_one⟩⟩

/-- Pointwise multiplication on `ℓ^∞(G)`. -/
noncomputable def pointwiseMul {G : Type u} (f g : BoundedFunc G) : BoundedFunc G :=
  ⟨fun x => f x * g x, memℓp_infty ⟨‖f‖ * ‖g‖, Set.forall_mem_range.2 fun x =>
    (norm_mul (f x) (g x)).trans_le (mul_le_mul
      (lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero g x)
      (norm_nonneg (g x)) (norm_nonneg f))⟩⟩

/-- Left regular translation `(s · f)(x) = f(s⁻¹ x)` on `ℓ^∞(G)`. -/
noncomputable def leftShift {G : Type u} [Group G] (s : G) (f : BoundedFunc G) : BoundedFunc G :=
  ⟨fun x => f (s⁻¹ * x), memℓp_infty ⟨‖f‖, Set.forall_mem_range.2 fun x =>
    lp.norm_apply_le_norm ENNReal.top_ne_zero f (s⁻¹ * x)⟩⟩

/-- A linear functional `ν : ℓ^∞(G) → ℝ` is a left-invariant mean if it is positive, unital,
and invariant under `leftShift`. -/
def IsInvariantMean {G : Type u} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) : Prop :=
  (∀ f : BoundedFunc G, (∀ x : G, 0 ≤ f x) → 0 ≤ ν f) ∧
  ν (constOne G) = 1 ∧
  ∀ (s : G) (f : BoundedFunc G), ν (leftShift s f) = ν f

/-- A discrete group `G` is amenable if `ℓ^∞(G)` admits a left-invariant mean. -/
def IsAmenable (G : Type u) [Group G] : Prop :=
  ∃ ν : BoundedFunc G →ₗ[ℝ] ℝ, IsInvariantMean ν

/-- An extremal left-invariant mean is an extreme point of the convex set of all left-invariant
means on `ℓ^∞(G)`. -/
def IsExtremalMean {G : Type u} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) : Prop :=
  ν ∈ Set.extremePoints ℝ {μ : BoundedFunc G →ₗ[ℝ] ℝ | IsInvariantMean μ}

/-- Boundedness of all left-displacement differences `x ↦ q(x) - q(s⁻¹ x)`. -/
def IsCocycleBounded {G : Type u} [Group G] (q : G → ℝ) : Prop :=
  ∀ s : G, BddAbove (Set.range fun x : G => ‖q x - q (s⁻¹ * x)‖)

/-- The `1`-cocycle `σ : G → ℓ^∞(G)` associated to `q : G → ℝ`, given by
`σ(s)(x) = q(x) - q(s⁻¹ x)`. -/
noncomputable def coarseCocycle {G : Type u} [Group G] (q : G → ℝ) (hq : IsCocycleBounded q)
    (s : G) : BoundedFunc G :=
  ⟨fun x => q x - q (s⁻¹ * x), memℓp_infty (hq s)⟩

/-- The additive character `ν ∘ σ : G → ℝ` obtained by pairing a left-invariant mean `ν` with
`coarseCocycle q hq`. -/
noncomputable def meanCharacter {G : Type u} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) (q : G → ℝ)
    (hq : IsCocycleBounded q) (s : G) : ℝ :=
  ν (coarseCocycle q hq s)

/-- A Gelfand-Naimark-Segal (GNS) Hilbert space realization `L^2(ν)` of a left-invariant mean `ν`,
consisting of a complete real inner product space `H`, a linear map `embed : ℓ^∞(G) → H` with
dense range and inner product `⟪embed f, embed g⟫ = ν(f g)`, and an orthogonal `G`-action
`act : G → H →ₗᵢ[ℝ] H` extending `leftShift`. -/
structure GNSRepresentation {G : Type u} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) : Type (u + 1) where
  /-- Underlying real Hilbert space `L^2(ν)`. -/
  H : Type u
  /-- Normed additive group structure on `H`. -/
  instNormed : NormedAddCommGroup H
  /-- Real inner product space structure on `H`. -/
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
  /-- Orthogonal representation of `G` on `L^2(ν)` extending `leftShift`. -/
  act : G → H →ₗᵢ[ℝ] H
  /-- Identity element acts trivially. -/
  act_one : ∀ ξ : H, act 1 ξ = ξ
  /-- Multiplicativity of the action. -/
  act_mul : ∀ (s t : G) (ξ : H), act (s * t) ξ = act s (act t ξ)
  /-- Equivariance of `embed` with respect to `leftShift`. -/
  act_embed : ∀ (s : G) (f : BoundedFunc G), act s (embed f) = embed (leftShift s f)

/-- A `1`-cocycle `σ : G → ℓ^∞(G)` vanishes in unreduced cohomology `H^1(G, L^2(ν))` if its image
in `L^2(ν)` is an exact `1`-coboundary `s ↦ ξ - s · ξ`. -/
def IsCoboundaryInGNS {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R : GNSRepresentation ν) (σ : G → BoundedFunc G) : Prop :=
  let _ : NormedAddCommGroup R.H := R.instNormed
  ∃ ξ : R.H, ∀ s : G, R.embed (σ s) = ξ - R.act s ξ

/-- A `1`-cocycle `σ : G → ℓ^∞(G)` vanishes in reduced cohomology `H̄^1(G, L^2(ν))` if its image in
`L^2(ν)` belongs to the closure of the `1`-coboundaries for the topology of pointwise convergence
on `G`. -/
def IsReducedCoboundaryInGNS {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R : GNSRepresentation ν) (σ : G → BoundedFunc G) : Prop :=
  let _ : NormedAddCommGroup R.H := R.instNormed
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ ξ : R.H, ∀ s ∈ F, ‖R.embed (σ s) - (ξ - R.act s ξ)‖ < ε

/-- The drift-toward-zero Bass-Serre automaton step `ℤ → ZMod 3 → ℤ`: residue `1` increments by
`1`, residue `2` decrements by `1`, and residue `0` moves one unit toward `0` (fixing `0`). -/
def driftStep (z : ℤ) (b : ZMod 3) : ℤ :=
  if b = 1 then z + 1
  else if b = 2 then z - 1
  else if 0 < z then z - 1
  else if z < 0 then z + 1
  else 0

/-- The underlying type of the `2`-generated lamplighter group `(ℤ/3ℤ) ≀ ℤ`. -/
structure Lamplighter : Type where
  /-- Finitely supported lamp configuration `ℤ →₀ ZMod 3`. -/
  lamp : ℤ →₀ ZMod 3
  /-- Cursor position in `ℤ`. -/
  pos : ℤ

/-- Left translation of a finitely supported configuration by `k ∈ ℤ`: `(shiftFinsupp k f)(j) =
f(j - k)`. -/
noncomputable def shiftFinsupp {A : Type*} [Zero A] (k : ℤ) (f : ℤ →₀ A) : ℤ →₀ A :=
  f.equivMapDomain (Equiv.addRight k)

/-- Multiplication `(g, l) * (f, k) = (g + shift l f, l + k)` on `Lamplighter`. -/
noncomputable def Lamplighter.mul (x y : Lamplighter) : Lamplighter :=
  ⟨x.lamp + shiftFinsupp x.pos y.lamp, x.pos + y.pos⟩

/-- Identity element `(0, 0)` of `Lamplighter`. -/
def Lamplighter.one : Lamplighter :=
  ⟨0, 0⟩

/-- Inverse `(f, k)⁻¹ = (-shift (-k) f, -k)` on `Lamplighter`. -/
noncomputable def Lamplighter.inv (x : Lamplighter) : Lamplighter :=
  ⟨-(shiftFinsupp (-x.pos) x.lamp), -x.pos⟩

/-- Lamp generator `a = (δ₀, 0)` of order `3` in `Lamplighter`. -/
noncomputable def lampFlip : Lamplighter :=
  ⟨Finsupp.single 0 1, 0⟩

/-- Shift generator `t = (0, 1)` of infinite order in `Lamplighter`. -/
def lampShift : Lamplighter :=
  ⟨0, 1⟩

/-- Iterated fold of `driftStep` along `f` over the `n` consecutive indices
`start, start + 1, ..., start + n - 1`. -/
def foldDrift (f : ℤ → ZMod 3) (start : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => driftStep (foldDrift f start n) (f (start + (n : ℤ)))

/-- Minimal nonnegative depth `L` such that every index in `s : Finset ℤ` satisfies `m - L ≤ j`. -/
def supportDepth (s : Finset ℤ) (m : ℤ) : ℕ :=
  s.sup fun j => (m - j).toNat

/-- Folding value `z_m(f) ∈ ℤ` obtained by running `driftStep` from `0` across all indices
`j < m` starting below the support of `f`. -/
def driftFoldAt (f : ℤ →₀ ZMod 3) (m : ℤ) : ℤ :=
  let L := supportDepth f.support m
  foldDrift (fun j => f j) (m - (L : ℤ)) L

/-- Integer-valued coarse quotient map `q_ℤ(f, k) = z₀(f)` on `Lamplighter`. -/
def lampQuotientInt (x : Lamplighter) : ℤ :=
  driftFoldAt x.lamp 0

/-- Real-valued coarse quotient map `q(f, k) = (z₀(f) : ℝ)` on `Lamplighter`. -/
def lampQuotient (x : Lamplighter) : ℝ :=
  (lampQuotientInt x : ℝ)

/-- Bounded indicator function `1_{q = m} ∈ ℓ^∞(Lamplighter)` of the fiber `{x | q_ℤ(x) = m}`. -/
noncomputable def lampLevelInd (m : ℤ) : BoundedFunc Lamplighter :=
  ⟨fun x => if lampQuotientInt x = m then 1 else 0,
    memℓp_infty ⟨1, Set.forall_mem_range.2 fun x =>
      if h : lampQuotientInt x = m then
        (congrArg norm (if_pos h)).trans_le (le_of_eq norm_one)
      else
        (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one)⟩⟩

/-- Bounded upper-tail indicator `1_{q > M} ∈ ℓ^∞(Lamplighter)` for `M : ℕ`. -/
noncomputable def lampUpperTail (M : ℕ) : BoundedFunc Lamplighter :=
  ⟨fun x => if (M : ℤ) < lampQuotientInt x then 1 else 0,
    memℓp_infty ⟨1, Set.forall_mem_range.2 fun x =>
      if h : (M : ℤ) < lampQuotientInt x then
        (congrArg norm (if_pos h)).trans_le (le_of_eq norm_one)
      else
        (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one)⟩⟩

/-- Bounded lower-tail indicator `1_{q < -M} ∈ ℓ^∞(Lamplighter)` for `M : ℕ`. -/
noncomputable def lampLowerTail (M : ℕ) : BoundedFunc Lamplighter :=
  ⟨fun x => if lampQuotientInt x < -(M : ℤ) then 1 else 0,
    memℓp_infty ⟨1, Set.forall_mem_range.2 fun x =>
      if h : lampQuotientInt x < -(M : ℤ) then
        (congrArg norm (if_pos h)).trans_le (le_of_eq norm_one)
      else
        (congrArg norm (if_neg h)).trans_le (norm_zero.trans_le zero_le_one)⟩⟩

/-- Escape mass `r₊(ν) = inf_{M ∈ ℕ} ν(1_{q > M})` of a mean `ν` toward `+∞`. -/
noncomputable def upperEscape (ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ) : ℝ :=
  ⨅ M : ℕ, ν (lampUpperTail M)

/-- Escape mass `r₋(ν) = inf_{M ∈ ℕ} ν(1_{q < -M})` of a mean `ν` toward `-∞`. -/
noncomputable def lowerEscape (ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ) : ℝ :=
  ⨅ M : ℕ, ν (lampLowerTail M)

/-- The restricted wreath product `(A × A) ≀ ℤ = (⊕_ℤ A) × (⊕_ℤ A) ⋊ ℤ` for an abelian lamp group
`A`, supporting simultaneous left-invariant and right-invariant word-metric counterexamples for both
`A = ZMod 3` and `A = ℤ`. -/
structure DoubleWreath (A : Type) [Zero A] : Type where
  /-- First finitely supported lamp configuration `ℤ →₀ A`. -/
  lamp1 : ℤ →₀ A
  /-- Second finitely supported lamp configuration `ℤ →₀ A`. -/
  lamp2 : ℤ →₀ A
  /-- Cursor position in `ℤ`. -/
  pos : ℤ

/-- Semidirect-product multiplication on `DoubleWreath A`. -/
noncomputable def DoubleWreath.mul {A : Type} [AddZeroClass A]
    (x y : DoubleWreath A) : DoubleWreath A :=
  ⟨x.lamp1 + shiftFinsupp x.pos y.lamp1, x.lamp2 + shiftFinsupp x.pos y.lamp2, x.pos + y.pos⟩

/-- Identity element of `DoubleWreath A`. -/
def DoubleWreath.one (A : Type) [Zero A] : DoubleWreath A :=
  ⟨0, 0, 0⟩

/-- Semidirect-product inverse on `DoubleWreath A`. -/
noncomputable def DoubleWreath.inv {A : Type} [AddGroup A] (x : DoubleWreath A) : DoubleWreath A :=
  ⟨-(shiftFinsupp (-x.pos) x.lamp1), -(shiftFinsupp (-x.pos) x.lamp2), -x.pos⟩

/-- First lamp generator `(δ₀(a), 0, 0)` of `DoubleWreath A`. -/
noncomputable def dwFlip1 {A : Type} [Zero A] (a : A) : DoubleWreath A :=
  ⟨Finsupp.single 0 a, 0, 0⟩

/-- Second lamp generator `(0, δ₀(a), 0)` of `DoubleWreath A`. -/
noncomputable def dwFlip2 {A : Type} [Zero A] (a : A) : DoubleWreath A :=
  ⟨0, Finsupp.single 0 a, 0⟩

/-- Shift generator `(0, 0, 1)` of `DoubleWreath A`. -/
def dwShift (A : Type) [Zero A] : DoubleWreath A :=
  ⟨0, 0, 1⟩

/-- Coordinatewise reduction of `f : ℤ →₀ A` along an additive homomorphism `π : A →+ ZMod 3`. -/
noncomputable def mapMod3 {A : Type} [AddZeroClass A] (π : A →+ ZMod 3)
    (f : ℤ →₀ A) : ℤ →₀ ZMod 3 :=
  f.mapRange π π.map_zero

/-- Combined left/right Bass-Serre folding map `Q(f₁, f₂, k) = z₀(π ∘ f₁) + z_k(π ∘ f₂)` on
`DoubleWreath A`. -/
noncomputable def dwQuotient {A : Type} [AddZeroClass A] (π : A →+ ZMod 3)
    (x : DoubleWreath A) : ℝ :=
  ((driftFoldAt (mapMod3 π x.lamp1) 0 + driftFoldAt (mapMod3 π x.lamp2) x.pos : ℤ) : ℝ)

/-- The `3`-generated metabelian amenable wreath product `(ℤ/3ℤ × ℤ/3ℤ) ≀ ℤ`. -/
abbrev DoubleLamplighter : Type :=
  DoubleWreath (ZMod 3)

/-- Simultaneous left/right word-metric coarse quotient map on `DoubleLamplighter`. -/
noncomputable def doubleLampQuotient (x : DoubleLamplighter) : ℝ :=
  dwQuotient (AddMonoidHom.id (ZMod 3)) x

/-- The `3`-generated torsion-free metabelian amenable wreath product `(ℤ × ℤ) ≀ ℤ`. -/
abbrev TorsionFreeDoubleWreath : Type :=
  DoubleWreath ℤ

/-- Simultaneous left/right word-metric coarse quotient map on `TorsionFreeDoubleWreath`. -/
noncomputable def torsionFreeQuotient (x : TorsionFreeDoubleWreath) : ℝ :=
  dwQuotient (Int.castAddHom (ZMod 3)) x

/-- The infinite dihedral group `D_∞ = ℤ ⋊ (ℤ/2ℤ)`, generated by two involutions. -/
structure InfDihedral : Type where
  /-- Translation coordinate in `ℤ`. -/
  trans : ℤ
  /-- Reflection parity in `Bool`. -/
  refl : Bool

/-- Multiplication `(m, b) * (n, c) = (m + (-1)^b n, b ⊕ c)` on `InfDihedral`. -/
def InfDihedral.mul (x y : InfDihedral) : InfDihedral :=
  ⟨x.trans + (if x.refl then -y.trans else y.trans), xor x.refl y.refl⟩

/-- Identity element `(0, false)` of `InfDihedral`. -/
def InfDihedral.one : InfDihedral :=
  ⟨0, false⟩

/-- Inverse on `InfDihedral`. -/
def InfDihedral.inv (x : InfDihedral) : InfDihedral :=
  ⟨if x.refl then x.trans else -x.trans, x.refl⟩

/-- Reflection generator `r₀ = (0, true)` of order `2` in `InfDihedral`. -/
def dihedralRefl0 : InfDihedral :=
  ⟨0, true⟩

/-- Reflection generator `r₁ = (1, true)` of order `2` in `InfDihedral`. -/
def dihedralRefl1 : InfDihedral :=
  ⟨1, true⟩

/-- The virtually abelian direct product `D_∞ × D_∞`. -/
abbrev DihedralProd : Type :=
  InfDihedral × InfDihedral

/-- Simultaneous left/right word-metric coarse quotient map `q((m, ε₁), (n, ε₂)) = |m| - |n|` on
`DihedralProd`. -/
def dihedralQuotient (x : DihedralProd) : ℝ :=
  ((|x.1.trans| - |x.2.trans| : ℤ) : ℝ)

/-- A group `G` has at most quadratic word-ball growth with respect to `S` if there exists `C > 0`
such that every finite subset of the `r`-ball `{g ∈ G | |g|_S ≤ r}` has cardinality at most
`C (r + 1)^2`. -/
def HasQuadraticGrowth {G : Type u} [Group G] (S : Finset G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (B : Finset G),
    (∀ g ∈ B, wordLength S g ≤ r) → (B.card : ℝ) ≤ C * ((r : ℝ) + 1) ^ 2

section Helpers

private lemma mk_boundedFunc_apply {G : Type u} (f : G → ℝ) (hf : Memℓp f ⊤) (x : G) :
    ((⟨f, hf⟩ : BoundedFunc G) : G → ℝ) x = f x :=
  rfl

private noncomputable def mkBounded {G : Type u} (f : G → ℝ) (C : ℝ)
    (hf : ∀ x : G, |f x| ≤ C) : BoundedFunc G :=
  ⟨f, memℓp_infty ⟨C, Set.forall_mem_range.2 fun x => by
    rw [Real.norm_eq_abs]
    exact hf x⟩⟩

private lemma constOne_apply {G : Type u} (x : G) : constOne G x = 1 :=
  rfl

private lemma pointwiseMul_apply {G : Type u} (f g : BoundedFunc G) (x : G) :
    pointwiseMul f g x = f x * g x :=
  rfl

private lemma leftShift_apply {G : Type u} [Group G] (s : G) (f : BoundedFunc G) (x : G) :
    leftShift s f x = f (s⁻¹ * x) :=
  rfl

private lemma coarseCocycle_apply {G : Type u} [Group G] (q : G → ℝ) (hq : IsCocycleBounded q)
    (s x : G) : coarseCocycle q hq s x = q x - q (s⁻¹ * x) :=
  rfl

private lemma boundedFunc_abs_le_norm {G : Type u} (f : BoundedFunc G) (x : G) :
    |f x| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero f x

private lemma boundedFunc_norm_le {G : Type u} (f : BoundedFunc G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : G, |f x| ≤ C) : ‖f‖ ≤ C := by
  refine lp.norm_le_of_forall_le hC fun x => ?_
  rw [Real.norm_eq_abs]
  exact h x

private lemma leftShift_one {G : Type u} [Group G] (f : BoundedFunc G) :
    leftShift (1 : G) f = f := by
  ext x
  simp [leftShift_apply]

private lemma leftShift_mul {G : Type u} [Group G] (s t : G) (f : BoundedFunc G) :
    leftShift (s * t) f = leftShift s (leftShift t f) := by
  ext x
  simp [leftShift_apply, mul_assoc]

private lemma leftShift_add {G : Type u} [Group G] (s : G) (f g : BoundedFunc G) :
    leftShift s (f + g) = leftShift s f + leftShift s g := by
  ext x
  simp [leftShift_apply]

private lemma leftShift_sub {G : Type u} [Group G] (s : G) (f g : BoundedFunc G) :
    leftShift s (f - g) = leftShift s f - leftShift s g := by
  ext x
  simp [leftShift_apply]

private lemma leftShift_smul {G : Type u} [Group G] (s : G) (c : ℝ) (f : BoundedFunc G) :
    leftShift s (c • f) = c • leftShift s f := by
  ext x
  simp [leftShift_apply]

private lemma leftShift_constOne {G : Type u} [Group G] (s : G) :
    leftShift s (constOne G) = constOne G := by
  ext x
  simp [leftShift_apply, constOne_apply]

private lemma leftShift_pointwiseMul {G : Type u} [Group G] (s : G) (f g : BoundedFunc G) :
    leftShift s (pointwiseMul f g) = pointwiseMul (leftShift s f) (leftShift s g) := by
  ext x
  simp [leftShift_apply, pointwiseMul_apply]

private lemma pointwiseMul_comm {G : Type u} (f g : BoundedFunc G) :
    pointwiseMul f g = pointwiseMul g f := by
  ext x
  simp [pointwiseMul_apply, mul_comm]

private lemma pointwiseMul_add_left {G : Type u} (f g h : BoundedFunc G) :
    pointwiseMul (f + g) h = pointwiseMul f h + pointwiseMul g h := by
  ext x
  simp [pointwiseMul_apply, add_mul]

private lemma pointwiseMul_add_right {G : Type u} (f g h : BoundedFunc G) :
    pointwiseMul f (g + h) = pointwiseMul f g + pointwiseMul f h := by
  ext x
  simp [pointwiseMul_apply, mul_add]

private lemma pointwiseMul_sub_left {G : Type u} (f g h : BoundedFunc G) :
    pointwiseMul (f - g) h = pointwiseMul f h - pointwiseMul g h := by
  ext x
  simp [pointwiseMul_apply, sub_mul]

private lemma pointwiseMul_smul_left {G : Type u} (c : ℝ) (f g : BoundedFunc G) :
    pointwiseMul (c • f) g = c • pointwiseMul f g := by
  ext x
  simp [pointwiseMul_apply, mul_assoc]

private lemma pointwiseMul_smul_right {G : Type u} (c : ℝ) (f g : BoundedFunc G) :
    pointwiseMul f (c • g) = c • pointwiseMul f g := by
  ext x
  simp [pointwiseMul_apply, mul_left_comm]

private lemma pointwiseMul_constOne {G : Type u} (f : BoundedFunc G) :
    pointwiseMul f (constOne G) = f := by
  ext x
  simp [pointwiseMul_apply, constOne_apply]

private lemma pointwiseMul_self_nonneg {G : Type u} (f : BoundedFunc G) (x : G) :
    0 ≤ pointwiseMul f f x :=
  mul_self_nonneg (f x)

private lemma coarseCocycle_one {G : Type u} [Group G] (q : G → ℝ) (hq : IsCocycleBounded q) :
    coarseCocycle q hq 1 = 0 := by
  ext x
  simp [coarseCocycle_apply]

private lemma coarseCocycle_mul {G : Type u} [Group G] (q : G → ℝ) (hq : IsCocycleBounded q)
    (s t : G) :
    coarseCocycle q hq (s * t) = coarseCocycle q hq s + leftShift s (coarseCocycle q hq t) := by
  ext x
  simp [coarseCocycle_apply, leftShift_apply, mul_assoc]

private lemma coarseCocycle_inv {G : Type u} [Group G] (q : G → ℝ) (hq : IsCocycleBounded q)
    (s : G) :
    coarseCocycle q hq s⁻¹ = -leftShift s⁻¹ (coarseCocycle q hq s) := by
  ext x
  simp [coarseCocycle_apply, leftShift_apply]

/-! ### Elementary properties of invariant means -/

private lemma mean_mono {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) {f g : BoundedFunc G} (hfg : ∀ x : G, f x ≤ g x) :
    ν f ≤ ν g := by
  have h0 : 0 ≤ ν (g - f) := hν.1 (g - f) fun x => sub_nonneg.2 (hfg x)
  linarith [map_sub ν g f]

private lemma mean_const {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (c : ℝ) : ν (c • constOne G) = c := by
  rw [map_smul, hν.2.1, smul_eq_mul, mul_one]

private lemma mean_le_of_forall_le {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (f : BoundedFunc G) {c : ℝ} (hc : ∀ x : G, f x ≤ c) :
    ν f ≤ c := by
  calc
    ν f ≤ ν (c • constOne G) := mean_mono hν fun x => by simpa [constOne_apply] using hc x
    _ = c := mean_const hν c

private lemma mean_ge_of_forall_ge {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (f : BoundedFunc G) {c : ℝ} (hc : ∀ x : G, c ≤ f x) :
    c ≤ ν f := by
  calc
    c = ν (c • constOne G) := (mean_const hν c).symm
    _ ≤ ν f := mean_mono hν fun x => by simpa [constOne_apply] using hc x

private lemma abs_mean_le_of_forall_abs_le {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (f : BoundedFunc G) {c : ℝ} (hc : ∀ x : G, |f x| ≤ c) :
    |ν f| ≤ c :=
  abs_le.2 ⟨mean_ge_of_forall_ge hν f fun x => (abs_le.1 (hc x)).1,
    mean_le_of_forall_le hν f fun x => (abs_le.1 (hc x)).2⟩

private lemma abs_mean_le_norm {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (f : BoundedFunc G) : |ν f| ≤ ‖f‖ :=
  abs_mean_le_of_forall_abs_le hν f (boundedFunc_abs_le_norm f)

private lemma mean_cauchy_schwarz {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (f g : BoundedFunc G) :
    (ν (pointwiseMul f g)) ^ 2 ≤ ν (pointwiseMul f f) * ν (pointwiseMul g g) := by
  have ha : 0 ≤ ν (pointwiseMul f f) := hν.1 _ (pointwiseMul_self_nonneg f)
  have hc : 0 ≤ ν (pointwiseMul g g) := hν.1 _ (pointwiseMul_self_nonneg g)
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * ν (pointwiseMul f f) + 2 * t * ν (pointwiseMul f g) +
        ν (pointwiseMul g g) := by
    intro t
    have h0 : 0 ≤ ν (pointwiseMul (t • f + g) (t • f + g)) :=
      hν.1 _ (pointwiseMul_self_nonneg (t • f + g))
    have hexp : pointwiseMul (t • f + g) (t • f + g) =
        (t ^ 2) • pointwiseMul f f + (2 * t) • pointwiseMul f g + pointwiseMul g g := by
      ext x
      change (t * f x + g x) * (t * f x + g x) =
        t ^ 2 * (f x * f x) + 2 * t * (f x * g x) + g x * g x
      ring
    rw [hexp, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    exact h0
  by_cases ha0 : ν (pointwiseMul f f) = 0
  · by_cases hb0 : ν (pointwiseMul f g) = 0
    · simp [ha0, hb0]
    · exfalso
      have hsp := hquad (-(ν (pointwiseMul g g) + 1) / (2 * ν (pointwiseMul f g)))
      rw [ha0, mul_zero, zero_add] at hsp
      have hmul : 2 * (-(ν (pointwiseMul g g) + 1) / (2 * ν (pointwiseMul f g))) *
          ν (pointwiseMul f g) = -(ν (pointwiseMul g g) + 1) := by
        field_simp [hb0]
      linarith
  · have hap : 0 < ν (pointwiseMul f f) := lt_of_le_of_ne ha (Ne.symm ha0)
    have hsp := hquad (-ν (pointwiseMul f g) / ν (pointwiseMul f f))
    have hmul :
        ν (pointwiseMul f f) *
          ((-ν (pointwiseMul f g) / ν (pointwiseMul f f)) ^ 2 * ν (pointwiseMul f f) +
            2 * (-ν (pointwiseMul f g) / ν (pointwiseMul f f)) * ν (pointwiseMul f g) +
            ν (pointwiseMul g g)) =
        ν (pointwiseMul f f) * ν (pointwiseMul g g) - (ν (pointwiseMul f g)) ^ 2 := by
      field_simp [ha0]
      ring
    nlinarith [mul_nonneg ha hsp]

private lemma meanCharacter_add {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (q : G → ℝ) (hq : IsCocycleBounded q) (s t : G) :
    meanCharacter ν q hq (s * t) = meanCharacter ν q hq s + meanCharacter ν q hq t := by
  simp only [meanCharacter, coarseCocycle_mul, map_add, hν.2.2]

private lemma meanCharacter_one {G : Type u} [Group G] (ν : BoundedFunc G →ₗ[ℝ] ℝ) (q : G → ℝ)
    (hq : IsCocycleBounded q) : meanCharacter ν q hq 1 = 0 := by
  simp [meanCharacter, coarseCocycle_one]

private lemma meanCharacter_inv {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (q : G → ℝ) (hq : IsCocycleBounded q) (s : G) :
    meanCharacter ν q hq s⁻¹ = -meanCharacter ν q hq s := by
  have h := meanCharacter_add hν q hq s⁻¹ s
  rw [inv_mul_cancel, meanCharacter_one] at h
  linarith

private lemma meanCharacter_pow {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (q : G → ℝ) (hq : IsCocycleBounded q) (s : G) :
    ∀ n : ℕ, meanCharacter ν q hq (s ^ n) = (n : ℝ) * meanCharacter ν q hq s
  | 0 => by simp [meanCharacter_one]
  | n + 1 => by
    rw [pow_succ, meanCharacter_add hν, meanCharacter_pow hν q hq s n, Nat.cast_add, Nat.cast_one]
    ring

private lemma meanCharacter_eq_zero_of_gen {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (q : G → ℝ) (hq : IsCocycleBounded q) {S : Finset G}
    (hS : IsSymmGenSet S) (h0 : ∀ s ∈ S, meanCharacter ν q hq s = 0) :
    ∀ g : G, meanCharacter ν q hq g = 0 := by
  let K : Subgroup G :=
    { carrier := {g : G | meanCharacter ν q hq g = 0}
      one_mem' := meanCharacter_one ν q hq
      mul_mem' := fun {a b} ha hb => by
        change meanCharacter ν q hq (a * b) = 0
        rw [meanCharacter_add hν, ha, hb, add_zero]
      inv_mem' := fun {a} ha => by
        change meanCharacter ν q hq a⁻¹ = 0
        rw [meanCharacter_inv hν, ha, neg_zero] }
  have hle : Subgroup.closure (S : Set G) ≤ K := (Subgroup.closure_le K).2 fun s hs => h0 s hs
  intro g
  have hg : g ∈ Subgroup.closure (S : Set G) := by
    rw [hS.2]
    exact Subgroup.mem_top g
  exact hle hg

/-! ### Complete real Hilbert space GNS construction and uniqueness -/

private structure PreGNS {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (_hν : IsInvariantMean ν) : Type u where
  val : BoundedFunc G

private noncomputable instance preGNSAddCommGroup {G : Type u} [Group G]
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) : AddCommGroup (PreGNS hν) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg PreGNS.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg PreGNS.mk (zero_add a.val)
  add_zero a := congrArg PreGNS.mk (add_zero a.val)
  add_comm a b := congrArg PreGNS.mk (add_comm a.val b.val)
  neg_add_cancel a := congrArg PreGNS.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg PreGNS.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg PreGNS.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg PreGNS.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg PreGNS.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg PreGNS.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg PreGNS.mk (SubNegMonoid.zsmul_neg' n a.val)

private noncomputable instance preGNSModule {G : Type u} [Group G]
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) : Module ℝ (PreGNS hν) where
  smul c a := ⟨c • a.val⟩
  one_smul a := congrArg PreGNS.mk (one_smul ℝ a.val)
  mul_smul c d a := congrArg PreGNS.mk (mul_smul c d a.val)
  smul_zero c := congrArg PreGNS.mk (smul_zero c)
  smul_add c a b := congrArg PreGNS.mk (smul_add c a.val b.val)
  add_smul c d a := congrArg PreGNS.mk (add_smul c d a.val)
  zero_smul a := congrArg PreGNS.mk (zero_smul ℝ a.val)

private noncomputable instance preGNSCoreInst {G : Type u} [Group G]
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) :
    PreInnerProductSpace.Core ℝ (PreGNS hν) where
  inner a b := ν (pointwiseMul a.val b.val)
  conj_inner_symm a b := by
    change ν (pointwiseMul b.val a.val) = ν (pointwiseMul a.val b.val)
    rw [pointwiseMul_comm]
  re_inner_nonneg a := hν.1 _ (pointwiseMul_self_nonneg a.val)
  add_left a b c := by
    change ν (pointwiseMul (a.val + b.val) c.val) =
      ν (pointwiseMul a.val c.val) + ν (pointwiseMul b.val c.val)
    rw [pointwiseMul_add_left, map_add]
  smul_left a b r := by
    change ν (pointwiseMul (r • a.val) b.val) = r * ν (pointwiseMul a.val b.val)
    rw [pointwiseMul_smul_left, map_smul, smul_eq_mul]

private noncomputable instance preGNSSeminormed {G : Type u} [Group G]
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) :
    SeminormedAddCommGroup (PreGNS hν) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preGNSCoreInst hν)

private noncomputable instance preGNSInner {G : Type u} [Group G]
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) :
    InnerProductSpace ℝ (PreGNS hν) :=
  InnerProductSpace.ofCore (preGNSCoreInst hν)

private noncomputable def preGNSShift {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (s : G) : PreGNS hν →ₗᵢ[ℝ] PreGNS hν where
  toFun a := ⟨leftShift s a.val⟩
  map_add' a b := congrArg PreGNS.mk (leftShift_add s a.val b.val)
  map_smul' c a := congrArg PreGNS.mk (leftShift_smul s c a.val)
  norm_map' a := by
    change √(ν (pointwiseMul (leftShift s a.val) (leftShift s a.val))) =
      √(ν (pointwiseMul a.val a.val))
    rw [← leftShift_pointwiseMul, hν.2.2]

private noncomputable def gnsShift {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (s : G) :
    UniformSpace.Completion (PreGNS hν) →ₗᵢ[ℝ] UniformSpace.Completion (PreGNS hν) where
  toFun := UniformSpace.Completion.map (preGNSShift hν s)
  map_add' x y := by
    have hcm : Continuous (UniformSpace.Completion.map (preGNSShift hν s)) :=
      UniformSpace.Completion.continuous_map
    refine UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq (hcm.comp continuous_add)
        ((hcm.comp continuous_fst).add (hcm.comp continuous_snd)))
      fun a b => ?_
    rw [← UniformSpace.Completion.coe_add,
      UniformSpace.Completion.map_coe (preGNSShift hν s).isometry.uniformContinuous,
      UniformSpace.Completion.map_coe (preGNSShift hν s).isometry.uniformContinuous,
      UniformSpace.Completion.map_coe (preGNSShift hν s).isometry.uniformContinuous,
      map_add, UniformSpace.Completion.coe_add]
  map_smul' c x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (UniformSpace.Completion.continuous_map.comp (continuous_const_smul c))
        ((continuous_const_smul c).comp UniformSpace.Completion.continuous_map))
      fun a => ?_
    change UniformSpace.Completion.map (preGNSShift hν s)
        (c • (a : UniformSpace.Completion (PreGNS hν))) =
      c • UniformSpace.Completion.map (preGNSShift hν s)
        (a : UniformSpace.Completion (PreGNS hν))
    rw [← UniformSpace.Completion.coe_smul,
      UniformSpace.Completion.map_coe (preGNSShift hν s).isometry.uniformContinuous,
      UniformSpace.Completion.map_coe (preGNSShift hν s).isometry.uniformContinuous,
      map_smul, UniformSpace.Completion.coe_smul]
  norm_map' x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_map) continuous_norm)
      fun a => ?_
    change ‖UniformSpace.Completion.map (preGNSShift hν s)
        (a : UniformSpace.Completion (PreGNS hν))‖ =
      ‖(a : UniformSpace.Completion (PreGNS hν))‖
    rw [UniformSpace.Completion.map_coe (preGNSShift hν s).isometry.uniformContinuous,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      (preGNSShift hν s).norm_map]

private noncomputable def buildGNS {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) : GNSRepresentation ν where
  H := UniformSpace.Completion (PreGNS hν)
  instNormed := inferInstance
  instInner := inferInstance
  instComplete := inferInstance
  embed := (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := PreGNS hν)).toLinearMap.comp
    ({ toFun := PreGNS.mk
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : BoundedFunc G →ₗ[ℝ] PreGNS hν)
  dense_embed := UniformSpace.Completion.denseRange_coe.comp
    (Function.Surjective.denseRange fun a : PreGNS hν => ⟨a.val, rfl⟩)
    (UniformSpace.Completion.continuous_coe (PreGNS hν))
  inner_embed f g := UniformSpace.Completion.inner_coe (⟨f⟩ : PreGNS hν) (⟨g⟩ : PreGNS hν)
  act := gnsShift hν
  act_one x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (gnsShift hν 1).continuous continuous_id) fun a => ?_
    change UniformSpace.Completion.map (preGNSShift hν 1)
        (a : UniformSpace.Completion (PreGNS hν)) = a
    rw [UniformSpace.Completion.map_coe (preGNSShift hν 1).isometry.uniformContinuous]
    exact congrArg _ (congrArg PreGNS.mk (leftShift_one a.val))
  act_mul s t x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (gnsShift hν (s * t)).continuous
        ((gnsShift hν s).continuous.comp (gnsShift hν t).continuous)) fun a => ?_
    change UniformSpace.Completion.map (preGNSShift hν (s * t))
        (a : UniformSpace.Completion (PreGNS hν)) =
      UniformSpace.Completion.map (preGNSShift hν s)
        (UniformSpace.Completion.map (preGNSShift hν t) (a : UniformSpace.Completion (PreGNS hν)))
    rw [UniformSpace.Completion.map_coe (preGNSShift hν (s * t)).isometry.uniformContinuous,
      UniformSpace.Completion.map_coe (preGNSShift hν t).isometry.uniformContinuous,
      UniformSpace.Completion.map_coe (preGNSShift hν s).isometry.uniformContinuous]
    exact congrArg _ (congrArg PreGNS.mk (leftShift_mul s t a.val))
  act_embed s f :=
    UniformSpace.Completion.map_coe (preGNSShift hν s).isometry.uniformContinuous (⟨f⟩ : PreGNS hν)

private lemma gns_norm_embed_sq {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R : GNSRepresentation ν) (f : BoundedFunc G) :
    let _ : NormedAddCommGroup R.H := R.instNormed
    ‖R.embed f‖ ^ 2 = ν (pointwiseMul f f) := by
  let _ : NormedAddCommGroup R.H := R.instNormed
  let _ : InnerProductSpace ℝ R.H := R.instInner
  change ‖R.embed f‖ ^ 2 = ν (pointwiseMul f f)
  rw [← real_inner_self_eq_norm_sq, R.inner_embed]

private lemma gns_norm_embed_le {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (R : GNSRepresentation ν) (f : BoundedFunc G) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x : G, |f x| ≤ c) :
    let _ : NormedAddCommGroup R.H := R.instNormed
    ‖R.embed f‖ ≤ c := by
  let _ : NormedAddCommGroup R.H := R.instNormed
  have hsq : ‖R.embed f‖ ^ 2 ≤ c ^ 2 := by
    rw [gns_norm_embed_sq R f]
    refine mean_le_of_forall_le hν _ fun x => ?_
    simpa [pointwiseMul_apply, sq] using mul_self_le_mul_self (abs_nonneg (f x)) (hf x)
  nlinarith [norm_nonneg (R.embed f)]

private lemma gns_act_symm_inner {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R : GNSRepresentation ν) (s : G) (ξ η : R.H) :
    @inner ℝ R.H R.instInner.toInner (R.act s ξ) η =
      @inner ℝ R.H R.instInner.toInner ξ (R.act s⁻¹ η) := by
  let _ : NormedAddCommGroup R.H := R.instNormed
  let _ : InnerProductSpace ℝ R.H := R.instInner
  have h : R.act s (R.act s⁻¹ η) = η := by
    rw [← R.act_mul, mul_inv_cancel, R.act_one]
  conv_lhs => rw [← h]
  set ζ := R.act s⁻¹ η
  have h1 : ‖R.act s (ξ + ζ)‖ ^ 2 = ‖ξ + ζ‖ ^ 2 := by rw [(R.act s).norm_map]
  have h2 : ‖R.act s ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by rw [(R.act s).norm_map]
  have h3 : ‖R.act s ζ‖ ^ 2 = ‖ζ‖ ^ 2 := by rw [(R.act s).norm_map]
  rw [map_add] at h1
  have e1 := norm_add_sq_real (R.act s ξ) (R.act s ζ)
  have e2 := norm_add_sq_real ξ ζ
  linarith

private noncomputable def gnsEquiv {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R₁ R₂ : GNSRepresentation ν) :
    let _ : NormedAddCommGroup R₁.H := R₁.instNormed
    let _ : InnerProductSpace ℝ R₁.H := R₁.instInner
    let _ : NormedAddCommGroup R₂.H := R₂.instNormed
    let _ : InnerProductSpace ℝ R₂.H := R₂.instInner
    R₁.H ≃ₗᵢ[ℝ] R₂.H := by
  let _ : NormedAddCommGroup R₁.H := R₁.instNormed
  let _ : InnerProductSpace ℝ R₁.H := R₁.instInner
  let _ : CompleteSpace R₁.H := R₁.instComplete
  let _ : NormedAddCommGroup R₂.H := R₂.instNormed
  let _ : InnerProductSpace ℝ R₂.H := R₂.instInner
  let _ : CompleteSpace R₂.H := R₂.instComplete
  have hnorm : ∀ f : BoundedFunc G, ‖R₂.embed f‖ = ‖R₁.embed f‖ := fun f => by
    have hsq : ‖R₂.embed f‖ ^ 2 = ‖R₁.embed f‖ ^ 2 := by
      rw [gns_norm_embed_sq R₂ f, gns_norm_embed_sq R₁ f]
    nlinarith [norm_nonneg (R₂.embed f), norm_nonneg (R₁.embed f)]
  let S₁ : Submodule ℝ R₁.H := LinearMap.range R₁.embed
  have hwd : ∀ a b : BoundedFunc G, R₁.embed a = R₁.embed b → R₂.embed a = R₂.embed b := by
    intro a b hab
    have h0 : ‖R₂.embed (a - b)‖ = 0 := by
      rw [hnorm, map_sub, hab, sub_self, norm_zero]
    exact sub_eq_zero.1 (by simpa [map_sub] using norm_eq_zero.1 h0)
  let fwd0 : S₁ →ₗᵢ[ℝ] R₂.H :=
    { toFun := fun x => R₂.embed x.2.choose
      map_add' := fun x y => by
        have hxy : R₁.embed (x + y).2.choose = R₁.embed (x.2.choose + y.2.choose) := by
          rw [(x + y).2.choose_spec, map_add, x.2.choose_spec, y.2.choose_spec]
          rfl
        rw [hwd _ _ hxy, map_add]
      map_smul' := fun c x => by
        have hcx : R₁.embed (c • x).2.choose = R₁.embed (c • x.2.choose) := by
          rw [(c • x).2.choose_spec, map_smul, x.2.choose_spec]
          rfl
        simpa using hwd _ _ hcx
      norm_map' := fun x => by
        change ‖R₂.embed x.2.choose‖ = ‖x.1‖
        rw [hnorm, x.2.choose_spec] }
  have hiso₁ : Isometry ((↑) : S₁ → R₁.H) := fun _ _ => rfl
  have huind₁ : IsUniformInducing ((↑) : S₁ → R₁.H) := hiso₁.isUniformInducing
  have hdense₁ : IsDenseInducing ((↑) : S₁ → R₁.H) :=
    huind₁.isDenseInducing fun x => by
      have hx : x ∈ closure (Set.range R₁.embed) := R₁.dense_embed x
      have hrng : Set.range ((↑) : S₁ → R₁.H) = Set.range R₁.embed := by
        ext z; simp [S₁]
      rwa [hrng]
  let fwd : R₁.H → R₂.H := hdense₁.extend fwd0
  have hfwd_uc : UniformContinuous fwd :=
    uniformContinuous_uniformly_extend huind₁ hdense₁.dense fwd0.isometry.uniformContinuous
  have hfwd_cont : Continuous fwd := hfwd_uc.continuous
  have hfwd_embed : ∀ f : BoundedFunc G, fwd (R₁.embed f) = R₂.embed f := fun f => by
    let x : S₁ := ⟨R₁.embed f, ⟨f, rfl⟩⟩
    have heq : fwd x.1 = fwd0 x := hdense₁.extend_eq fwd0.isometry.continuous x
    exact heq.trans (hwd _ _ x.2.choose_spec)
  have hfwd_add : ∀ x y : R₁.H, fwd (x + y) = fwd x + fwd y := fun x y => by
    refine R₁.dense_embed.induction_on x
      (isClosed_eq (hfwd_cont.comp (continuous_add_const y))
        (hfwd_cont.add continuous_const)) fun a => ?_
    refine R₁.dense_embed.induction_on y
      (isClosed_eq (hfwd_cont.comp (continuous_const_add (R₁.embed a)))
        (continuous_const.add hfwd_cont)) fun b => ?_
    rw [← map_add, hfwd_embed, hfwd_embed, hfwd_embed, map_add]
  have hfwd_smul : ∀ (c : ℝ) (x : R₁.H), fwd (c • x) = c • fwd x := fun c x => by
    refine R₁.dense_embed.induction_on x
      (isClosed_eq (hfwd_cont.comp (continuous_const_smul c))
        ((continuous_const_smul c).comp hfwd_cont))
      fun a => ?_
    rw [← map_smul, hfwd_embed, hfwd_embed, map_smul]
  have hfwd_norm : ∀ x : R₁.H, ‖fwd x‖ = ‖x‖ := fun x => by
    refine R₁.dense_embed.induction_on x
      (isClosed_eq (continuous_norm.comp hfwd_cont) continuous_norm)
      fun a => ?_
    rw [hfwd_embed, hnorm]
  let fwdLI : R₁.H →ₗᵢ[ℝ] R₂.H :=
    { toFun := fwd
      map_add' := hfwd_add
      map_smul' := hfwd_smul
      norm_map' := hfwd_norm }
  have hsurj : Function.Surjective fwdLI := by
    have hclosed : IsClosed (Set.range fwdLI) :=
      fwdLI.isometry.isUniformInducing.isComplete_range.isClosed
    have hsub : Set.range R₂.embed ⊆ Set.range fwdLI := by
      rintro _ ⟨f, rfl⟩
      exact ⟨R₁.embed f, hfwd_embed f⟩
    have huniv : Set.range fwdLI = Set.univ := by
      refine Set.eq_univ_iff_forall.2 fun y => ?_
      have hy : y ∈ closure (Set.range R₂.embed) := R₂.dense_embed y
      exact closure_minimal hsub hclosed hy
    exact Set.range_eq_univ.1 huniv
  exact LinearIsometryEquiv.ofSurjective fwdLI hsurj

private lemma gnsEquiv_embed {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R₁ R₂ : GNSRepresentation ν) (f : BoundedFunc G) :
    gnsEquiv R₁ R₂ (R₁.embed f) = R₂.embed f := by
  let _ : NormedAddCommGroup R₁.H := R₁.instNormed
  let _ : InnerProductSpace ℝ R₁.H := R₁.instInner
  let _ : NormedAddCommGroup R₂.H := R₂.instNormed
  let _ : InnerProductSpace ℝ R₂.H := R₂.instInner
  let S₁ : Submodule ℝ R₁.H := LinearMap.range R₁.embed
  have hiso₁ : Isometry ((↑) : S₁ → R₁.H) := fun _ _ => rfl
  have hdense₁ : IsDenseInducing ((↑) : S₁ → R₁.H) :=
    hiso₁.isUniformInducing.isDenseInducing fun z => by
      have hrng : Set.range ((↑) : S₁ → R₁.H) = Set.range R₁.embed := by ext w; simp [S₁]
      rw [hrng]; exact R₁.dense_embed z
  let x : S₁ := ⟨R₁.embed f, ⟨f, rfl⟩⟩
  have hnorm : ∀ g : BoundedFunc G, ‖R₂.embed g‖ = ‖R₁.embed g‖ := fun g => by
    have hsq : ‖R₂.embed g‖ ^ 2 = ‖R₁.embed g‖ ^ 2 := by
      rw [gns_norm_embed_sq R₂ g, gns_norm_embed_sq R₁ g]
    nlinarith [norm_nonneg (R₂.embed g), norm_nonneg (R₁.embed g)]
  have hcont : Continuous (fun y : S₁ => R₂.embed y.2.choose) := by
    refine continuous_iff_continuousAt.2 fun y => Metric.continuousAt_iff.2 fun ε hε =>
      ⟨ε, hε, fun z hz => ?_⟩
    rw [dist_eq_norm, ← map_sub, hnorm, map_sub, z.2.choose_spec, y.2.choose_spec]
    simpa [Subtype.dist_eq, dist_eq_norm] using hz
  have heq := hdense₁.extend_eq hcont x
  refine heq.trans ?_
  have h0 : ‖R₂.embed (x.2.choose - f)‖ = 0 := by
    rw [hnorm, map_sub, x.2.choose_spec, sub_self, norm_zero]
  exact sub_eq_zero.1 (by simpa [map_sub] using norm_eq_zero.1 h0)

private lemma gnsEquiv_act {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R₁ R₂ : GNSRepresentation ν) (s : G) (ξ : R₁.H) :
    gnsEquiv R₁ R₂ (R₁.act s ξ) = R₂.act s (gnsEquiv R₁ R₂ ξ) := by
  let _ : NormedAddCommGroup R₁.H := R₁.instNormed
  let _ : InnerProductSpace ℝ R₁.H := R₁.instInner
  let _ : NormedAddCommGroup R₂.H := R₂.instNormed
  let _ : InnerProductSpace ℝ R₂.H := R₂.instInner
  let U := gnsEquiv R₁ R₂
  refine R₁.dense_embed.induction_on ξ
    (isClosed_eq (U.continuous.comp (R₁.act s).continuous)
      ((R₂.act s).continuous.comp U.continuous))
    fun f => ?_
  change U (R₁.act s (R₁.embed f)) = R₂.act s (U (R₁.embed f))
  rw [R₁.act_embed, gnsEquiv_embed, gnsEquiv_embed, R₂.act_embed]

private lemma isCoboundary_congr {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R₁ R₂ : GNSRepresentation ν) (σ : G → BoundedFunc G) :
    IsCoboundaryInGNS R₁ σ ↔ IsCoboundaryInGNS R₂ σ := by
  let _ : NormedAddCommGroup R₁.H := R₁.instNormed
  let _ : InnerProductSpace ℝ R₁.H := R₁.instInner
  let _ : NormedAddCommGroup R₂.H := R₂.instNormed
  let _ : InnerProductSpace ℝ R₂.H := R₂.instInner
  constructor
  · rintro ⟨ξ, hξ⟩
    refine ⟨gnsEquiv R₁ R₂ ξ, fun s => ?_⟩
    rw [← gnsEquiv_embed R₁ R₂, hξ s, map_sub, gnsEquiv_act]
  · rintro ⟨ξ, hξ⟩
    refine ⟨gnsEquiv R₂ R₁ ξ, fun s => ?_⟩
    rw [← gnsEquiv_embed R₂ R₁, hξ s, map_sub, gnsEquiv_act]

private lemma isReducedCoboundary_congr {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (R₁ R₂ : GNSRepresentation ν) (σ : G → BoundedFunc G) :
    IsReducedCoboundaryInGNS R₁ σ ↔ IsReducedCoboundaryInGNS R₂ σ := by
  let _ : NormedAddCommGroup R₁.H := R₁.instNormed
  let _ : InnerProductSpace ℝ R₁.H := R₁.instInner
  let _ : NormedAddCommGroup R₂.H := R₂.instNormed
  let _ : InnerProductSpace ℝ R₂.H := R₂.instInner
  have hfwd : ∀ (A B : GNSRepresentation ν),
      IsReducedCoboundaryInGNS A σ → IsReducedCoboundaryInGNS B σ := by
    intro A B h F ε hε
    let _ : NormedAddCommGroup A.H := A.instNormed
    let _ : InnerProductSpace ℝ A.H := A.instInner
    let _ : NormedAddCommGroup B.H := B.instNormed
    let _ : InnerProductSpace ℝ B.H := B.instInner
    obtain ⟨ξ, hξ⟩ := h F ε hε
    refine ⟨gnsEquiv A B ξ, fun s hs => ?_⟩
    have heq : B.embed (σ s) - (gnsEquiv A B ξ - B.act s (gnsEquiv A B ξ)) =
        gnsEquiv A B (A.embed (σ s) - (ξ - A.act s ξ)) := by
      rw [map_sub, map_sub, gnsEquiv_embed, gnsEquiv_act]
    rw [heq, (gnsEquiv A B).norm_map]
    exact hξ s hs
  exact ⟨hfwd R₁ R₂, hfwd R₂ R₁⟩

private lemma isReducedCoboundary_of_isCoboundary {G : Type u} [Group G]
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (R : GNSRepresentation ν) (σ : G → BoundedFunc G)
    (h : IsCoboundaryInGNS R σ) : IsReducedCoboundaryInGNS R σ := by
  let _ : NormedAddCommGroup R.H := R.instNormed
  obtain ⟨ξ, hξ⟩ := h
  exact fun _ ε hε => ⟨ξ, fun s _ => by simp [hξ s, hε]⟩

private lemma abs_meanCharacter_le_coboundary_defect {G : Type u} [Group G]
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) (R : GNSRepresentation ν)
    (q : G → ℝ) (hq : IsCocycleBounded q) (s : G) (ξ : R.H) :
    let _ : NormedAddCommGroup R.H := R.instNormed
    |meanCharacter ν q hq s| ≤ ‖R.embed (coarseCocycle q hq s) - (ξ - R.act s ξ)‖ := by
  let _ : NormedAddCommGroup R.H := R.instNormed
  let _ : InnerProductSpace ℝ R.H := R.instInner
  have hone : ‖R.embed (constOne G)‖ = 1 := by
    have hsq : ‖R.embed (constOne G)‖ ^ 2 = 1 := by
      rw [gns_norm_embed_sq R, pointwiseMul_constOne, hν.2.1]
    nlinarith [norm_nonneg (R.embed (constOne G))]
  have hfix : @inner ℝ R.H _ (ξ - R.act s ξ) (R.embed (constOne G)) = 0 := by
    rw [inner_sub_left, gns_act_symm_inner, R.act_embed, leftShift_constOne, sub_self]
  have hin : @inner ℝ R.H _ (R.embed (coarseCocycle q hq s) - (ξ - R.act s ξ))
      (R.embed (constOne G)) = meanCharacter ν q hq s := by
    rw [inner_sub_left, hfix, sub_zero, R.inner_embed, pointwiseMul_constOne]
    rfl
  calc
    |meanCharacter ν q hq s|
        = |@inner ℝ R.H _ (R.embed (coarseCocycle q hq s) - (ξ - R.act s ξ))
            (R.embed (constOne G))| := by rw [hin]
    _ ≤ ‖R.embed (coarseCocycle q hq s) - (ξ - R.act s ξ)‖ * ‖R.embed (constOne G)‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖R.embed (coarseCocycle q hq s) - (ξ - R.act s ξ)‖ := by rw [hone, mul_one]

/-! ### Weak-* compactness, Folner cluster points, and Krein-Milman faces -/

private def IsWeakInvariantMean {G : Type u} [Group G] (φ : WeakDual ℝ (BoundedFunc G)) : Prop :=
  IsInvariantMean (WeakDual.toStrongDual φ).toLinearMap

private noncomputable def meanToWeak {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) : WeakDual ℝ (BoundedFunc G) :=
  LinearMap.mkContinuous ν 1 fun f => by
    rw [one_mul, Real.norm_eq_abs]
    exact abs_mean_le_norm hν f

private lemma meanToWeak_apply {G : Type u} [Group G] {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (f : BoundedFunc G) : meanToWeak hν f = ν f :=
  rfl

private lemma weakInvariantMeans_subset_polar {G : Type u} [Group G] :
    {φ : WeakDual ℝ (BoundedFunc G) | IsWeakInvariantMean φ} ⊆
      WeakDual.polar ℝ (Metric.closedBall (0 : BoundedFunc G) 1) := by
  intro φ hφ f hf
  rw [Metric.mem_closedBall, dist_zero_right] at hf
  rw [Real.norm_eq_abs]
  exact (abs_mean_le_norm hφ f).trans hf

private lemma isClosed_weakInvariantMeans {G : Type u} [Group G] :
    IsClosed {φ : WeakDual ℝ (BoundedFunc G) | IsWeakInvariantMean φ} := by
  have h1 : IsClosed {φ : WeakDual ℝ (BoundedFunc G) |
      ∀ f : BoundedFunc G, (∀ x : G, 0 ≤ f x) → 0 ≤ φ f} := by
    have heq : {φ : WeakDual ℝ (BoundedFunc G) |
        ∀ f : BoundedFunc G, (∀ x : G, 0 ≤ f x) → 0 ≤ φ f} =
        ⋂ (f : BoundedFunc G) (_ : ∀ x : G, 0 ≤ f x),
          {φ : WeakDual ℝ (BoundedFunc G) | 0 ≤ φ f} := by
      ext φ
      simp
    rw [heq]
    exact isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_le continuous_const (WeakDual.eval_continuous f)
  have h2 : IsClosed {φ : WeakDual ℝ (BoundedFunc G) | φ (constOne G) = 1} :=
    isClosed_eq (WeakDual.eval_continuous (constOne G)) continuous_const
  have h3 : IsClosed {φ : WeakDual ℝ (BoundedFunc G) |
      ∀ (s : G) (f : BoundedFunc G), φ (leftShift s f) = φ f} := by
    have heq : {φ : WeakDual ℝ (BoundedFunc G) |
        ∀ (s : G) (f : BoundedFunc G), φ (leftShift s f) = φ f} =
        ⋂ (s : G) (f : BoundedFunc G),
          {φ : WeakDual ℝ (BoundedFunc G) | φ (leftShift s f) = φ f} := by
      ext φ
      simp
    rw [heq]
    exact isClosed_iInter fun s => isClosed_iInter fun f =>
      isClosed_eq (WeakDual.eval_continuous (leftShift s f)) (WeakDual.eval_continuous f)
  exact h1.inter (h2.inter h3)

private lemma isCompact_weakInvariantMeans {G : Type u} [Group G] :
    IsCompact {φ : WeakDual ℝ (BoundedFunc G) | IsWeakInvariantMean φ} := by
  have hK : IsCompact (WeakDual.polar ℝ (Metric.closedBall (0 : BoundedFunc G) 1)) :=
    WeakDual.isCompact_polar ℝ (Metric.closedBall_mem_nhds (0 : BoundedFunc G) zero_lt_one)
  exact hK.of_isClosed_subset isClosed_weakInvariantMeans weakInvariantMeans_subset_polar

private lemma convex_invariantMeans {G : Type u} [Group G] :
    Convex ℝ {ν : BoundedFunc G →ₗ[ℝ] ℝ | IsInvariantMean ν} := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨fun f hf => ?_, ?_, fun s f => ?_⟩
  · change 0 ≤ a * μ f + b * ν f
    exact add_nonneg (mul_nonneg ha (hμ.1 f hf)) (mul_nonneg hb (hν.1 f hf))
  · change a * μ (constOne G) + b * ν (constOne G) = 1
    rw [hμ.2.1, hν.2.1, mul_one, mul_one, hab]
  · change a * μ (leftShift s f) + b * ν (leftShift s f) = a * μ f + b * ν f
    rw [hμ.2.2, hν.2.2]

private lemma isExtremalMean_of_weak {G : Type u} [Group G] {φ : WeakDual ℝ (BoundedFunc G)}
    (hφ : φ ∈ Set.extremePoints ℝ {ψ : WeakDual ℝ (BoundedFunc G) | IsWeakInvariantMean ψ}) :
    IsExtremalMean (WeakDual.toStrongDual φ).toLinearMap := by
  rw [IsExtremalMean, mem_extremePoints_iff_left]
  rw [mem_extremePoints_iff_left] at hφ
  refine ⟨hφ.1, fun μ hμ ν hν hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hsegW : φ ∈ openSegment ℝ (meanToWeak hμ) (meanToWeak hν) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    exact ContinuousLinearMap.ext fun f => DFunLike.congr_fun hcomb f
  have hμW : meanToWeak hμ ∈ {ψ : WeakDual ℝ (BoundedFunc G) | IsWeakInvariantMean ψ} := hμ
  have hνW : meanToWeak hν ∈ {ψ : WeakDual ℝ (BoundedFunc G) | IsWeakInvariantMean ψ} := hν
  have heq : meanToWeak hμ = φ := hφ.2 (meanToWeak hμ) hμW (meanToWeak hν) hνW hsegW
  ext f
  exact DFunLike.congr_fun (congrArg WeakDual.toStrongDual heq) f

/-- Given a nonempty weak-* closed face of left-invariant means, Krein-Milman yields an extremal
left-invariant mean belonging to the face. -/
private lemma exists_extremalMean_in_face {G : Type u} [Group G]
    (P : (BoundedFunc G →ₗ[ℝ] ℝ) → Prop)
    (hclosed : IsClosed {φ : WeakDual ℝ (BoundedFunc G) |
      IsWeakInvariantMean φ ∧ P (WeakDual.toStrongDual φ).toLinearMap})
    (hnonempty : ∃ ν : BoundedFunc G →ₗ[ℝ] ℝ, IsInvariantMean ν ∧ P ν)
    (hface : ∀ μ ν : BoundedFunc G →ₗ[ℝ] ℝ, IsInvariantMean μ → IsInvariantMean ν →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → P (a • μ + b • ν) → P μ) :
    ∃ ν : BoundedFunc G →ₗ[ℝ] ℝ, IsExtremalMean ν ∧ P ν := by
  let M : Set (WeakDual ℝ (BoundedFunc G)) := {φ | IsWeakInvariantMean φ}
  let F : Set (WeakDual ℝ (BoundedFunc G)) :=
    {φ | IsWeakInvariantMean φ ∧ P (WeakDual.toStrongDual φ).toLinearMap}
  have hFcomp : IsCompact F :=
    isCompact_weakInvariantMeans.of_isClosed_subset hclosed fun _ h => h.1
  obtain ⟨ν₀, hν₀, hP₀⟩ := hnonempty
  have hFnemp : F.Nonempty := ⟨meanToWeak hν₀, hν₀, by
    have heq : (WeakDual.toStrongDual (meanToWeak hν₀)).toLinearMap = ν₀ := by ext f; rfl
    rwa [heq]⟩
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ (BoundedFunc G)) :=
    WeakBilin.locallyConvexSpace (B := topDualPairing ℝ (BoundedFunc G))
  obtain ⟨φ, hφ⟩ := hFcomp.extremePoints_nonempty hFnemp
  have hFM : IsExtreme ℝ M F :=
    ⟨fun _ h => h.1, fun ψ₁ h₁ ψ₂ h₂ ψ hψ hseg => by
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
      have hlin : (WeakDual.toStrongDual ψ).toLinearMap =
          a • (WeakDual.toStrongDual ψ₁).toLinearMap +
            b • (WeakDual.toStrongDual ψ₂).toLinearMap := by
        ext f
        exact (congrFun (congrArg (fun w : WeakDual ℝ (BoundedFunc G) =>
          (w : BoundedFunc G → ℝ)) hcomb) f).symm
      exact ⟨h₁, hface _ _ h₁ h₂ a b ha hb hab (hlin ▸ hψ.2)⟩⟩
  have hφM : φ ∈ M.extremePoints ℝ := hFM.extremePoints_subset_extremePoints hφ
  exact ⟨(WeakDual.toStrongDual φ).toLinearMap, isExtremalMean_of_weak hφM,
    (extremePoints_subset hφ).2⟩

/-- Extract a weak-* cluster point from any sequence of positive unital linear functionals in the
unit polar, giving a left-invariant mean from a left-Folner sequence of finite sets. -/
private noncomputable def finsetAvg {G : Type u} (F : Finset G) : WeakDual ℝ (BoundedFunc G) :=
  LinearMap.mkContinuous
    { toFun := fun f => (F.card : ℝ)⁻¹ * ∑ x ∈ F, f x
      map_add' := fun f g => by
        simp only [lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f => by
        change (F.card : ℝ)⁻¹ * ∑ x ∈ F, c * f x = c * ((F.card : ℝ)⁻¹ * ∑ x ∈ F, f x)
        rw [← Finset.mul_sum]
        ring }
    1 fun f => by
      rw [one_mul, Real.norm_eq_abs]
      change |(F.card : ℝ)⁻¹ * ∑ x ∈ F, f x| ≤ ‖f‖
      by_cases hF : F.card = 0
      · simp [hF]
      · have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hF)
        rw [abs_mul, abs_of_pos (inv_pos.2 hpos)]
        have hsum : |∑ x ∈ F, f x| ≤ (F.card : ℝ) * ‖f‖ := by
          calc
            |∑ x ∈ F, f x| ≤ ∑ x ∈ F, |f x| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _x ∈ F, ‖f‖ := Finset.sum_le_sum fun x _ => boundedFunc_abs_le_norm f x
            _ = (F.card : ℝ) * ‖f‖ := by simp
        calc
          (F.card : ℝ)⁻¹ * |∑ x ∈ F, f x| ≤ (F.card : ℝ)⁻¹ * ((F.card : ℝ) * ‖f‖) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpos.le)
          _ = ‖f‖ := inv_mul_cancel_left₀ hpos.ne' ‖f‖

private lemma finsetAvg_apply {G : Type u} (F : Finset G) (f : BoundedFunc G) :
    finsetAvg F f = (F.card : ℝ)⁻¹ * ∑ x ∈ F, f x :=
  rfl

private lemma finsetAvg_mem_polar {G : Type u} (F : Finset G) :
    finsetAvg F ∈ WeakDual.polar ℝ (Metric.closedBall (0 : BoundedFunc G) 1) := by
  intro f hf
  rw [Metric.mem_closedBall, dist_zero_right] at hf
  change |(F.card : ℝ)⁻¹ * ∑ x ∈ F, f x| ≤ 1
  by_cases hF : F.card = 0
  · simp [hF]
  · have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hF)
    rw [abs_mul, abs_of_pos (inv_pos.2 hpos)]
    have hsum : |∑ x ∈ F, f x| ≤ (F.card : ℝ) * 1 := by
      calc
        |∑ x ∈ F, f x| ≤ ∑ x ∈ F, |f x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ F, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => (boundedFunc_abs_le_norm f x).trans hf
        _ = (F.card : ℝ) * 1 := by simp
    calc
      (F.card : ℝ)⁻¹ * |∑ x ∈ F, f x| ≤ (F.card : ℝ)⁻¹ * ((F.card : ℝ) * 1) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpos.le)
      _ = 1 := by rw [mul_one, inv_mul_cancel₀ hpos.ne']

private lemma abs_finsetAvg_leftShift_sub {G : Type u} [Group G] [DecidableEq G] (F : Finset G)
    (hF : F.Nonempty) (s : G) (f : BoundedFunc G) :
    |finsetAvg F (leftShift s f) - finsetAvg F f| ≤
      2 * ‖f‖ * (((F.filter fun x => s⁻¹ * x ∉ F).card : ℝ) / (F.card : ℝ)) := by
  have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.2 hF.card_pos
  let Fin_s := F.filter fun x => s⁻¹ * x ∈ F
  let Fout_s := F.filter fun x => s⁻¹ * x ∉ F
  let img_s := Fin_s.image fun x => s⁻¹ * x
  have himg_sub : img_s ⊆ F := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 hx).2
  have hinj : Set.InjOn (fun x : G => s⁻¹ * x) (Fin_s : Set G) :=
    fun _ _ _ _ h => mul_left_cancel h
  have himg_card : img_s.card = Fin_s.card := Finset.card_image_of_injOn hinj
  have hpart : Fin_s.card + Fout_s.card = F.card :=
    Finset.card_filter_add_card_filter_not _
  have hsdiff_card : (F \ img_s).card = Fout_s.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card himg_sub
    omega
  have hsum1 : ∑ x ∈ F, f (s⁻¹ * x) =
      (∑ y ∈ img_s, f y) + ∑ x ∈ Fout_s, f (s⁻¹ * x) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun x => s⁻¹ * x ∈ F) (fun x => f (s⁻¹ * x))]
    congr 1
    exact (Finset.sum_image hinj).symm
  have hsum2 : ∑ x ∈ F, f x = (∑ y ∈ img_s, f y) + ∑ y ∈ F \ img_s, f y := by
    rw [← Finset.sum_sdiff himg_sub, add_comm]
  have hdiff : |∑ x ∈ F, f (s⁻¹ * x) - ∑ x ∈ F, f x| ≤ 2 * ‖f‖ * (Fout_s.card : ℝ) := by
    rw [hsum1, hsum2, add_sub_add_left_eq_sub]
    calc
      |(∑ x ∈ Fout_s, f (s⁻¹ * x)) - ∑ y ∈ F \ img_s, f y|
          ≤ |∑ x ∈ Fout_s, f (s⁻¹ * x)| + |∑ y ∈ F \ img_s, f y| := abs_sub _ _
      _ ≤ (∑ x ∈ Fout_s, |f (s⁻¹ * x)|) + ∑ y ∈ F \ img_s, |f y| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _x ∈ Fout_s, ‖f‖) + ∑ _y ∈ F \ img_s, ‖f‖ :=
          add_le_add (Finset.sum_le_sum fun x _ => boundedFunc_abs_le_norm f (s⁻¹ * x))
            (Finset.sum_le_sum fun y _ => boundedFunc_abs_le_norm f y)
      _ = (Fout_s.card : ℝ) * ‖f‖ + ((F \ img_s).card : ℝ) * ‖f‖ := by simp
      _ = 2 * ‖f‖ * (Fout_s.card : ℝ) := by rw [hsdiff_card]; ring
  rw [finsetAvg_apply, finsetAvg_apply, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hpos)]
  calc
    (F.card : ℝ)⁻¹ * |∑ x ∈ F, leftShift s f x - ∑ x ∈ F, f x|
        ≤ (F.card : ℝ)⁻¹ * (2 * ‖f‖ * (Fout_s.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 hpos.le)
    _ = 2 * ‖f‖ * ((Fout_s.card : ℝ) / (F.card : ℝ)) := by
          rw [div_eq_mul_inv]
          ring

private lemma isInvariantMean_of_gen {G : Type u} [Group G] {S : Finset G} (hS : IsSymmGenSet S)
    {ν : BoundedFunc G →ₗ[ℝ] ℝ}
    (hpos : ∀ f : BoundedFunc G, (∀ x : G, 0 ≤ f x) → 0 ≤ ν f)
    (hone : ν (constOne G) = 1)
    (hinv : ∀ s ∈ S, ∀ f : BoundedFunc G, ν (leftShift s f) = ν f) :
    IsInvariantMean ν := by
  refine ⟨hpos, hone, fun g => ?_⟩
  let K : Subgroup G :=
    { carrier := {g : G | ∀ f : BoundedFunc G, ν (leftShift g f) = ν f}
      one_mem' := fun f => by rw [leftShift_one]
      mul_mem' := fun {a b} ha hb f => by rw [leftShift_mul, ha, hb]
      inv_mem' := fun {a} ha f => by
        have h := ha (leftShift a⁻¹ f)
        rw [← leftShift_mul, mul_inv_cancel, leftShift_one] at h
        exact h.symm }
  have hle : Subgroup.closure (S : Set G) ≤ K := (Subgroup.closure_le K).2 fun s hs => hinv s hs
  have hg : g ∈ Subgroup.closure (S : Set G) := by
    rw [hS.2]
    exact Subgroup.mem_top g
  exact hle hg

private lemma mapClusterPt_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {u : ℕ → X} (hcl : MapClusterPt x Filter.atTop u) {g : X → Y} (hg : Continuous g) :
    MapClusterPt (g x) Filter.atTop (fun n => g (u n)) :=
  hcl.continuousAt_comp hg.continuousAt

private lemma mapClusterPt_ge_of_forall {c a : ℝ} {u : ℕ → ℝ}
    (hcl : MapClusterPt a Filter.atTop u) (h : ∀ n : ℕ, c ≤ u n) : c ≤ a := by
  by_contra hlt
  have hlt' : a < c := lt_of_not_ge hlt
  have hmem : Set.Iio c ∈ nhds a := Iio_mem_nhds hlt'
  have hfreq : ∃ᶠ n in Filter.atTop, u n ∈ Set.Iio c := hcl.frequently hmem
  obtain ⟨n, hn⟩ := hfreq.exists
  exact not_lt_of_ge (h n) hn

private lemma mapClusterPt_le_of_eventually {c a : ℝ} {u : ℕ → ℝ}
    (hcl : MapClusterPt a Filter.atTop u) (h : ∀ᶠ n in Filter.atTop, u n ≤ c) : a ≤ c := by
  by_contra hgt
  have hgt' : c < a := lt_of_not_ge hgt
  have hfreq : ∃ᶠ n in Filter.atTop, u n ∈ Set.Ioi c := hcl.frequently (Ioi_mem_nhds hgt')
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually h).exists
  exact not_lt_of_ge hn2 hn1

private lemma mapClusterPt_real_eq_of_tendsto {a b : ℝ} {u : ℕ → ℝ}
    (hcl : MapClusterPt a Filter.atTop u) (ht : Filter.Tendsto u Filter.atTop (nhds b)) :
    a = b := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    refine mapClusterPt_le_of_eventually hcl ?_
    filter_upwards [ht.eventually (Iio_mem_nhds (lt_add_of_pos_right b hε))] with n hn
    exact le_of_lt hn
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hge : b - ε ≤ a := by
      by_contra hlt
      have hfreq : ∃ᶠ n in Filter.atTop, u n ∈ Set.Iio (b - ε) :=
        hcl.frequently (Iio_mem_nhds (lt_of_not_ge hlt))
      have hev : ∀ᶠ n in Filter.atTop, b - ε < u n :=
        ht.eventually (Ioi_mem_nhds (sub_lt_self b hε))
      obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev).exists
      exact lt_irrefl _ (lt_trans hn2 hn1)
    linarith

private lemma exists_folner_cluster_mean {G : Type u} [Group G] [DecidableEq G]
    {S : Finset G} (hS : IsSymmGenSet S) (F : ℕ → Finset G)
    (hne : ∀ n : ℕ, (F n).Nonempty)
    (hfol : ∀ s ∈ S, Filter.Tendsto
      (fun n : ℕ => (((F n).filter fun x => s⁻¹ * x ∉ F n).card : ℝ) / ((F n).card : ℝ))
      Filter.atTop (nhds 0)) :
    ∃ φ : WeakDual ℝ (BoundedFunc G),
      IsWeakInvariantMean φ ∧ MapClusterPt φ Filter.atTop (fun n => finsetAvg (F n)) := by
  have hK : IsCompact (WeakDual.polar ℝ (Metric.closedBall (0 : BoundedFunc G) 1)) :=
    WeakDual.isCompact_polar ℝ (Metric.closedBall_mem_nhds (0 : BoundedFunc G) zero_lt_one)
  have hmap : Filter.map (fun n : ℕ => finsetAvg (F n)) Filter.atTop ≤
      Filter.principal (WeakDual.polar ℝ (Metric.closedBall (0 : BoundedFunc G) 1)) :=
    Filter.le_principal_iff.2
      (Filter.mem_map.2 (Filter.Eventually.of_forall fun n => finsetAvg_mem_polar (F n)))
  obtain ⟨φ, _, hcl⟩ := hK.exists_mapClusterPt hmap
  refine ⟨φ, isInvariantMean_of_gen hS ?_ ?_ ?_, hcl⟩
  · intro f hf
    refine mapClusterPt_ge_of_forall (mapClusterPt_comp hcl (WeakDual.eval_continuous f)) fun n =>
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ => hf x)
  · refine mapClusterPt_real_eq_of_tendsto
      (mapClusterPt_comp hcl (WeakDual.eval_continuous (constOne G))) ?_
    have heq : (fun n : ℕ => finsetAvg (F n) (constOne G)) = fun _ => (1 : ℝ) := by
      ext n
      have hpos : ((F n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hne n).card_pos.ne'
      simp [finsetAvg_apply, constOne_apply, hpos]
    rw [heq]
    exact tendsto_const_nhds
  · intro s hs f
    have hsub_cont : Continuous fun ψ : WeakDual ℝ (BoundedFunc G) =>
        ψ (leftShift s f) - ψ f :=
      (WeakDual.eval_continuous (leftShift s f)).sub (WeakDual.eval_continuous f)
    have hcl_d : MapClusterPt (φ (leftShift s f) - φ f) Filter.atTop
        (fun n => finsetAvg (F n) (leftShift s f) - finsetAvg (F n) f) :=
      mapClusterPt_comp hcl hsub_cont
    have ht0 : Filter.Tendsto
        (fun n => finsetAvg (F n) (leftShift s f) - finsetAvg (F n) f)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n => ?_) (by
        simpa [mul_zero] using (hfol s hs).const_mul (2 * ‖f‖))
      rw [Real.norm_eq_abs]
      exact abs_finsetAvg_leftShift_sub (F n) (hne n) s f
    exact sub_eq_zero.1 (mapClusterPt_real_eq_of_tendsto hcl_d ht0)

/-! ### Word length and coarse quotient lemmas -/

private lemma list_reverse_map_inv_prod {G : Type u} [Group G] :
    ∀ m : List G, (m.reverse.map Inv.inv).prod = m.prod⁻¹
  | [] => by simp
  | x :: xs => by
    rw [List.reverse_cons, List.map_append, List.prod_append, list_reverse_map_inv_prod xs]
    simp

private lemma exists_word_of_symmGen {G : Type u} [Group G] {S : Finset G} (hS : IsSymmGenSet S)
    (g : G) : ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = g := by
  let K : Subgroup G :=
    { carrier := {x : G | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.prod = x}
      one_mem' := ⟨[], by simp, rfl⟩
      mul_mem' := fun {a b} ⟨la, hla, hpa⟩ ⟨lb, hlb, hpb⟩ =>
        ⟨la ++ lb, fun s hs => by
          rcases List.mem_append.1 hs with h | h
          · exact hla s h
          · exact hlb s h, by rw [List.prod_append, hpa, hpb]⟩
      inv_mem' := fun {a} ⟨la, hla, hpa⟩ =>
        ⟨la.reverse.map Inv.inv, fun s hs => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
          exact hS.1 t (hla t (List.mem_reverse.1 ht)), by
          rw [list_reverse_map_inv_prod, hpa]⟩ }
  have hle : Subgroup.closure (S : Set G) ≤ K :=
    (Subgroup.closure_le K).2 fun s hs => ⟨[s], by simpa using hs, by simp⟩
  have hg : g ∈ Subgroup.closure (S : Set G) := by
    rw [hS.2]
    exact Subgroup.mem_top g
  exact hle hg

private lemma exists_word_wordLength {G : Type u} [Group G] {S : Finset G} (hS : IsSymmGenSet S)
    (g : G) : ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = wordLength S g ∧ l.prod = g := by
  obtain ⟨l₀, hl₀, hp₀⟩ := exists_word_of_symmGen hS g
  exact Nat.sInf_mem (s := {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = n ∧ l.prod = g})
    ⟨l₀.length, l₀, hl₀, rfl, hp₀⟩

private lemma wordLength_le_of_list {G : Type u} [Group G] (S : Finset G) {l : List G}
    (hl : ∀ s ∈ l, s ∈ S) : wordLength S l.prod ≤ l.length :=
  Nat.sInf_le ⟨l, hl, rfl, rfl⟩

private lemma wordLength_one {G : Type u} [Group G] (S : Finset G) : wordLength S 1 = 0 :=
  Nat.eq_zero_of_le_zero (wordLength_le_of_list (l := []) S (by simp))

private lemma wordLength_le_one_of_mem {G : Type u} [Group G] {S : Finset G} {s : G} (hs : s ∈ S) :
    wordLength S s ≤ 1 := by
  simpa using wordLength_le_of_list (l := [s]) S (by simpa using hs)

private lemma wordLength_mul_le {G : Type u} [Group G] {S : Finset G} (hS : IsSymmGenSet S)
    (g h : G) : wordLength S (g * h) ≤ wordLength S g + wordLength S h := by
  obtain ⟨lg, hlg, hlen_g, hpg⟩ := exists_word_wordLength hS g
  obtain ⟨lh, hlh, hlen_h, hph⟩ := exists_word_wordLength hS h
  have hle := wordLength_le_of_list (l := lg ++ lh) S fun s hs => by
    rcases List.mem_append.1 hs with h1 | h2
    · exact hlg s h1
    · exact hlh s h2
  simpa [List.prod_append, hpg, hph, hlen_g, hlen_h] using hle

private lemma wordLength_inv {G : Type u} [Group G] {S : Finset G} (hS : IsSymmGenSet S) (g : G) :
    wordLength S g⁻¹ = wordLength S g := by
  have hle : ∀ x : G, wordLength S x⁻¹ ≤ wordLength S x := fun x => by
    obtain ⟨l, hl, hlen, hp⟩ := exists_word_wordLength hS x
    have h1 := wordLength_le_of_list (l := l.reverse.map Inv.inv) S fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      exact hS.1 t (hl t (List.mem_reverse.1 ht))
    rw [list_reverse_map_inv_prod, hp, List.length_map, List.length_reverse, hlen] at h1
    exact h1
  exact le_antisymm (hle g) (by simpa using hle g⁻¹)

private lemma abs_sub_le_mul_wordLength_right {G : Type u} [Group G] {S : Finset G}
    (hS : IsSymmGenSet S) {q : G → ℝ} {L : ℝ}
    (hstep : ∀ s ∈ S, ∀ x : G, |q (s * x) - q x| ≤ L) (g x : G) :
    |q (g * x) - q x| ≤ L * (wordLength S g : ℝ) := by
  obtain ⟨l, hl, hlen, hp⟩ := exists_word_wordLength hS g
  rw [← hlen, ← hp]
  clear hlen hp g
  induction l generalizing x with
  | nil => simp
  | cons s ss ih =>
    have h1 : |q (s * (ss.prod * x)) - q (ss.prod * x)| ≤ L := hstep s (hl s (by simp)) _
    have h2' : |q (ss.prod * x) - q x| ≤ L * (ss.length : ℝ) :=
      ih x fun t ht => hl t (List.mem_cons_of_mem s ht)
    have h3 : |q ((s :: ss).prod * x) - q x| ≤
        |q (s * (ss.prod * x)) - q (ss.prod * x)| + |q (ss.prod * x) - q x| := by
      simpa [List.prod_cons, mul_assoc] using
        abs_sub_le (q (s * (ss.prod * x))) (q (ss.prod * x)) (q x)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma abs_sub_le_mul_wordLength_left {G : Type u} [Group G] {S : Finset G}
    (hS : IsSymmGenSet S) {q : G → ℝ} {L : ℝ}
    (hstep : ∀ s ∈ S, ∀ x : G, |q (x * s) - q x| ≤ L) (g x : G) :
    |q (x * g) - q x| ≤ L * (wordLength S g : ℝ) := by
  obtain ⟨l, hl, hlen, hp⟩ := exists_word_wordLength hS g
  rw [← hlen, ← hp]
  clear hlen hp g
  induction l generalizing x with
  | nil => simp
  | cons s ss ih =>
    have h1 : |q (x * s) - q x| ≤ L := hstep s (hl s (by simp)) x
    have h2 : |q ((x * s) * ss.prod) - q (x * s)| ≤ L * (ss.length : ℝ) :=
      ih (x * s) fun t ht => hl t (List.mem_cons_of_mem s ht)
    have h3 : |q (x * (s :: ss).prod) - q x| ≤
        |q ((x * s) * ss.prod) - q (x * s)| + |q (x * s) - q x| := by
      simpa [List.prod_cons, mul_assoc] using
        abs_sub_le (q ((x * s) * ss.prod)) (q (x * s)) (q x)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma leftWordDist_self {G : Type u} [Group G] (S : Finset G) (x : G) :
    leftWordDist S x x = 0 := by
  simp [leftWordDist, wordLength_one]

private lemma rightWordDist_self {G : Type u} [Group G] (S : Finset G) (x : G) :
    rightWordDist S x x = 0 := by
  simp [rightWordDist, wordLength_one]

private lemma leftWordDist_triangle {G : Type u} [Group G] {S : Finset G} (hS : IsSymmGenSet S)
    (x y z : G) : leftWordDist S x z ≤ leftWordDist S x y + leftWordDist S y z := by
  simp only [leftWordDist, ← Nat.cast_add]
  exact Nat.cast_le.2 (by
    have heq : x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) := by group
    rw [heq]
    exact wordLength_mul_le hS _ _)

private lemma rightWordDist_triangle {G : Type u} [Group G] {S : Finset G} (hS : IsSymmGenSet S)
    (x y z : G) : rightWordDist S x z ≤ rightWordDist S x y + rightWordDist S y z := by
  simp only [rightWordDist, ← Nat.cast_add]
  exact Nat.cast_le.2 (by
    have heq : z * x⁻¹ = (z * y⁻¹) * (y * x⁻¹) := by group
    rw [heq]
    exact (wordLength_mul_le hS _ _).trans_eq (Nat.add_comm _ _))

/-- Criterion building `IsCoarseQuotient` (with `K = 1/2`) from a Lipschitz bound and exact unit
integer increment/decrement moves of bounded distance `c`. -/
private lemma isCoarseQuotient_of_unit_steps {X : Type u} {d : X → X → ℝ}
    (hd_refl : ∀ x : X, d x x = 0)
    (hd_tri : ∀ x y z : X, d x z ≤ d x y + d y z)
    {q : X → ℤ} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlip : ∀ x y : X, |(q y : ℝ) - (q x : ℝ)| ≤ L * d x y)
    (hup : ∀ x : X, ∃ y : X, d x y ≤ c ∧ q y = q x + 1)
    (hdown : ∀ x : X, ∃ y : X, d x y ≤ c ∧ q y = q x - 1) :
    IsCoarseQuotient d (fun x => (q x : ℝ)) := by
  have hshift : ∀ (m : ℤ) (x : X), ∃ y : X, d x y ≤ c * (m.natAbs : ℝ) ∧ q y = q x + m := by
    have hnat_up : ∀ (n : ℕ) (x : X), ∃ y : X, d x y ≤ c * (n : ℝ) ∧ q y = q x + (n : ℤ) := by
      intro n
      induction n with
      | zero => exact fun x => ⟨x, by simp [hd_refl], by simp⟩
      | succ n ih =>
        intro x
        obtain ⟨y, hdy, hqy⟩ := ih x
        obtain ⟨z, hdz, hqz⟩ := hup y
        refine ⟨z, ?_, by omega⟩
        have ht := hd_tri x y z
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
    have hnat_dn : ∀ (n : ℕ) (x : X), ∃ y : X, d x y ≤ c * (n : ℝ) ∧ q y = q x - (n : ℤ) := by
      intro n
      induction n with
      | zero => exact fun x => ⟨x, by simp [hd_refl], by simp⟩
      | succ n ih =>
        intro x
        obtain ⟨y, hdy, hqy⟩ := ih x
        obtain ⟨z, hdz, hqz⟩ := hdown y
        refine ⟨z, ?_, by omega⟩
        have ht := hd_tri x y z
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
    intro m x
    by_cases hm : 0 ≤ m
    · obtain ⟨y, hdy, hqy⟩ := hnat_up m.natAbs x
      exact ⟨y, hdy, by omega⟩
    · obtain ⟨y, hdy, hqy⟩ := hnat_dn m.natAbs x
      exact ⟨y, hdy, by omega⟩
  refine ⟨1 / 2, by norm_num, fun R hR => ?_⟩
  refine ⟨max (L * R) (c * (R + 1)), lt_max_of_lt_left (mul_pos hL hR), fun x => ⟨?_, ?_⟩⟩
  · intro y hdy
    exact (hlip x y).trans ((mul_le_mul_of_nonneg_left hdy hL.le).trans (le_max_left _ _))
  · intro r hr
    let k : ℤ := ⌊r + 1 / 2⌋
    have hk1 : (k : ℝ) ≤ r + 1 / 2 := Int.floor_le (r + 1 / 2)
    have hk2 : r + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (r + 1 / 2)
    have hrk : |r - (k : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    let m : ℤ := k - q x
    have hm_abs : ((m.natAbs : ℕ) : ℝ) ≤ R + 1 := by
      have hcast : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      have hm_eq : (m : ℝ) = (k : ℝ) - (q x : ℝ) := by simp [m]
      rw [hcast, hm_eq]
      have hr' : |r - (q x : ℝ)| ≤ R := hr
      have h1 : |(k : ℝ) - (q x : ℝ)| ≤ |(k : ℝ) - r| + |r - (q x : ℝ)| := abs_sub_le _ _ _
      have h2 : |(k : ℝ) - r| ≤ 1 / 2 := by rwa [abs_sub_comm]
      linarith
    obtain ⟨y, hdy, hqy⟩ := hshift m x
    refine ⟨y, hdy.trans ((mul_le_mul_of_nonneg_left hm_abs hc.le).trans (le_max_right _ _)), ?_⟩
    have hqy' : q y = k := by omega
    simpa [hqy'] using hrk

private lemma isCocycleBounded_of_rightCoarseQuotient {G : Type u} [Group G] {S : Finset G}
    {q : G → ℝ} (hq : IsCoarseQuotient (rightWordDist S) q) :
    IsCocycleBounded q := by
  obtain ⟨_, _, hR⟩ := hq
  intro s
  let R : ℝ := (wordLength S s⁻¹ : ℝ) + 1
  have hRpos : 0 < R := by positivity
  obtain ⟨T, _, hT⟩ := hR R hRpos
  refine ⟨T, Set.forall_mem_range.2 fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_sub_comm]
  refine (hT x).1 (s⁻¹ * x) ?_
  simp only [rightWordDist, mul_inv_cancel_right, R]
  linarith

private lemma isCocycleBounded_of_step {G : Type u} [Group G] {S : Finset G}
    (hS : IsSymmGenSet S) {q : G → ℝ} {L : ℝ}
    (hstep : ∀ s ∈ S, ∀ x : G, |q (s * x) - q x| ≤ L) : IsCocycleBounded q := by
  intro s
  refine ⟨L * (wordLength S s⁻¹ : ℝ), Set.forall_mem_range.2 fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact abs_sub_le_mul_wordLength_right hS hstep s⁻¹ x

/-! ### The drift-toward-zero Bass-Serre automaton: algebra, Lyapunov drift, and coupling -/

private lemma zmod3_cases (b : ZMod 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma zmod3_ne_10 : (1 : ZMod 3) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  norm_num at this

private lemma zmod3_ne_20 : (2 : ZMod 3) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  change 2 = 0 at hval
  omega

private lemma zmod3_ne_21 : (2 : ZMod 3) ≠ 1 := by
  intro h
  have hval := congrArg ZMod.val h
  change 2 = 1 at hval
  omega

private lemma driftStep_zero_zero : driftStep 0 0 = 0 := by
  simp [driftStep, zmod3_ne_10.symm, zmod3_ne_20.symm]

private lemma driftStep_one (z : ℤ) : driftStep z 1 = z + 1 := by
  simp [driftStep]

private lemma driftStep_two (z : ℤ) : driftStep z 2 = z - 1 := by
  simp [driftStep, zmod3_ne_21]

private lemma driftStep_zero (z : ℤ) :
    driftStep z 0 = if 0 < z then z - 1 else if z < 0 then z + 1 else 0 := by
  simp [driftStep, zmod3_ne_10.symm, zmod3_ne_20.symm]

private lemma driftStep_step_bound (z : ℤ) (b : ZMod 3) : |driftStep z b - z| ≤ 1 := by
  rcases zmod3_cases b with rfl | rfl | rfl
  · rw [driftStep_zero]
    split_ifs <;> rw [abs_le] <;> constructor <;> omega
  · rw [driftStep_one]
    norm_num
  · rw [driftStep_two]
    norm_num

private lemma driftStep_nonexpansive (z₁ z₂ : ℤ) (b : ZMod 3) :
    |driftStep z₁ b - driftStep z₂ b| ≤ |z₁ - z₂| := by
  rcases zmod3_cases b with rfl | rfl | rfl
  · rw [driftStep_zero, driftStep_zero]
    rcases le_total 0 (z₁ - z₂) with hle | hle
    · rw [abs_of_nonneg hle]
      split_ifs <;> rw [abs_le] <;> constructor <;> omega
    · rw [abs_of_nonpos hle]
      split_ifs <;> rw [abs_le] <;> constructor <;> omega
  · rw [driftStep_one, driftStep_one, add_sub_add_right_eq_sub]
  · rw [driftStep_two, driftStep_two, sub_sub_sub_cancel_right]

private lemma driftStep_symbol_diff (z : ℤ) (b₁ b₂ : ZMod 3) :
    |driftStep z b₁ - driftStep z b₂| ≤ 2 := by
  have h1 := driftStep_step_bound z b₁
  have h2 := driftStep_step_bound z b₂
  have h3 := abs_sub_le (driftStep z b₁) z (driftStep z b₂)
  rw [abs_sub_comm z (driftStep z b₂)] at h3
  omega

private lemma driftStep_zero_strict_contract {v : ℤ} (hv : v ≠ 0) :
    |driftStep 0 0 - driftStep v 0| = |v| - 1 := by
  rw [driftStep_zero_zero, driftStep_zero, zero_sub, abs_neg]
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · rw [if_neg (by omega), if_pos hlt, abs_of_neg hlt, abs_of_nonpos (by omega)]; omega
  · rw [if_pos hgt, abs_of_pos hgt, abs_of_nonneg (by omega)]

private lemma foldDrift_prepend_zero (f : ℤ → ZMod 3) (start : ℤ)
    (h0 : f (start - 1) = 0) :
    ∀ n : ℕ, foldDrift f (start - 1) (n + 1) = foldDrift f start n
  | 0 => by
    simp only [foldDrift, Nat.cast_zero, add_zero, h0]
    exact driftStep_zero_zero
  | n + 1 => by
    change driftStep (foldDrift f (start - 1) (n + 1)) (f (start - 1 + ((n + 1 : ℕ) : ℤ))) =
      driftStep (foldDrift f start n) (f (start + (n : ℤ)))
    rw [foldDrift_prepend_zero f start h0 n]
    have hidx : start - 1 + ((n + 1 : ℕ) : ℤ) = start + (n : ℤ) := by
      push_cast
      ring
    rw [hidx]

private lemma foldDrift_of_ge_depth (f : ℤ →₀ ZMod 3) (m : ℤ) {L : ℕ}
    (hL : supportDepth f.support m ≤ L) :
    foldDrift (fun j => f j) (m - (L : ℤ)) L = driftFoldAt f m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction d with
  | zero => simp [driftFoldAt]
  | succ d ih =>
    let N := supportDepth f.support m + d
    have hlow : f (m - ((N + 1 : ℕ) : ℤ)) = 0 := by
      by_contra hne
      have hmem : m - ((N + 1 : ℕ) : ℤ) ∈ f.support := Finsupp.mem_support_iff.2 hne
      have hsup : (m - (m - ((N + 1 : ℕ) : ℤ))).toNat ≤ supportDepth f.support m :=
        Finset.le_sup (f := fun j => (m - j).toNat) hmem
      have hN : supportDepth f.support m ≤ N := Nat.le_add_right _ _
      omega
    have hstart : m - ((N + 1 : ℕ) : ℤ) = (m - (N : ℤ)) - 1 := by
      push_cast
      ring
    change foldDrift (fun j => f j) (m - ((N + 1 : ℕ) : ℤ)) (N + 1) = driftFoldAt f m
    rw [hstart, foldDrift_prepend_zero (fun j => f j) (m - (N : ℤ)) (hstart ▸ hlow) N]
    exact ih (Nat.le_add_right _ _)

private lemma driftFoldAt_eq_of_forall_lt {f : ℤ →₀ ZMod 3} {m : ℤ} {L : ℕ}
    (hsupp : ∀ j : ℤ, j < m - (L : ℤ) → f j = 0) :
    driftFoldAt f m = foldDrift (fun j => f j) (m - (L : ℤ)) L := by
  have hle : supportDepth f.support m ≤ L := by
    refine Finset.sup_le fun j hj => ?_
    have hge : m - (L : ℤ) ≤ j := by
      by_contra hlt
      exact Finsupp.mem_support_iff.1 hj (hsupp j (lt_of_not_ge hlt))
    omega
  exact (foldDrift_of_ge_depth f m hle).symm

private lemma driftFoldAt_zero (m : ℤ) : driftFoldAt (0 : ℤ →₀ ZMod 3) m = 0 := by
  rw [driftFoldAt_eq_of_forall_lt (L := 0) fun _ _ => rfl]
  rfl

private lemma driftFoldAt_succ (f : ℤ →₀ ZMod 3) (m : ℤ) :
    driftFoldAt f (m + 1) = driftStep (driftFoldAt f m) (f m) := by
  let L := max (supportDepth f.support m) (supportDepth f.support (m + 1))
  have h1 : driftFoldAt f m = foldDrift (fun j => f j) (m - (L : ℤ)) L :=
    (foldDrift_of_ge_depth f m (le_max_left _ _)).symm
  have h2 : driftFoldAt f (m + 1) = foldDrift (fun j => f j) (m + 1 - ((L + 1 : ℕ) : ℤ)) (L + 1) :=
    (foldDrift_of_ge_depth f (m + 1) ((le_max_right _ _).trans (Nat.le_succ L))).symm
  have hst : m + 1 - ((L + 1 : ℕ) : ℤ) = m - (L : ℤ) := by
    push_cast
    ring
  rw [h2, hst, foldDrift, ← h1]
  have hidx : m - (L : ℤ) + (L : ℤ) = m := by ring
  rw [hidx]

private lemma driftFoldAt_congr {f g : ℤ →₀ ZMod 3} {m : ℤ} (h : ∀ j < m, f j = g j) :
    driftFoldAt f m = driftFoldAt g m := by
  let L := max (supportDepth f.support m) (supportDepth g.support m)
  rw [← foldDrift_of_ge_depth f m (le_max_left _ _) (L := L),
    ← foldDrift_of_ge_depth g m (le_max_right _ _) (L := L)]
  have hfg : ∀ k ≤ L,
      foldDrift (fun j => f j) (m - (L : ℤ)) k = foldDrift (fun j => g j) (m - (L : ℤ)) k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [foldDrift, ih (Nat.le_of_succ_le hk)]
      rw [h (m - (L : ℤ) + (k : ℤ)) (by omega)]
  exact hfg L le_rfl

private lemma driftFoldAt_single_change_le {f g : ℤ →₀ ZMod 3} (j₀ m : ℤ)
    (h : ∀ j : ℤ, j ≠ j₀ → f j = g j) :
    |driftFoldAt f m - driftFoldAt g m| ≤ 2 := by
  let L := max (supportDepth f.support m) (supportDepth g.support m)
  rw [← foldDrift_of_ge_depth f m (le_max_left _ _) (L := L),
    ← foldDrift_of_ge_depth g m (le_max_right _ _) (L := L)]
  have hfg : ∀ k : ℕ,
      |foldDrift (fun j => f j) (m - (L : ℤ)) k -
        foldDrift (fun j => g j) (m - (L : ℤ)) k| ≤
      if m - (L : ℤ) + (k : ℤ) ≤ j₀ then 0 else 2 := by
    intro k
    induction k with
    | zero =>
      simp only [foldDrift, sub_self, abs_zero]
      split_ifs <;> omega
    | succ k ih =>
      simp only [foldDrift]
      set idx := m - (L : ℤ) + (k : ℤ)
      by_cases hlt : idx < j₀
      · have hle1 : idx ≤ j₀ := hlt.le
        have hle2 : m - (L : ℤ) + ((k + 1 : ℕ) : ℤ) ≤ j₀ := by omega
        rw [if_pos hle1] at ih
        rw [if_pos hle2, h idx hlt.ne]
        have heq : foldDrift (fun j => f j) (m - (L : ℤ)) k =
            foldDrift (fun j => g j) (m - (L : ℤ)) k :=
          sub_eq_zero.1 (abs_nonpos_iff.1 ih)
        simp [heq]
      · by_cases heq_idx : idx = j₀
        · have hle1 : idx ≤ j₀ := heq_idx.le
          have hgt2 : ¬ m - (L : ℤ) + ((k + 1 : ℕ) : ℤ) ≤ j₀ := by omega
          rw [if_pos hle1] at ih
          rw [if_neg hgt2]
          have heq : foldDrift (fun j => f j) (m - (L : ℤ)) k =
              foldDrift (fun j => g j) (m - (L : ℤ)) k :=
            sub_eq_zero.1 (abs_nonpos_iff.1 ih)
          rw [heq]
          exact driftStep_symbol_diff _ _ _
        · have hgt1 : idx > j₀ := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq_idx)
          have hgt2 : ¬ m - (L : ℤ) + ((k + 1 : ℕ) : ℤ) ≤ j₀ := by omega
          have hgt1' : ¬ idx ≤ j₀ := not_le_of_gt hgt1
          rw [if_neg hgt1'] at ih
          rw [if_neg hgt2, h idx heq_idx]
          exact (driftStep_nonexpansive _ _ _).trans ih
  refine (hfg L).trans ?_
  split_ifs <;> norm_num

private lemma shiftFinsupp_apply {A : Type*} [Zero A] (k : ℤ) (f : ℤ →₀ A) (j : ℤ) :
    shiftFinsupp k f j = f (j - k) := by
  simp [shiftFinsupp, Equiv.addRight, sub_eq_add_neg]

private lemma shiftFinsupp_zero {A : Type*} [Zero A] (f : ℤ →₀ A) :
    shiftFinsupp 0 f = f := by
  ext j
  simp [shiftFinsupp_apply]

private lemma shiftFinsupp_add_index {A : Type*} [Zero A] (k l : ℤ) (f : ℤ →₀ A) :
    shiftFinsupp (k + l) f = shiftFinsupp k (shiftFinsupp l f) := by
  ext j
  simp only [shiftFinsupp_apply]
  congr 1
  ring

private lemma shiftFinsupp_map_add {A : Type*} [AddZeroClass A] (k : ℤ) (f g : ℤ →₀ A) :
    shiftFinsupp k (f + g) = shiftFinsupp k f + shiftFinsupp k g := by
  ext j
  simp [shiftFinsupp_apply]

private lemma shiftFinsupp_map_zero {A : Type*} [Zero A] (k : ℤ) :
    shiftFinsupp k (0 : ℤ →₀ A) = 0 := by
  ext j
  simp [shiftFinsupp_apply]

private lemma shiftFinsupp_map_neg {A : Type*} [AddGroup A] (k : ℤ) (f : ℤ →₀ A) :
    shiftFinsupp k (-f) = -shiftFinsupp k f := by
  ext j
  simp [shiftFinsupp_apply]

private lemma shiftFinsupp_single {A : Type*} [Zero A] (k j : ℤ) (a : A) :
    shiftFinsupp k (Finsupp.single j a) = Finsupp.single (j + k) a := by
  simp [shiftFinsupp, Equiv.addRight]

private lemma driftFoldAt_shift (k : ℤ) (f : ℤ →₀ ZMod 3) (m : ℤ) :
    driftFoldAt (shiftFinsupp k f) (m + k) = driftFoldAt f m := by
  let L := max (supportDepth f.support m) (supportDepth (shiftFinsupp k f).support (m + k))
  rw [← foldDrift_of_ge_depth (shiftFinsupp k f) (m + k) (le_max_right _ _) (L := L),
    ← foldDrift_of_ge_depth f m (le_max_left _ _) (L := L)]
  have heq : ∀ n : ℕ,
      foldDrift (fun j => shiftFinsupp k f j) (m + k - (L : ℤ)) n =
        foldDrift (fun j => f j) (m - (L : ℤ)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [foldDrift]
      rw [ih, shiftFinsupp_apply]
      have hidx : m + k - (L : ℤ) + (n : ℤ) - k = m - (L : ℤ) + (n : ℤ) := by ring
      rw [hidx]
  exact heq L

/-- Exact one-step Lyapunov contraction `(1/3) ∑_{b ∈ ZMod 3} (3/2)^|step(z, b)| ≤ (17/18) (3/2)^|z|
+ 7/18`. -/
private lemma lyapunov_one_step (z : ℤ) :
    ((3 : ℝ)⁻¹) * ∑ b : ZMod 3, ((3 : ℝ) / 2) ^ (driftStep z b).natAbs ≤
      (17 / 18 : ℝ) * ((3 : ℝ) / 2) ^ z.natAbs + 7 / 18 := by
  have hsum : ∀ g : ZMod 3 → ℝ, ∑ b : ZMod 3, g b = g 0 + g 1 + g 2 := fun g =>
    Fin.sum_univ_three g
  rw [hsum]
  by_cases hz0 : z = 0
  · rw [hz0]
    rw [driftStep_zero_zero, driftStep_one, driftStep_two]
    norm_num
  · by_cases hzp : 0 < z
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, z = (k : ℤ) + 1 := ⟨(z - 1).toNat, by omega⟩
      have ha0 : (driftStep z 0).natAbs = k := by rw [driftStep_zero, if_pos hzp]; omega
      have ha1 : (driftStep z 1).natAbs = k + 2 := by rw [driftStep_one]; omega
      have ha2 : (driftStep z 2).natAbs = k := by rw [driftStep_two]; omega
      have haz : z.natAbs = k + 1 := by omega
      rw [ha0, ha1, ha2, haz, pow_succ, pow_succ]
      have hpk : 0 ≤ ((3 : ℝ) / 2) ^ k := by positivity
      linarith
    · have hzn : z < 0 := lt_of_le_of_ne (le_of_not_gt hzp) hz0
      obtain ⟨k, hk⟩ : ∃ k : ℕ, z = -((k : ℤ) + 1) := ⟨(-z - 1).toNat, by omega⟩
      have ha0 : (driftStep z 0).natAbs = k := by
        rw [driftStep_zero, if_neg hzp, if_pos hzn]; omega
      have ha1 : (driftStep z 1).natAbs = k := by rw [driftStep_one]; omega
      have ha2 : (driftStep z 2).natAbs = k + 2 := by rw [driftStep_two]; omega
      have haz : z.natAbs = k + 1 := by omega
      rw [ha0, ha1, ha2, haz, pow_succ, pow_succ]
      have hpk : 0 ≤ ((3 : ℝ) / 2) ^ k := by positivity
      linarith

/-- Iterated walk on `ℤ` driven by a word `w : Fin T → ZMod 3` from initial state `z₀`. -/
private def runDrift : ∀ {T : ℕ}, ℤ → (Fin T → ZMod 3) → ℤ
  | 0, z₀, _ => z₀
  | T + 1, z₀, w => driftStep (runDrift z₀ (fun i : Fin T => w i.castSucc)) (w (Fin.last T))

private lemma runDrift_append_split {A B : ℕ} (z₀ : ℤ) (w : Fin (A + B) → ZMod 3) :
    runDrift z₀ w =
      runDrift (runDrift z₀ (fun i : Fin A => w (Fin.castAdd B i)))
        (fun j : Fin B => w (Fin.natAdd A j)) := by
  induction B with
  | zero =>
    congr 1
  | succ B ih =>
    simp only [runDrift]
    congr 1
    exact ih (fun i : Fin (A + B) => w i.castSucc)

private lemma uniform_avg_step {T : ℕ} (Φ : ℤ → ℝ) (z₀ : ℤ) :
    ((3 : ℝ) ^ (T + 1))⁻¹ * ∑ w : Fin (T + 1) → ZMod 3, Φ (runDrift z₀ w) =
      ((3 : ℝ) ^ T)⁻¹ * ∑ u : Fin T → ZMod 3,
        ((3 : ℝ)⁻¹ * ∑ b : ZMod 3, Φ (driftStep (runDrift z₀ u) b)) := by
  let e : (Fin (T + 1) → ZMod 3) ≃ (Fin T → ZMod 3) × ZMod 3 :=
    (Fin.snocEquiv fun _ : Fin (T + 1) => ZMod 3).symm.trans (Equiv.prodComm _ _)
  have hsum : ∑ w : Fin (T + 1) → ZMod 3, Φ (runDrift z₀ w) =
      ∑ u : Fin T → ZMod 3, ∑ b : ZMod 3, Φ (driftStep (runDrift z₀ u) b) := by
    rw [← (Fin.snocEquiv fun _ : Fin (T + 1) => ZMod 3).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_
    simp [runDrift, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsum, pow_succ, mul_inv, mul_assoc, Finset.mul_sum]

/-- Uniform exponential moment bound `E[(3/2)^|z_T|] ≤ 7` for all walk lengths `T : ℕ`. -/
private lemma uniform_lyapunov_le_seven :
    ∀ T : ℕ, ((3 : ℝ) ^ T)⁻¹ *
      ∑ w : Fin T → ZMod 3, ((3 : ℝ) / 2) ^ (runDrift 0 w).natAbs ≤ 7
  | 0 => by simp [runDrift]
  | T + 1 => by
    rw [uniform_avg_step (fun z => ((3 : ℝ) / 2) ^ z.natAbs) 0]
    have hcard : (∑ _u : Fin T → ZMod 3, (1 : ℝ)) = (3 : ℝ) ^ T := by
      simp [ZMod.card]
    have hle : ∑ u : Fin T → ZMod 3,
          ((3 : ℝ)⁻¹ * ∑ b : ZMod 3, ((3 : ℝ) / 2) ^ (driftStep (runDrift 0 u) b).natAbs) ≤
        ∑ u : Fin T → ZMod 3,
          ((17 / 18 : ℝ) * ((3 : ℝ) / 2) ^ (runDrift 0 u).natAbs + 7 / 18) :=
      Finset.sum_le_sum fun u _ => lyapunov_one_step (runDrift 0 u)
    calc
      ((3 : ℝ) ^ T)⁻¹ * ∑ u : Fin T → ZMod 3,
          ((3 : ℝ)⁻¹ * ∑ b : ZMod 3, ((3 : ℝ) / 2) ^ (driftStep (runDrift 0 u) b).natAbs)
          ≤ ((3 : ℝ) ^ T)⁻¹ * ∑ u : Fin T → ZMod 3,
              ((17 / 18 : ℝ) * ((3 : ℝ) / 2) ^ (runDrift 0 u).natAbs + 7 / 18) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (17 / 18 : ℝ) * (((3 : ℝ) ^ T)⁻¹ *
            ∑ u : Fin T → ZMod 3, ((3 : ℝ) / 2) ^ (runDrift 0 u).natAbs) + 7 / 18 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have h3 : (3 : ℝ) ^ T ≠ 0 := by positivity
            have hc : ∑ _u : Fin T → ZMod 3, (7 / 18 : ℝ) = (7 / 18 : ℝ) * (3 : ℝ) ^ T := by
              rw [← mul_one (7 / 18 : ℝ), ← Finset.sum_mul]
              simp [ZMod.card, mul_comm]
            rw [hc]
            field_simp [h3]
      _ ≤ (17 / 18 : ℝ) * 7 + 7 / 18 := by linarith [uniform_lyapunov_le_seven T]
      _ = 7 := by norm_num

/-- Uniform exponential tail bound `P(|z_T| ≥ M) ≤ 7 * (2/3)^M` for every `T, M : ℕ`. -/
private lemma uniform_tail_le (T M : ℕ) :
    ((3 : ℝ) ^ T)⁻¹ *
      ∑ w : Fin T → ZMod 3, (if M ≤ (runDrift 0 w).natAbs then (1 : ℝ) else 0) ≤
      7 * ((2 : ℝ) / 3) ^ M := by
  have hpt : ∀ z : ℤ,
      ((3 : ℝ) / 2) ^ M * (if M ≤ z.natAbs then (1 : ℝ) else 0) ≤
        ((3 : ℝ) / 2) ^ z.natAbs := fun z => by
    split_ifs with h
    · rw [mul_one]
      exact pow_le_pow_right₀ (by norm_num) h
    · simp only [mul_zero]
      positivity
  have hsum : ((3 : ℝ) / 2) ^ M * (((3 : ℝ) ^ T)⁻¹ *
        ∑ w : Fin T → ZMod 3, (if M ≤ (runDrift 0 w).natAbs then (1 : ℝ) else 0)) ≤ 7 := by
    calc
      ((3 : ℝ) / 2) ^ M * (((3 : ℝ) ^ T)⁻¹ *
          ∑ w : Fin T → ZMod 3, (if M ≤ (runDrift 0 w).natAbs then (1 : ℝ) else 0))
          = ((3 : ℝ) ^ T)⁻¹ * ∑ w : Fin T → ZMod 3,
              (((3 : ℝ) / 2) ^ M * (if M ≤ (runDrift 0 w).natAbs then (1 : ℝ) else 0)) := by
            rw [← mul_assoc, mul_comm (((3 : ℝ) / 2) ^ M), mul_assoc, Finset.mul_sum]
      _ ≤ ((3 : ℝ) ^ T)⁻¹ * ∑ w : Fin T → ZMod 3, ((3 : ℝ) / 2) ^ (runDrift 0 w).natAbs :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hpt _) (by positivity)
      _ ≤ 7 := uniform_lyapunov_le_seven T
  have hinv : ((2 : ℝ) / 3) ^ M * ((3 : ℝ) / 2) ^ M = 1 := by
    rw [← mul_pow]
    norm_num
  have hpos : 0 ≤ ((2 : ℝ) / 3) ^ M := by positivity
  have hm := mul_le_mul_of_nonneg_left hsum hpos
  calc
    ((3 : ℝ) ^ T)⁻¹ * ∑ w : Fin T → ZMod 3,
        (if M ≤ (runDrift 0 w).natAbs then (1 : ℝ) else 0)
        = (((2 : ℝ) / 3) ^ M * ((3 : ℝ) / 2) ^ M) * (((3 : ℝ) ^ T)⁻¹ *
            ∑ w : Fin T → ZMod 3, (if M ≤ (runDrift 0 w).natAbs then (1 : ℝ) else 0)) := by
          rw [hinv, one_mul]
    _ = ((2 : ℝ) / 3) ^ M * (((3 : ℝ) / 2) ^ M * (((3 : ℝ) ^ T)⁻¹ *
            ∑ w : Fin T → ZMod 3, (if M ≤ (runDrift 0 w).natAbs then (1 : ℝ) else 0))) := by
          ring
    _ ≤ ((2 : ℝ) / 3) ^ M * 7 := hm
    _ = 7 * ((2 : ℝ) / 3) ^ M := mul_comm _ _

/-- Synchronous coupling properties of `runDrift`: non-expansiveness and explicit coalescence word
reducing `|u - v|` by at least `1` whenever `u ≠ v` and `|u| ≤ M`. -/
private lemma runDrift_nonexpansive :
    ∀ {T : ℕ} (u v : ℤ) (w : Fin T → ZMod 3), |runDrift u w - runDrift v w| ≤ |u - v|
  | 0, _, _, _ => le_rfl
  | T + 1, u, v, w =>
    (driftStep_nonexpansive _ _ _).trans
      (runDrift_nonexpansive u v (fun i : Fin T => w i.castSucc))

private lemma exists_contracting_word (M : ℕ) {u v : ℤ} (huv : u ≠ v) (hu : u.natAbs ≤ M) :
    ∃ w : Fin (M + 1) → ZMod 3, |runDrift u w - runDrift v w| ≤ |u - v| - 1 := by
  let k : ℕ := u.natAbs
  let sym : ZMod 3 := if 0 ≤ u then 2 else 1
  let w : Fin (M + 1) → ZMod 3 := fun i =>
    if i.1 < k then sym else if i.1 = k then 0 else 1
  refine ⟨w, ?_⟩
  have hprefix : ∀ r : ℕ, (hr : r ≤ k) →
      runDrift u (fun i : Fin r => w ⟨i.1, lt_of_lt_of_le i.2 (hr.trans (Nat.le_succ_of_le hu))⟩) =
        (if 0 ≤ u then u - (r : ℤ) else u + (r : ℤ)) ∧
      runDrift v (fun i : Fin r => w ⟨i.1, lt_of_lt_of_le i.2 (hr.trans (Nat.le_succ_of_le hu))⟩) =
        (if 0 ≤ u then v - (r : ℤ) else v + (r : ℤ)) := by
    intro r hr
    induction r with
    | zero => simp [runDrift]
    | succ r ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hr)
      have hw : w ⟨r, lt_of_lt_of_le (Nat.lt_succ_self r) (hr.trans (Nat.le_succ_of_le hu))⟩ =
          sym := if_pos (Nat.lt_of_succ_le hr)
      simp only [runDrift, Fin.val_castSucc, Fin.val_last, ih1, ih2, hw, sym]
      by_cases h0 : 0 ≤ u
      · simp only [if_pos h0, driftStep_two, Nat.cast_add, Nat.cast_one]
        constructor <;> ring
      · simp only [if_neg h0, driftStep_one, Nat.cast_add, Nat.cast_one]
        constructor <;> ring
  have hk1 : k + 1 ≤ M + 1 := Nat.succ_le_succ hu
  have hstep_k1 :
      |runDrift u (fun i : Fin (k + 1) => w ⟨i.1, lt_of_lt_of_le i.2 hk1⟩) -
        runDrift v (fun i : Fin (k + 1) => w ⟨i.1, lt_of_lt_of_le i.2 hk1⟩)| = |u - v| - 1 := by
    obtain ⟨h1, h2⟩ := hprefix k le_rfl
    have hwk : w ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) hk1⟩ = 0 := by simp [w]
    simp only [runDrift, Fin.val_castSucc, Fin.val_last, h1, h2, hwk]
    have hu0 : (if 0 ≤ u then u - (k : ℤ) else u + (k : ℤ)) = 0 := by
      split_ifs <;> omega
    set v' : ℤ := if 0 ≤ u then v - (k : ℤ) else v + (k : ℤ)
    have hv'_diff : v' = v - u := by
      simp only [v']
      split_ifs <;> omega
    have hv' : v' ≠ 0 := by omega
    rw [hu0, driftStep_zero_strict_contract hv', hv'_diff, abs_sub_comm]
  have htail : ∀ r : ℕ, (hr : k + 1 ≤ r) → (hrM : r ≤ M + 1) →
      |runDrift u (fun i : Fin r => w ⟨i.1, lt_of_lt_of_le i.2 hrM⟩) -
        runDrift v (fun i : Fin r => w ⟨i.1, lt_of_lt_of_le i.2 hrM⟩)| ≤ |u - v| - 1 := by
    intro r hr hrM
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    induction d with
    | zero => exact hstep_k1.le
    | succ d ih =>
      simp only [runDrift, Fin.val_castSucc]
      exact (driftStep_nonexpansive _ _ _).trans
        (ih (Nat.le_add_right _ _) (Nat.le_of_succ_le hrM))
  simpa using htail (M + 1) hk1 le_rfl

private lemma block_coupling_drop (M : ℕ) (u v : ℤ) :
    ((3 : ℝ) ^ (M + 1))⁻¹ *
      ∑ w : Fin (M + 1) → ZMod 3, (|runDrift u w - runDrift v w| : ℝ) ≤
      (|u - v| : ℝ) - ((3 : ℝ) ^ (M + 1))⁻¹ *
        (if u ≠ v ∧ u.natAbs ≤ M then 1 else 0) := by
  have hcard : (∑ _w : Fin (M + 1) → ZMod 3, (1 : ℝ)) = (3 : ℝ) ^ (M + 1) := by
    simp [ZMod.card]
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (M + 1) := by positivity
  by_cases hcond : u ≠ v ∧ u.natAbs ≤ M
  · rw [if_pos hcond, mul_one]
    obtain ⟨w₀, hw₀⟩ := exists_contracting_word M hcond.1 hcond.2
    have hsum : ∑ w : Fin (M + 1) → ZMod 3, (|runDrift u w - runDrift v w| : ℝ) ≤
        (∑ _w : Fin (M + 1) → ZMod 3, (|u - v| : ℝ)) - 1 := by
      have h1 : (|runDrift u w₀ - runDrift v w₀| : ℝ) ≤ (|u - v| : ℝ) - 1 := by
        exact_mod_cast hw₀
      have h2 : ∀ w : Fin (M + 1) → ZMod 3, w ≠ w₀ →
          (|runDrift u w - runDrift v w| : ℝ) ≤ (|u - v| : ℝ) := fun w _ => by
        exact_mod_cast runDrift_nonexpansive u v w
      have hsp1 := (Finset.add_sum_erase Finset.univ
        (fun w : Fin (M + 1) → ZMod 3 => (|runDrift u w - runDrift v w| : ℝ))
        (Finset.mem_univ w₀)).symm
      have hsp2 := (Finset.add_sum_erase Finset.univ
        (fun _ : Fin (M + 1) → ZMod 3 => (|u - v| : ℝ)) (Finset.mem_univ w₀)).symm
      have herase : ∑ w ∈ Finset.univ.erase w₀, (|runDrift u w - runDrift v w| : ℝ) ≤
          ∑ _w ∈ Finset.univ.erase w₀, (|u - v| : ℝ) :=
        Finset.sum_le_sum fun w hw => h2 w (Finset.ne_of_mem_erase hw)
      linarith
    have htot : ∑ _w : Fin (M + 1) → ZMod 3, (|u - v| : ℝ) =
        (3 : ℝ) ^ (M + 1) * (|u - v| : ℝ) := by
      simp [ZMod.card]
    rw [htot] at hsum
    calc
      ((3 : ℝ) ^ (M + 1))⁻¹ * ∑ w : Fin (M + 1) → ZMod 3, (|runDrift u w - runDrift v w| : ℝ)
          ≤ ((3 : ℝ) ^ (M + 1))⁻¹ * ((3 : ℝ) ^ (M + 1) * (|u - v| : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 h3pos.le)
      _ = (|u - v| : ℝ) - ((3 : ℝ) ^ (M + 1))⁻¹ := by
            field_simp [h3pos.ne']
  · rw [if_neg hcond, mul_zero, sub_zero]
    have hsum : ∑ w : Fin (M + 1) → ZMod 3, (|runDrift u w - runDrift v w| : ℝ) ≤
        (3 : ℝ) ^ (M + 1) * (|u - v| : ℝ) := by
      calc
        ∑ w : Fin (M + 1) → ZMod 3, (|runDrift u w - runDrift v w| : ℝ)
            ≤ ∑ _w : Fin (M + 1) → ZMod 3, (|u - v| : ℝ) :=
              Finset.sum_le_sum fun w _ => by exact_mod_cast runDrift_nonexpansive u v w
        _ = (3 : ℝ) ^ (M + 1) * (|u - v| : ℝ) := by simp [ZMod.card]
    calc
      ((3 : ℝ) ^ (M + 1))⁻¹ * ∑ w : Fin (M + 1) → ZMod 3, (|runDrift u w - runDrift v w| : ℝ)
          ≤ ((3 : ℝ) ^ (M + 1))⁻¹ * ((3 : ℝ) ^ (M + 1) * (|u - v| : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 h3pos.le)
      _ = (|u - v| : ℝ) := inv_mul_cancel_left₀ h3pos.ne' _

private lemma uniform_avg_append {A B : ℕ} (Ψ : ℤ → ℤ → ℝ) (u₀ v₀ : ℤ) :
    ((3 : ℝ) ^ (A + B))⁻¹ *
      ∑ w : Fin (A + B) → ZMod 3, Ψ (runDrift u₀ w) (runDrift v₀ w) =
      ((3 : ℝ) ^ A)⁻¹ * ∑ w₁ : Fin A → ZMod 3,
        (((3 : ℝ) ^ B)⁻¹ * ∑ w₂ : Fin B → ZMod 3,
          Ψ (runDrift (runDrift u₀ w₁) w₂) (runDrift (runDrift v₀ w₁) w₂)) := by
  let e : ((Fin A → ZMod 3) × (Fin B → ZMod 3)) ≃ (Fin (A + B) → ZMod 3) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun w => (fun i => w (Fin.castAdd B i), fun j => w (Fin.natAdd A j))
      left_inv := fun p => by
        ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun w => by
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
          simp [Fin.append_left, Fin.append_right] }
  have hsum : ∑ w : Fin (A + B) → ZMod 3, Ψ (runDrift u₀ w) (runDrift v₀ w) =
      ∑ w₁ : Fin A → ZMod 3, ∑ w₂ : Fin B → ZMod 3,
        Ψ (runDrift (runDrift u₀ w₁) w₂) (runDrift (runDrift v₀ w₁) w₂) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    change Ψ (runDrift u₀ (Fin.append w₁ w₂)) (runDrift v₀ (Fin.append w₁ w₂)) = _
    rw [runDrift_append_split u₀ (Fin.append w₁ w₂),
      runDrift_append_split v₀ (Fin.append w₁ w₂)]
    simp [Fin.append_left, Fin.append_right]
  rw [hsum, pow_add, mul_inv, ← Finset.mul_sum]
  simp [Finset.mul_sum, mul_assoc]

/-- Uniform synchronous-coupling coalescence: altering a single symbol `b ↦ b - 1` at one position
and then running `R` independent uniform steps produces a squared discrepancy bounded by
`ε` for all `R ≥ R₀(ε)`, uniformly in the pre-flip prefix length `P`. -/
private lemma uniform_coupling_sq_small {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ (P R : ℕ), R₀ ≤ R →
      ((3 : ℝ) ^ (P + 1 + R))⁻¹ *
        ∑ w : Fin (P + 1 + R) → ZMod 3,
          (let z_pre := runDrift 0 (fun i : Fin P => w (Fin.castAdd R i.castSucc))
           let b₀ := w (Fin.castAdd R (Fin.last P))
           let tail : Fin R → ZMod 3 := fun j => w (Fin.natAdd (P + 1) j)
           ((runDrift (driftStep z_pre b₀) tail -
             runDrift (driftStep z_pre (b₀ - 1)) tail : ℤ) : ℝ) ^ 2) ≤ ε := by
  have h23 : Filter.Tendsto (fun M : ℕ => 28 * ((2 : ℝ) / 3) ^ M) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ) / 3 < 1)).const_mul 28
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 28 * ((2 : ℝ) / 3) ^ (M + 1) ≤ ε / 2 := by
    obtain ⟨M, hM⟩ := (h23.eventually (Iio_mem_nhds (half_pos hε))).exists
    have hle : ((2 : ℝ) / 3) ^ (M + 1) ≤ ((2 : ℝ) / 3) ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ M)
    have hlt : 28 * ((2 : ℝ) / 3) ^ M < ε / 2 := hM
    exact ⟨M, by linarith⟩
  obtain ⟨K, hKpos, hK⟩ : ∃ K : ℕ, 0 < K ∧ 8 * (3 : ℝ) ^ (M + 1) / (K : ℝ) ≤ ε / 2 := by
    let N : ℕ := ⌈16 * (3 : ℝ) ^ (M + 1) / ε⌉₊ + 1
    have hNp : 0 < N := Nat.succ_pos _
    have hNge : 16 * (3 : ℝ) ^ (M + 1) / ε ≤ (N : ℝ) := by
      have := Nat.le_ceil (16 * (3 : ℝ) ^ (M + 1) / ε)
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    refine ⟨N, hNp, ?_⟩
    rw [div_le_iff₀ (Nat.cast_pos.2 hNp)]
    have h1 := (div_le_iff₀ hε).1 hNge
    linarith
  refine ⟨K * (M + 1), fun P R hR => ?_⟩
  let edist : ℕ → ℤ → ℤ → ℝ := fun t u v =>
    ((3 : ℝ) ^ t)⁻¹ * ∑ w : Fin t → ZMod 3, (|runDrift u w - runDrift v w| : ℝ)
  let pneq : ℕ → ℤ → ℤ → ℝ := fun t u v =>
    ((3 : ℝ) ^ t)⁻¹ * ∑ w : Fin t → ZMod 3, (if runDrift u w ≠ runDrift v w then (1 : ℝ) else 0)
  let pgood : ℕ → ℤ → ℤ → ℝ := fun t u v =>
    ((3 : ℝ) ^ t)⁻¹ * ∑ w : Fin t → ZMod 3,
      (if runDrift u w ≠ runDrift v w ∧ (runDrift u w).natAbs ≤ M then (1 : ℝ) else 0)
  let ptail : ℕ → ℤ → ℝ := fun t u =>
    ((3 : ℝ) ^ t)⁻¹ * ∑ w : Fin t → ZMod 3, (if M + 1 ≤ (runDrift u w).natAbs then (1 : ℝ) else 0)
  have hpneq_mono : ∀ (a b : ℕ) (u v : ℤ), pneq (a + b) u v ≤ pneq a u v := by
    intro a b u v
    rw [show pneq (a + b) u v = ((3 : ℝ) ^ a)⁻¹ * ∑ w₁ : Fin a → ZMod 3,
        (((3 : ℝ) ^ b)⁻¹ * ∑ w₂ : Fin b → ZMod 3,
          (if runDrift (runDrift u w₁) w₂ ≠ runDrift (runDrift v w₁) w₂ then (1 : ℝ) else 0))
      from uniform_avg_append (fun a₁ a₂ => if a₁ ≠ a₂ then (1 : ℝ) else 0) u v]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w₁ _ => ?_) (by positivity)
    by_cases h : runDrift u w₁ = runDrift v w₁
    · simp [h]
    · rw [if_pos h]
      have hle : ∑ w₂ : Fin b → ZMod 3,
          (if runDrift (runDrift u w₁) w₂ ≠ runDrift (runDrift v w₁) w₂ then (1 : ℝ) else 0) ≤
          (3 : ℝ) ^ b := by
        calc
          _ ≤ ∑ _w₂ : Fin b → ZMod 3, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = (3 : ℝ) ^ b := by simp [ZMod.card]
      have hb : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hb.le)).trans_eq (inv_mul_cancel₀ hb.ne')
  have hstep_drop : ∀ (t : ℕ) (u v : ℤ),
      ((3 : ℝ) ^ (M + 1))⁻¹ * pgood t u v ≤ edist t u v - edist (t + (M + 1)) u v := by
    intro t u v
    have heq : edist (t + (M + 1)) u v = ((3 : ℝ) ^ t)⁻¹ * ∑ w₁ : Fin t → ZMod 3,
        edist (M + 1) (runDrift u w₁) (runDrift v w₁) :=
      uniform_avg_append (fun a₁ a₂ => |(a₁ : ℝ) - (a₂ : ℝ)|) u v
    have hle : ∑ w₁ : Fin t → ZMod 3, edist (M + 1) (runDrift u w₁) (runDrift v w₁) ≤
        (∑ w₁ : Fin t → ZMod 3, |(runDrift u w₁ : ℝ) - (runDrift v w₁ : ℝ)|) -
          ((3 : ℝ) ^ (M + 1))⁻¹ * ∑ w₁ : Fin t → ZMod 3,
            (if runDrift u w₁ ≠ runDrift v w₁ ∧ (runDrift u w₁).natAbs ≤ M then (1 : ℝ) else 0) :=
              by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun w₁ _ => by
        have h1 := block_coupling_drop M (runDrift u w₁) (runDrift v w₁)
        linarith
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ t)⁻¹)
    rw [mul_sub, ← heq] at hm
    have hpg : ((3 : ℝ) ^ t)⁻¹ * (((3 : ℝ) ^ (M + 1))⁻¹ * ∑ w₁ : Fin t → ZMod 3,
        (if runDrift u w₁ ≠ runDrift v w₁ ∧ (runDrift u w₁).natAbs ≤ M then (1 : ℝ) else 0)) =
        ((3 : ℝ) ^ (M + 1))⁻¹ * pgood t u v := by simp only [pgood]; ring
    have hed : ((3 : ℝ) ^ t)⁻¹ * ∑ w₁ : Fin t → ZMod 3,
        |(runDrift u w₁ : ℝ) - (runDrift v w₁ : ℝ)| = edist t u v := rfl
    rw [hpg, hed] at hm
    linarith
  have hsplit_pneq : ∀ (t : ℕ) (u v : ℤ), pneq t u v ≤ pgood t u v + ptail t u := by
    intro t u v
    simp only [pneq, pgood, ptail, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
    by_cases h1 : runDrift u w ≠ runDrift v w
    · by_cases h2 : (runDrift u w).natAbs ≤ M
      · simp [h1, h2, show ¬ M + 1 ≤ (runDrift u w).natAbs by omega]
      · simp [h1, h2, show M + 1 ≤ (runDrift u w).natAbs by omega]
    · simp only [h1, false_and, ↓reduceIte]
      split_ifs <;> norm_num
  have htel : ∀ (u v : ℤ), |u - v| ≤ 2 →
      (K : ℝ) * pneq R u v ≤
        2 * (3 : ℝ) ^ (M + 1) + ∑ j ∈ Finset.range K, ptail (j * (M + 1)) u := by
    intro u v huv
    have hsum_drop : ∑ j ∈ Finset.range K, pgood (j * (M + 1)) u v ≤
        (3 : ℝ) ^ (M + 1) * (edist 0 u v - edist (K * (M + 1)) u v) := by
      have htel0 : ∀ n : ℕ, ∑ j ∈ Finset.range n,
          (edist (j * (M + 1)) u v - edist ((j + 1) * (M + 1)) u v) =
          edist 0 u v - edist (n * (M + 1)) u v := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      have h1 : ∑ j ∈ Finset.range K, ((3 : ℝ) ^ (M + 1))⁻¹ * pgood (j * (M + 1)) u v ≤
          edist 0 u v - edist (K * (M + 1)) u v := by
        rw [← htel0 K]
        refine Finset.sum_le_sum fun j _ => ?_
        have hidx : (j + 1) * (M + 1) = j * (M + 1) + (M + 1) := by ring
        rw [hidx]
        exact hstep_drop (j * (M + 1)) u v
      rw [← Finset.mul_sum] at h1
      have h3p : (0 : ℝ) < (3 : ℝ) ^ (M + 1) := by positivity
      have hm := mul_le_mul_of_nonneg_left h1 h3p.le
      rwa [← mul_assoc, mul_inv_cancel₀ h3p.ne', one_mul] at hm
    have he0 : edist 0 u v ≤ 2 := by
      have hcast : (|u - v| : ℝ) ≤ 2 := by exact_mod_cast huv
      simpa [edist, runDrift] using hcast
    have heK : 0 ≤ edist (K * (M + 1)) u v :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    have hpg_tot : ∑ j ∈ Finset.range K, pgood (j * (M + 1)) u v ≤ 2 * (3 : ℝ) ^ (M + 1) := by
      have h3p : (0 : ℝ) ≤ (3 : ℝ) ^ (M + 1) := by positivity
      nlinarith
    calc
      (K : ℝ) * pneq R u v
          = ∑ _j ∈ Finset.range K, pneq R u v := by simp
      _ ≤ ∑ j ∈ Finset.range K, pneq (j * (M + 1)) u v := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hle : j * (M + 1) ≤ R :=
              (Nat.mul_le_mul_right (M + 1) (Nat.le_of_lt (Finset.mem_range.1 hj))).trans hR
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
            rw [hd]
            exact hpneq_mono _ _ u v
      _ ≤ ∑ j ∈ Finset.range K, (pgood (j * (M + 1)) u v + ptail (j * (M + 1)) u) :=
            Finset.sum_le_sum fun j _ => hsplit_pneq _ u v
      _ = (∑ j ∈ Finset.range K, pgood (j * (M + 1)) u v) +
            ∑ j ∈ Finset.range K, ptail (j * (M + 1)) u := Finset.sum_add_distrib
      _ ≤ 2 * (3 : ℝ) ^ (M + 1) + ∑ j ∈ Finset.range K, ptail (j * (M + 1)) u := by linarith
  -- Split `(P + 1) + R` and bound squared difference by `4 * pneq R`, then average over prefix.
  let e : ((Fin (P + 1) → ZMod 3) × (Fin R → ZMod 3)) ≃ (Fin (P + 1 + R) → ZMod 3) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun w => (fun i => w (Fin.castAdd R i), fun j => w (Fin.natAdd (P + 1) j))
      left_inv := fun p => by ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun w => by
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
          simp [Fin.append_left, Fin.append_right] }
  let uOf : (Fin (P + 1) → ZMod 3) → ℤ := fun w₁ => runDrift 0 w₁
  let vOf : (Fin (P + 1) → ZMod 3) → ℤ := fun w₁ =>
    driftStep (runDrift 0 (fun i : Fin P => w₁ i.castSucc)) (w₁ (Fin.last P) - 1)
  have hsq_le : ((3 : ℝ) ^ (P + 1 + R))⁻¹ *
      ∑ w : Fin (P + 1 + R) → ZMod 3,
        (let z_pre := runDrift 0 (fun i : Fin P => w (Fin.castAdd R i.castSucc))
         let b₀ := w (Fin.castAdd R (Fin.last P))
         let tail : Fin R → ZMod 3 := fun j => w (Fin.natAdd (P + 1) j)
         ((runDrift (driftStep z_pre b₀) tail -
           runDrift (driftStep z_pre (b₀ - 1)) tail : ℤ) : ℝ) ^ 2) ≤
      4 * (((3 : ℝ) ^ (P + 1))⁻¹ * ∑ w₁ : Fin (P + 1) → ZMod 3, pneq R (uOf w₁) (vOf w₁)) := by
    rw [← e.sum_comp, Fintype.sum_prod_type, pow_add, mul_inv]
    have hinner : ∀ w₁ : Fin (P + 1) → ZMod 3,
        ∑ w₂ : Fin R → ZMod 3,
          ((runDrift (uOf w₁) w₂ - runDrift (vOf w₁) w₂ : ℤ) : ℝ) ^ 2 ≤
        4 * ∑ w₂ : Fin R → ZMod 3,
          (if runDrift (uOf w₁) w₂ ≠ runDrift (vOf w₁) w₂ then (1 : ℝ) else 0) := by
      intro w₁
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w₂ _ => ?_
      have hd : |runDrift (uOf w₁) w₂ - runDrift (vOf w₁) w₂| ≤ 2 :=
        (runDrift_nonexpansive _ _ w₂).trans (driftStep_symbol_diff _ _ _)
      by_cases hne : runDrift (uOf w₁) w₂ ≠ runDrift (vOf w₁) w₂
      · rw [if_pos hne, mul_one]
        have hd' : |(runDrift (uOf w₁) w₂ - runDrift (vOf w₁) w₂ : ℝ)| ≤ 2 := by
          exact_mod_cast hd
        have hsq4 : ((runDrift (uOf w₁) w₂ - runDrift (vOf w₁) w₂ : ℤ) : ℝ) ^ 2 ≤ 4 := by
          rw [Int.cast_sub]; have h1 := abs_le.1 hd'; nlinarith
        simpa [if_pos hne] using hsq4
      · have heq_uv : runDrift (uOf w₁) w₂ = runDrift (vOf w₁) w₂ := not_ne_iff.1 hne
        simp [heq_uv]
    have hrew : ∑ x : Fin (P + 1) → ZMod 3, ∑ y : Fin R → ZMod 3,
        ((runDrift (driftStep (runDrift 0 (fun i : Fin P => (e (x, y)) (Fin.castAdd R i.castSucc)))
            ((e (x, y)) (Fin.castAdd R (Fin.last P))))
            (fun j : Fin R => (e (x, y)) (Fin.natAdd (P + 1) j)) -
          runDrift (driftStep (runDrift 0 (fun i : Fin P => (e (x, y)) (Fin.castAdd R i.castSucc)))
            ((e (x, y)) (Fin.castAdd R (Fin.last P)) - 1))
            (fun j : Fin R => (e (x, y)) (Fin.natAdd (P + 1) j)) : ℤ) : ℝ) ^ 2 =
        ∑ w₁ : Fin (P + 1) → ZMod 3, ∑ w₂ : Fin R → ZMod 3,
          ((runDrift (uOf w₁) w₂ - runDrift (vOf w₁) w₂ : ℤ) : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
      simp [e, Fin.append_left, Fin.append_right, uOf, vOf, runDrift]
    rw [hrew]
    have hsum_le := Finset.sum_le_sum fun w₁ (_ : w₁ ∈ Finset.univ) => hinner w₁
    have hm := mul_le_mul_of_nonneg_left hsum_le
      (by positivity : 0 ≤ ((3 : ℝ) ^ (P + 1))⁻¹ * ((3 : ℝ) ^ R)⁻¹)
    calc
      (((3 : ℝ) ^ (P + 1))⁻¹ * ((3 : ℝ) ^ R)⁻¹) * ∑ w₁ : Fin (P + 1) → ZMod 3,
          ∑ w₂ : Fin R → ZMod 3, ((runDrift (uOf w₁) w₂ - runDrift (vOf w₁) w₂ : ℤ) : ℝ) ^ 2
          ≤ (((3 : ℝ) ^ (P + 1))⁻¹ * ((3 : ℝ) ^ R)⁻¹) * ∑ w₁ : Fin (P + 1) → ZMod 3,
              4 * ∑ w₂ : Fin R → ZMod 3,
                (if runDrift (uOf w₁) w₂ ≠ runDrift (vOf w₁) w₂ then (1 : ℝ) else 0) := hm
      _ = 4 * (((3 : ℝ) ^ (P + 1))⁻¹ * ∑ w₁ : Fin (P + 1) → ZMod 3,
              pneq R (uOf w₁) (vOf w₁)) := by
            simp only [pneq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hptail_avg : ∀ t : ℕ,
      ((3 : ℝ) ^ (P + 1))⁻¹ * ∑ w₁ : Fin (P + 1) → ZMod 3, ptail t (uOf w₁) ≤
        7 * ((2 : ℝ) / 3) ^ (M + 1) := fun t => by
    have heq : ((3 : ℝ) ^ (P + 1))⁻¹ * ∑ w₁ : Fin (P + 1) → ZMod 3, ptail t (uOf w₁) =
        ((3 : ℝ) ^ (P + 1 + t))⁻¹ * ∑ w : Fin (P + 1 + t) → ZMod 3,
          (if M + 1 ≤ (runDrift 0 w).natAbs then (1 : ℝ) else 0) :=
      (uniform_avg_append (fun u _ => if M + 1 ≤ u.natAbs then (1 : ℝ) else 0) 0 0).symm
    rw [heq]
    exact uniform_tail_le (P + 1 + t) (M + 1)
  have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hKpos
  have havg_pneq : (K : ℝ) * (((3 : ℝ) ^ (P + 1))⁻¹ *
      ∑ w₁ : Fin (P + 1) → ZMod 3, pneq R (uOf w₁) (vOf w₁)) ≤
      2 * (3 : ℝ) ^ (M + 1) + (K : ℝ) * (7 * ((2 : ℝ) / 3) ^ (M + 1)) := by
    have h1 : ∑ w₁ : Fin (P + 1) → ZMod 3, (K : ℝ) * pneq R (uOf w₁) (vOf w₁) ≤
        ∑ w₁ : Fin (P + 1) → ZMod 3,
          (2 * (3 : ℝ) ^ (M + 1) + ∑ j ∈ Finset.range K, ptail (j * (M + 1)) (uOf w₁)) :=
      Finset.sum_le_sum fun w₁ _ => htel (uOf w₁) (vOf w₁) (driftStep_symbol_diff _ _ _)
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((3 : ℝ) ^ (P + 1))⁻¹)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add] at hm
    have hc : ((3 : ℝ) ^ (P + 1))⁻¹ *
        ∑ _w₁ : Fin (P + 1) → ZMod 3, (2 * (3 : ℝ) ^ (M + 1)) = 2 * (3 : ℝ) ^ (M + 1) := by
      have h3p : (3 : ℝ) ^ (P + 1) ≠ 0 := by positivity
      simp [ZMod.card, h3p]
    have hsw : ((3 : ℝ) ^ (P + 1))⁻¹ *
        ∑ w₁ : Fin (P + 1) → ZMod 3, ∑ j ∈ Finset.range K, ptail (j * (M + 1)) (uOf w₁) ≤
        (K : ℝ) * (7 * ((2 : ℝ) / 3) ^ (M + 1)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc
        ∑ j ∈ Finset.range K,
            ((3 : ℝ) ^ (P + 1))⁻¹ * ∑ w₁ : Fin (P + 1) → ZMod 3, ptail (j * (M + 1)) (uOf w₁)
            ≤ ∑ _j ∈ Finset.range K, (7 * ((2 : ℝ) / 3) ^ (M + 1)) :=
              Finset.sum_le_sum fun j _ => hptail_avg (j * (M + 1))
        _ = (K : ℝ) * (7 * ((2 : ℝ) / 3) ^ (M + 1)) := by simp
    linarith
  have hpneq_bd : 4 * (((3 : ℝ) ^ (P + 1))⁻¹ *
      ∑ w₁ : Fin (P + 1) → ZMod 3, pneq R (uOf w₁) (vOf w₁)) ≤
      8 * (3 : ℝ) ^ (M + 1) / (K : ℝ) + 28 * ((2 : ℝ) / 3) ^ (M + 1) := by
    have hdiv : ((3 : ℝ) ^ (P + 1))⁻¹ *
        ∑ w₁ : Fin (P + 1) → ZMod 3, pneq R (uOf w₁) (vOf w₁) ≤
        2 * (3 : ℝ) ^ (M + 1) / (K : ℝ) + 7 * ((2 : ℝ) / 3) ^ (M + 1) := by
      rw [← le_div_iff₀' hKp] at havg_pneq
      refine havg_pneq.trans_eq ?_
      field_simp [hKp.ne']
    have h4 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 4)
    refine h4.trans_eq ?_
    ring
  linarith

private lemma foldDrift_eq_runDrift (f : ℤ → ZMod 3) (start : ℤ) (T : ℕ) :
    foldDrift f start T = runDrift 0 (fun i : Fin T => f (start + (i.1 : ℤ))) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp [foldDrift, runDrift, ih]

/-! ### Group structure, coarse quotient, and stationary law on `Lamplighter` -/

private lemma lamplighter_ext {x y : Lamplighter} (h1 : x.lamp = y.lamp) (h2 : x.pos = y.pos) :
    x = y := by
  cases x
  cases y
  simp_all

private noncomputable instance lamplighterDecEq : DecidableEq Lamplighter :=
  Classical.decEq Lamplighter

end Helpers

/-- Canonical group structure on `Lamplighter = (ℤ/3ℤ) ≀ ℤ`. -/
noncomputable instance instGroupLamplighter : Group Lamplighter where
  mul := Lamplighter.mul
  one := Lamplighter.one
  inv := Lamplighter.inv
  mul_assoc x y z := by
    cases x with | mk fx px =>
    cases y with | mk fy py =>
    cases z with | mk fz pz =>
    refine congrArg₂ Lamplighter.mk (Finsupp.ext fun j => ?_) (add_assoc px py pz)
    change (fx j + fy (j + -px)) + fz (j + -(px + py)) =
      fx j + (fy (j + -px) + fz ((j + -px) + -py))
    have hidx : j + -(px + py) = j + -px + -py := by ring
    rw [hidx, add_assoc]
  one_mul x := by
    cases x with | mk fx px =>
    refine congrArg₂ Lamplighter.mk (Finsupp.ext fun j => ?_) (zero_add px)
    change (0 : ZMod 3) + fx (j + -(0 : ℤ)) = fx j
    simp
  mul_one x := by
    cases x with | mk fx px =>
    refine congrArg₂ Lamplighter.mk (Finsupp.ext fun j => ?_) (add_zero px)
    change fx j + (0 : ZMod 3) = fx j
    exact add_zero _
  inv_mul_cancel x := by
    cases x with | mk fx px =>
    exact congrArg₂ Lamplighter.mk (neg_add_cancel _) (neg_add_cancel px)
section Helpers

private lemma lampFlip_pow_three : lampFlip ^ 3 = (1 : Lamplighter) := by
  have h2 : lampFlip ^ 2 = ⟨Finsupp.single 0 2, 0⟩ := by
    rw [sq]
    refine lamplighter_ext ?_ (zero_add 0)
    change Finsupp.single 0 (1 : ZMod 3) + shiftFinsupp 0 (Finsupp.single 0 1) =
      Finsupp.single 0 2
    rw [shiftFinsupp_zero, ← Finsupp.single_add]
    rfl
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, h2]
  refine lamplighter_ext ?_ (zero_add 0)
  change Finsupp.single 0 (2 : ZMod 3) + shiftFinsupp 0 (Finsupp.single 0 1) = 0
  rw [shiftFinsupp_zero, ← Finsupp.single_add]
  have h21 : (2 : ZMod 3) + 1 = 0 := rfl
  rw [h21, Finsupp.single_zero]

private lemma lampFlip_inv_eq : lampFlip⁻¹ = ⟨Finsupp.single 0 2, 0⟩ := by
  refine lamplighter_ext ?_ rfl
  ext j
  change -(shiftFinsupp (-0) (Finsupp.single (0 : ℤ) (1 : ZMod 3)) j) =
    Finsupp.single (0 : ℤ) (2 : ZMod 3) j
  rw [neg_zero, shiftFinsupp_zero]
  by_cases hj : j = 0
  · subst hj
    simp only [Finsupp.single_eq_same]
    rfl
  · simp [hj]

private lemma lampFlip_sq_eq : lampFlip ^ 2 = lampFlip⁻¹ := by
  have h := lampFlip_pow_three
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ] at h
  exact mul_eq_one_iff_eq_inv.1 h

private lemma lampShift_inv_eq : lampShift⁻¹ = ⟨0, -1⟩ :=
  lamplighter_ext (by
    change -(shiftFinsupp (-1) (0 : ℤ →₀ ZMod 3)) = 0
    rw [shiftFinsupp_map_zero, neg_zero]) rfl

private lemma lampShift_zpow (k : ℤ) : (lampShift ^ k : Lamplighter) = ⟨0, k⟩ := by
  have hnat : ∀ n : ℕ, (lampShift ^ n : Lamplighter) = ⟨0, (n : ℤ)⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih]
      exact lamplighter_ext (by
        change (0 : ℤ →₀ ZMod 3) + shiftFinsupp (n : ℤ) 0 = 0
        simp [shiftFinsupp_map_zero]) rfl
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat (n + 1)]
    exact lamplighter_ext (by
      change -(shiftFinsupp _ (0 : ℤ →₀ ZMod 3)) = 0
      simp [shiftFinsupp_map_zero]) rfl

private lemma lampFlip_pow_lamp (c : ℕ) :
    (lampFlip ^ c : Lamplighter) = ⟨Finsupp.single 0 (c : ZMod 3), 0⟩ := by
  induction c with
  | zero =>
    refine lamplighter_ext ?_ rfl
    simp
    rfl
  | succ c ih =>
    rw [pow_succ, ih]
    refine lamplighter_ext ?_ (by change (0 : ℤ) + 0 = 0; ring)
    change Finsupp.single 0 (c : ZMod 3) + shiftFinsupp 0 (Finsupp.single 0 1) =
      Finsupp.single 0 (((c + 1 : ℕ) : ZMod 3))
    rw [shiftFinsupp_zero, ← Finsupp.single_add, Nat.cast_succ]

private lemma conjugate_lampFlip (j : ℤ) (b : ZMod 3) :
    lampShift ^ j * lampFlip ^ b.val * (lampShift ^ j)⁻¹ = ⟨Finsupp.single j b, 0⟩ := by
  rw [← zpow_neg, lampShift_zpow, lampShift_zpow, lampFlip_pow_lamp, ZMod.natCast_zmod_val]
  refine lamplighter_ext ?_ (by change j + 0 + -j = 0; ring)
  change (0 + shiftFinsupp j (Finsupp.single 0 b)) + shiftFinsupp (j + 0) 0 = Finsupp.single j b
  rw [zero_add, shiftFinsupp_map_zero, add_zero, shiftFinsupp_single, zero_add]

private noncomputable def lampGenSet : Finset Lamplighter :=
  {lampFlip, lampFlip⁻¹, lampShift, lampShift⁻¹}

private lemma lampGenSet_isSymmGenSet : IsSymmGenSet lampGenSet := by
  refine ⟨fun s hs => ?_, top_unique fun x _ => ?_⟩
  · simp only [lampGenSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl <;> simp
  · let K := Subgroup.closure (lampGenSet : Set Lamplighter)
    have ha : lampFlip ∈ K := Subgroup.subset_closure (by simp [lampGenSet])
    have ht : lampShift ∈ K := Subgroup.subset_closure (by simp [lampGenSet])
    have hsingle : ∀ (j : ℤ) (b : ZMod 3), (⟨Finsupp.single j b, 0⟩ : Lamplighter) ∈ K := by
      intro j b
      rw [← conjugate_lampFlip j b]
      exact K.mul_mem (K.mul_mem (K.zpow_mem ht j) (K.pow_mem ha b.val))
        (K.inv_mem (K.zpow_mem ht j))
    have hlamp : ∀ f : ℤ →₀ ZMod 3, (⟨f, 0⟩ : Lamplighter) ∈ K := fun f => by
      refine Finsupp.induction f (by exact K.one_mem) fun j b g _ _ hg => ?_
      have hmul : (⟨Finsupp.single j b, 0⟩ : Lamplighter) * ⟨g, 0⟩ =
          ⟨Finsupp.single j b + g, 0⟩ :=
        lamplighter_ext (by
          change Finsupp.single j b + shiftFinsupp 0 g = Finsupp.single j b + g
          rw [shiftFinsupp_zero]) (zero_add 0)
      rw [← hmul]
      exact K.mul_mem (hsingle j b) hg
    have hx : (⟨x.lamp, 0⟩ : Lamplighter) * lampShift ^ x.pos = x := by
      rw [lampShift_zpow]
      exact lamplighter_ext (by
        change x.lamp + shiftFinsupp 0 0 = x.lamp
        simp [shiftFinsupp_map_zero]) (zero_add x.pos)
    rw [← hx]
    exact K.mul_mem (hlamp x.lamp) (K.zpow_mem ht x.pos)

private lemma lampQuotientInt_flip_pow (c : ℕ) (x : Lamplighter) :
    lampQuotientInt (lampFlip ^ c * x) = lampQuotientInt x := by
  rw [lampFlip_pow_lamp]
  refine driftFoldAt_congr fun j hj => ?_
  change ((Finsupp.single (0 : ℤ) (c : ZMod 3) : ℤ →₀ ZMod 3) + shiftFinsupp 0 x.lamp) j = x.lamp j
  rw [shiftFinsupp_zero, Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_lt hj), zero_add]

private lemma lampQuotientInt_flip (x : Lamplighter) :
    lampQuotientInt (lampFlip * x) = lampQuotientInt x := by
  simpa using lampQuotientInt_flip_pow 1 x

private lemma lampQuotientInt_flip_inv (x : Lamplighter) :
    lampQuotientInt (lampFlip⁻¹ * x) = lampQuotientInt x := by
  rw [← lampFlip_sq_eq]
  exact lampQuotientInt_flip_pow 2 x

private lemma lampQuotientInt_shift_inv (x : Lamplighter) :
    lampQuotientInt (lampShift⁻¹ * x) = driftStep (lampQuotientInt x) (x.lamp 0) := by
  rw [lampShift_inv_eq]
  change driftFoldAt (0 + shiftFinsupp (-1) x.lamp) 0 = driftStep (driftFoldAt x.lamp 0) (x.lamp 0)
  rw [zero_add]
  have h := driftFoldAt_shift (-1) x.lamp 1
  have h1 : (1 : ℤ) + -1 = 0 := by ring
  rw [h1] at h
  rw [h, show (1 : ℤ) = 0 + 1 from rfl, driftFoldAt_succ]

private lemma lampQuotientInt_shift_step (x : Lamplighter) :
    |lampQuotientInt (lampShift * x) - lampQuotientInt x| ≤ 1 := by
  have h := lampQuotientInt_shift_inv (lampShift * x)
  rw [inv_mul_cancel_left] at h
  rw [h, abs_sub_comm]
  exact driftStep_step_bound _ _

private lemma lampQuotient_gen_step {s : Lamplighter} (hs : s ∈ lampGenSet) (x : Lamplighter) :
    |lampQuotient (s * x) - lampQuotient x| ≤ 1 := by
  simp only [lampQuotient]
  have hint : |lampQuotientInt (s * x) - lampQuotientInt x| ≤ 1 := by
    simp only [lampGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp [lampQuotientInt_flip]
    · simp [lampQuotientInt_flip_inv]
    · exact lampQuotientInt_shift_step x
    · rw [lampQuotientInt_shift_inv]
      exact driftStep_step_bound _ _
  have hcast : |(lampQuotientInt (s * x) - lampQuotientInt x : ℝ)| ≤ 1 := by
    exact_mod_cast hint
  simpa using hcast

private lemma lampQuotient_isCoarseQuotient :
    IsCoarseQuotient (rightWordDist lampGenSet) lampQuotient := by
  have hS := lampGenSet_isSymmGenSet
  refine isCoarseQuotient_of_unit_steps (rightWordDist_self lampGenSet)
    (rightWordDist_triangle hS) zero_lt_one (by norm_num : (0 : ℝ) < 2) ?_ ?_ ?_
  · intro x y
    have h := abs_sub_le_mul_wordLength_right hS
      (fun s hs z => lampQuotient_gen_step hs z) (y * x⁻¹) x
    simpa [rightWordDist, lampQuotient, one_mul] using h
  · intro x
    let d : ZMod 3 := 1 - x.lamp 0
    refine ⟨lampShift⁻¹ * (lampFlip ^ d.val * x), ?_, ?_⟩
    · simp only [rightWordDist, ← mul_assoc, mul_inv_cancel_right]
      have hlen : wordLength lampGenSet (lampShift⁻¹ * lampFlip ^ d.val) ≤ 2 := by
        have ht : lampShift⁻¹ ∈ lampGenSet := by simp [lampGenSet]
        have ha : lampFlip ∈ lampGenSet := by simp [lampGenSet]
        have hai : lampFlip⁻¹ ∈ lampGenSet := by simp [lampGenSet]
        rcases zmod3_cases d with hd | hd | hd
        · rw [hd]
          exact (wordLength_le_one_of_mem (by simpa using ht)).trans (by norm_num)
        · rw [hd, show (1 : ZMod 3).val = 1 from rfl, pow_one]
          simpa using wordLength_le_of_list (l := [lampShift⁻¹, lampFlip]) lampGenSet
            (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl <;> assumption)
        · rw [hd]
          have h2 : lampFlip ^ (2 : ZMod 3).val = lampFlip⁻¹ := lampFlip_sq_eq
          rw [h2]
          simpa using wordLength_le_of_list (l := [lampShift⁻¹, lampFlip⁻¹]) lampGenSet
            (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl <;> assumption)
      exact_mod_cast hlen
    · rw [lampQuotientInt_shift_inv, lampQuotientInt_flip_pow]
      have hl0 : (lampFlip ^ d.val * x).lamp 0 = 1 := by
        rw [lampFlip_pow_lamp]
        change Finsupp.single 0 (d.val : ZMod 3) 0 + shiftFinsupp 0 x.lamp 0 = 1
        rw [ZMod.natCast_zmod_val, Finsupp.single_eq_same, shiftFinsupp_zero]
        simp [d]
      rw [hl0, driftStep_one]
  · intro x
    let d : ZMod 3 := 2 - x.lamp 0
    refine ⟨lampShift⁻¹ * (lampFlip ^ d.val * x), ?_, ?_⟩
    · simp only [rightWordDist, ← mul_assoc, mul_inv_cancel_right]
      have hlen : wordLength lampGenSet (lampShift⁻¹ * lampFlip ^ d.val) ≤ 2 := by
        have ht : lampShift⁻¹ ∈ lampGenSet := by simp [lampGenSet]
        have ha : lampFlip ∈ lampGenSet := by simp [lampGenSet]
        have hai : lampFlip⁻¹ ∈ lampGenSet := by simp [lampGenSet]
        rcases zmod3_cases d with hd | hd | hd
        · rw [hd]
          exact (wordLength_le_one_of_mem (by simpa using ht)).trans (by norm_num)
        · rw [hd, show (1 : ZMod 3).val = 1 from rfl, pow_one]
          simpa using wordLength_le_of_list (l := [lampShift⁻¹, lampFlip]) lampGenSet
            (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl <;> assumption)
        · rw [hd]
          have h2 : lampFlip ^ (2 : ZMod 3).val = lampFlip⁻¹ := lampFlip_sq_eq
          rw [h2]
          simpa using wordLength_le_of_list (l := [lampShift⁻¹, lampFlip⁻¹]) lampGenSet
            (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl <;> assumption)
      exact_mod_cast hlen
    · rw [lampQuotientInt_shift_inv, lampQuotientInt_flip_pow]
      have hl0 : (lampFlip ^ d.val * x).lamp 0 = 2 := by
        rw [lampFlip_pow_lamp]
        change Finsupp.single 0 (d.val : ZMod 3) 0 + shiftFinsupp 0 x.lamp 0 = 2
        rw [ZMod.natCast_zmod_val, Finsupp.single_eq_same, shiftFinsupp_zero]
        simp [d]
      rw [hl0, driftStep_two]

private lemma lampQuotient_isCocycleBounded : IsCocycleBounded lampQuotient :=
  isCocycleBounded_of_rightCoarseQuotient lampQuotient_isCoarseQuotient

private lemma lampQuotientInt_surjective : Function.Surjective lampQuotientInt := by
  have hup : ∀ n : ℕ, ∃ x : Lamplighter, lampQuotientInt x = (n : ℤ) := by
    intro n
    induction n with
    | zero => exact ⟨1, driftFoldAt_zero 0⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      let d : ZMod 3 := 1 - x.lamp 0
      refine ⟨lampShift⁻¹ * (lampFlip ^ d.val * x), ?_⟩
      rw [lampQuotientInt_shift_inv, lampQuotientInt_flip_pow, hx]
      have hl0 : (lampFlip ^ d.val * x).lamp 0 = 1 := by
        rw [lampFlip_pow_lamp]
        change Finsupp.single 0 (d.val : ZMod 3) 0 + shiftFinsupp 0 x.lamp 0 = 1
        rw [ZMod.natCast_zmod_val, Finsupp.single_eq_same, shiftFinsupp_zero]
        simp [d]
      rw [hl0, driftStep_one]
      push_cast
      rfl
  have hdn : ∀ n : ℕ, ∃ x : Lamplighter, lampQuotientInt x = -(n : ℤ) := by
    intro n
    induction n with
    | zero => exact ⟨1, driftFoldAt_zero 0⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      let d : ZMod 3 := 2 - x.lamp 0
      refine ⟨lampShift⁻¹ * (lampFlip ^ d.val * x), ?_⟩
      rw [lampQuotientInt_shift_inv, lampQuotientInt_flip_pow, hx]
      have hl0 : (lampFlip ^ d.val * x).lamp 0 = 2 := by
        rw [lampFlip_pow_lamp]
        change Finsupp.single 0 (d.val : ZMod 3) 0 + shiftFinsupp 0 x.lamp 0 = 2
        rw [ZMod.natCast_zmod_val, Finsupp.single_eq_same, shiftFinsupp_zero]
        simp [d]
      rw [hl0, driftStep_two]
      push_cast
      ring
  intro m
  by_cases hm : 0 ≤ m
  · obtain ⟨x, hx⟩ := hup m.natAbs
    exact ⟨x, by omega⟩
  · obtain ⟨x, hx⟩ := hdn m.natAbs
    exact ⟨x, by omega⟩

private lemma lampQuotient_not_bounded_coboundary (hq : IsCocycleBounded lampQuotient) :
    ¬ ∃ f : BoundedFunc Lamplighter,
      ∀ s : Lamplighter, coarseCocycle lampQuotient hq s = f - leftShift s f := by
  rintro ⟨f, hf⟩
  let M : ℤ := ⌈2 * ‖f‖ + |lampQuotient 1|⌉₊ + 1
  obtain ⟨x, hx⟩ := lampQuotientInt_surjective M
  have hcoc' : lampQuotient x - lampQuotient 1 = f x - f 1 := by
    have h1 := congrFun (congrArg Subtype.val (hf x)) x
    change lampQuotient x - lampQuotient (x⁻¹ * x) = f x - f (x⁻¹ * x) at h1
    rwa [inv_mul_cancel] at h1
  have hfx : |f x| ≤ ‖f‖ := boundedFunc_abs_le_norm f x
  have hf1 : |f 1| ≤ ‖f‖ := boundedFunc_abs_le_norm f 1
  have hqx : lampQuotient x = (M : ℝ) := by simp [lampQuotient, hx]
  have hM : 2 * ‖f‖ + |lampQuotient 1| < (M : ℝ) := by
    have := Nat.le_ceil (2 * ‖f‖ + |lampQuotient 1|)
    simp only [M, Int.cast_add, Int.cast_natCast, Int.cast_one]
    linarith
  have habs : -lampQuotient 1 ≤ |lampQuotient 1| := neg_le_abs _
  have hfx2 : f x ≤ ‖f‖ := (abs_le.1 hfx).2
  have hf12 : -‖f‖ ≤ f 1 := (abs_le.1 hf1).1
  have hq1_0 : lampQuotient 1 = 0 := by
    change (driftFoldAt (0 : ℤ →₀ ZMod 3) 0 : ℝ) = 0; simp [driftFoldAt_zero]
  have hqx_M : lampQuotient x = (M : ℝ) := by simp [lampQuotient, hx]
  linarith

/-! ### Exact birth-death stationary law on `Lamplighter` for every left-invariant mean -/

private lemma lampLevelInd_apply (m : ℤ) (x : Lamplighter) :
    lampLevelInd m x = if lampQuotientInt x = m then 1 else 0 :=
  rfl

private lemma lampUpperTail_apply (M : ℕ) (x : Lamplighter) :
    lampUpperTail M x = if (M : ℤ) < lampQuotientInt x then 1 else 0 :=
  rfl

private lemma lampLowerTail_apply (M : ℕ) (x : Lamplighter) :
    lampLowerTail M x = if lampQuotientInt x < -(M : ℤ) then 1 else 0 :=
  rfl

private lemma zmod3_sum_add (b₀ : ZMod 3) (g : ZMod 3 → ℝ) :
    g b₀ + g (1 + b₀) + g (2 + b₀) = g 0 + g 1 + g 2 := by
  rcases zmod3_cases b₀ with rfl | rfl | rfl
  · simp
  · have h11 : (1 : ZMod 3) + 1 = 2 := rfl
    have h21 : (2 : ZMod 3) + 1 = 0 := rfl
    rw [h11, h21]
    ring
  · have h12 : (1 : ZMod 3) + 2 = 0 := rfl
    have h22 : (2 : ZMod 3) + 2 = 1 := rfl
    rw [h12, h22]
    ring

/-- General conditional transition identity under any left-invariant mean `ν`: averaging
`Φ(q(t⁻¹ x), (x.lamp 0))` against `{1, a, a²}` replaces the lamp at `0` by the uniform measure on
`ZMod 3`. -/
private lemma lamp_markov_identity {ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (Φ : ℤ → ℝ) {C : ℝ} (hΦ : ∀ z : ℤ, |Φ z| ≤ C) :
    ν (mkBounded (fun x => Φ (lampQuotientInt x)) C fun x => hΦ _) =
      (3 : ℝ)⁻¹ * ν (mkBounded
        (fun x => Φ (driftStep (lampQuotientInt x) 0) +
          Φ (driftStep (lampQuotientInt x) 1) +
          Φ (driftStep (lampQuotientInt x) 2))
        (3 * C) fun x => by
          have h0 := hΦ (driftStep (lampQuotientInt x) 0)
          have h1 := hΦ (driftStep (lampQuotientInt x) 1)
          have h2 := hΦ (driftStep (lampQuotientInt x) 2)
          have ht1 := abs_add_le
            (Φ (driftStep (lampQuotientInt x) 0) + Φ (driftStep (lampQuotientInt x) 1))
            (Φ (driftStep (lampQuotientInt x) 2))
          have ht2 := abs_add_le (Φ (driftStep (lampQuotientInt x) 0))
            (Φ (driftStep (lampQuotientInt x) 1))
          linarith) := by
  set F := mkBounded (fun x : Lamplighter => Φ (lampQuotientInt x)) C fun x => hΦ _
  set G := leftShift lampShift F + leftShift (lampFlip⁻¹ * lampShift) F +
    leftShift ((lampFlip ^ 2)⁻¹ * lampShift) F
  have hνG : ν G = 3 * ν F := by
    simp only [G, map_add, hν.2.2]
    ring
  have hsum_bd : ∀ x : Lamplighter,
      |Φ (driftStep (lampQuotientInt x) 0) +
        Φ (driftStep (lampQuotientInt x) 1) +
        Φ (driftStep (lampQuotientInt x) 2)| ≤ 3 * C := fun x => by
    have h0 := hΦ (driftStep (lampQuotientInt x) 0)
    have h1 := hΦ (driftStep (lampQuotientInt x) 1)
    have h2 := hΦ (driftStep (lampQuotientInt x) 2)
    have ht1 := abs_add_le
      (Φ (driftStep (lampQuotientInt x) 0) + Φ (driftStep (lampQuotientInt x) 1))
      (Φ (driftStep (lampQuotientInt x) 2))
    have ht2 := abs_add_le (Φ (driftStep (lampQuotientInt x) 0))
      (Φ (driftStep (lampQuotientInt x) 1))
    linarith
  have hGeq : G = mkBounded
      (fun x => Φ (driftStep (lampQuotientInt x) 0) +
        Φ (driftStep (lampQuotientInt x) 1) +
        Φ (driftStep (lampQuotientInt x) 2))
      (3 * C) hsum_bd := by
    ext x
    have hterm : ∀ c : ℕ, leftShift ((lampFlip ^ c)⁻¹ * lampShift) F x =
        Φ (driftStep (lampQuotientInt x) ((c : ZMod 3) + x.lamp 0)) := fun c => by
      change Φ (lampQuotientInt (((lampFlip ^ c)⁻¹ * lampShift)⁻¹ * x)) = _
      rw [mul_inv_rev, inv_inv, mul_assoc, lampQuotientInt_shift_inv, lampQuotientInt_flip_pow]
      congr 2
      rw [lampFlip_pow_lamp]
      change Finsupp.single 0 (c : ZMod 3) 0 + shiftFinsupp 0 x.lamp 0 = _
      rw [Finsupp.single_eq_same, shiftFinsupp_zero]
    have h0 := hterm 0
    have h1 := hterm 1
    have h2 := hterm 2
    simp only [pow_zero, inv_one, one_mul, Nat.cast_zero, zero_add] at h0
    simp only [pow_one, Nat.cast_one] at h1
    simp only [Nat.cast_ofNat] at h2
    change leftShift lampShift F x + leftShift (lampFlip⁻¹ * lampShift) F x +
      leftShift ((lampFlip ^ 2)⁻¹ * lampShift) F x = _
    rw [h0, h1, h2]
    exact zmod3_sum_add (x.lamp 0) fun b => Φ (driftStep (lampQuotientInt x) b)
  rw [← hGeq, hνG]
  ring

private lemma lamp_stationary_law {ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (m : ℤ) :
    ν (lampLevelInd m) = ((1 / 2 : ℝ) ^ m.natAbs) * ν (lampLevelInd 0) := by
  let p : ℤ → ℝ := fun k => ν (lampLevelInd k)
  have hp_nonneg : ∀ k : ℤ, 0 ≤ p k := fun k =>
    hν.1 (lampLevelInd k) fun x => by simp only [lampLevelInd_apply]; split_ifs <;> norm_num
  have hp_sum_le : ∀ N : ℕ, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), p k ≤ 1 := fun N => by
    have h : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), p k =
        ν (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), lampLevelInd k) := (map_sum ν _ _).symm
    rw [h]
    refine mean_le_of_forall_le hν _ fun x => ?_
    have hval : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), lampLevelInd k) x =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (if lampQuotientInt x = k then (1 : ℝ) else 0) := by
      have : ∀ S : Finset ℤ, (∑ k ∈ S, lampLevelInd k) x = ∑ k ∈ S, lampLevelInd k x := fun S => by
        induction S using Finset.induction_on with
        | empty => rfl
        | insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, lp.coeFn_add, Pi.add_apply, ih]
      rw [this]
      rfl
    rw [hval]
    by_cases hmem : lampQuotientInt x ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
    · rw [Finset.sum_eq_single (lampQuotientInt x)
        (fun b _ hb => if_neg hb.symm) (fun h => (h hmem).elim), if_pos rfl]
    · rw [Finset.sum_eq_zero fun b hb => if_neg fun heq : lampQuotientInt x = b =>
        hmem (heq ▸ hb)]
      norm_num
  have hrec : ∀ k : ℤ, 0 < k → 3 * p k = p (k - 1) + 2 * p (k + 1) := by
    intro k hk
    have hm_id := lamp_markov_identity hν (fun z => if z = k then (1 : ℝ) else 0)
      (C := 1) (fun _ => by split_ifs <;> norm_num)
    have hL : mkBounded (fun x : Lamplighter => if lampQuotientInt x = k then (1 : ℝ) else 0)
        1 (fun x => by split_ifs <;> norm_num) = lampLevelInd k := by ext x; rfl
    have hR : mkBounded (fun x : Lamplighter =>
        (if driftStep (lampQuotientInt x) 0 = k then (1 : ℝ) else 0) +
        (if driftStep (lampQuotientInt x) 1 = k then (1 : ℝ) else 0) +
        (if driftStep (lampQuotientInt x) 2 = k then (1 : ℝ) else 0)) (3 * 1) (fun x => by
        have h0 : |(if driftStep (lampQuotientInt x) 0 = k then (1 : ℝ) else 0)| ≤ 1 :=
          by split_ifs <;> norm_num
        have h1 : |(if driftStep (lampQuotientInt x) 1 = k then (1 : ℝ) else 0)| ≤ 1 :=
          by split_ifs <;> norm_num
        have h2 : |(if driftStep (lampQuotientInt x) 2 = k then (1 : ℝ) else 0)| ≤ 1 :=
          by split_ifs <;> norm_num
        have ha := abs_add_le ((if driftStep (lampQuotientInt x) 0 =
          k then (1 : ℝ) else 0) + (if driftStep (lampQuotientInt x) 1 =
          k then 1 else 0)) (if driftStep (lampQuotientInt x) 2 = k then 1 else 0)
        have hb := abs_add_le (if driftStep (lampQuotientInt x) 0 =
          k then (1 : ℝ) else 0) (if driftStep (lampQuotientInt x) 1 = k then 1 else 0)
        linarith) =
        lampLevelInd (k - 1) + (2 : ℝ) • lampLevelInd (k + 1) := by
      ext x
      set z := lampQuotientInt x
      change (if driftStep z 0 = k then (1 : ℝ) else 0) +
        (if driftStep z 1 = k then (1 : ℝ) else 0) +
        (if driftStep z 2 = k then (1 : ℝ) else 0) =
        (if z = k - 1 then (1 : ℝ) else 0) + 2 * (if z = k + 1 then (1 : ℝ) else 0)
      rw [driftStep_zero, driftStep_one, driftStep_two]
      by_cases h1 : z = k - 1
      · rw [h1]; split_ifs <;> first | (exfalso; omega) | norm_num
      · by_cases h2 : z = k + 1
        · rw [h2]; split_ifs <;> first | (exfalso; omega) | norm_num
        · split_ifs <;> first | (exfalso; omega) | norm_num
    rw [hL, hR, map_add, map_smul, smul_eq_mul] at hm_id
    change 3 * p k = p (k - 1) + 2 * p (k + 1)
    linarith
  have hrec_neg : ∀ k : ℤ, 0 < k → 3 * p (-k) = p (-(k - 1)) + 2 * p (-(k + 1)) := by
    intro k hk
    have hm_id := lamp_markov_identity hν (fun z => if z = -k then (1 : ℝ) else 0)
      (C := 1) (fun _ => by split_ifs <;> norm_num)
    have hL : mkBounded (fun x : Lamplighter => if lampQuotientInt x = -k then (1 : ℝ) else 0)
        1 (fun x => by split_ifs <;> norm_num) = lampLevelInd (-k) := by ext x; rfl
    have hR : mkBounded (fun x : Lamplighter =>
        (if driftStep (lampQuotientInt x) 0 = -k then (1 : ℝ) else 0) +
        (if driftStep (lampQuotientInt x) 1 = -k then (1 : ℝ) else 0) +
        (if driftStep (lampQuotientInt x) 2 = -k then (1 : ℝ) else 0)) (3 * 1) (fun x => by
        have h0 : |(if driftStep (lampQuotientInt x) 0 = -k then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        have h1 : |(if driftStep (lampQuotientInt x) 1 = -k then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        have h2 : |(if driftStep (lampQuotientInt x) 2 = -k then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        have ha := abs_add_le
          ((if driftStep (lampQuotientInt x) 0 = -k then (1 : ℝ) else 0) +
            (if driftStep (lampQuotientInt x) 1 = -k then 1 else 0))
          (if driftStep (lampQuotientInt x) 2 = -k then 1 else 0)
        have hb := abs_add_le (if driftStep (lampQuotientInt x) 0 = -k then (1 : ℝ) else 0)
          (if driftStep (lampQuotientInt x) 1 = -k then 1 else 0)
        linarith) =
        lampLevelInd (-(k - 1)) + (2 : ℝ) • lampLevelInd (-(k + 1)) := by
      ext x
      set z := lampQuotientInt x
      change (if driftStep z 0 = -k then (1 : ℝ) else 0) +
        (if driftStep z 1 = -k then (1 : ℝ) else 0) +
        (if driftStep z 2 = -k then (1 : ℝ) else 0) =
        (if z = -(k - 1) then (1 : ℝ) else 0) + 2 * (if z = -(k + 1) then (1 : ℝ) else 0)
      rw [driftStep_zero, driftStep_one, driftStep_two]
      by_cases h1 : z = -(k - 1)
      · rw [h1]; split_ifs <;> first | (exfalso; omega) | norm_num
      · by_cases h2 : z = -(k + 1)
        · rw [h2]; split_ifs <;> first | (exfalso; omega) | norm_num
        · split_ifs <;> first | (exfalso; omega) | norm_num
    rw [hL, hR, map_add, map_smul, smul_eq_mul] at hm_id
    change 3 * p (-k) = p (-(k - 1)) + 2 * p (-(k + 1))
    linarith
  have hsolve : ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) →
      (∀ N : ℕ, ∑ n ∈ Finset.range N, a (n + 1) ≤ 1) →
      (∀ n : ℕ, 3 * a (n + 1) = a n + 2 * a (n + 2)) →
      ∀ n : ℕ, a n = (1 / 2 : ℝ) ^ n * a 0 := by
    intro a ha hsum ha_rec
    let d : ℝ := a 1 - (1 / 2 : ℝ) * a 0
    have hd_const : ∀ n : ℕ, a (n + 1) - (1 / 2 : ℝ) * a n = d := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => linarith [ha_rec n]
    have hform : ∀ n : ℕ, a n = (1 / 2 : ℝ) ^ n * a 0 + 2 * d * (1 - (1 / 2 : ℝ) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hd_const n
        rw [pow_succ]
        linarith
    have hd0 : d = 0 := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have hdp : 0 < d := lt_of_not_ge hgt
        have hge : ∀ n : ℕ, d ≤ a (n + 1) := fun n => by
          have := hform (n + 1)
          have h0 : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * a 0 := mul_nonneg (by positivity) (ha 0)
          have hpw : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
            rw [pow_succ]
            have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          nlinarith
        let N : ℕ := ⌈1 / d⌉₊ + 1
        have h1 : (N : ℝ) * d ≤ 1 := by
          calc
            (N : ℝ) * d = ∑ _n ∈ Finset.range N, d := by simp
            _ ≤ ∑ n ∈ Finset.range N, a (n + 1) := Finset.sum_le_sum fun n _ => hge n
            _ ≤ 1 := hsum N
        have h2 : 1 < (N : ℝ) * d := by
          have hc := Nat.le_ceil (1 / d)
          have hN : 1 / d < (N : ℝ) := by simp only [N, Nat.cast_add, Nat.cast_one]; linarith
          rwa [div_lt_iff₀ hdp] at hN
        linarith
      · by_contra hlt
        have hdn : d < 0 := lt_of_not_ge hlt
        have ht : Filter.Tendsto
            (fun n : ℕ => (1 / 2 : ℝ) ^ n * a 0 + 2 * d * (1 - (1 / 2 : ℝ) ^ n))
            Filter.atTop (nhds (2 * d)) := by
          have hp0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (1 / 2 : ℝ) < 1)
          simpa using (hp0.mul_const (a 0)).add
            (((tendsto_const_nhds (x := (1 : ℝ))).sub hp0).const_mul (2 * d))
        obtain ⟨n, hn⟩ := (ht.eventually (Iio_mem_nhds (by linarith : 2 * d < 0))).exists
        have hlt0 : a n < 0 := by rw [hform n]; exact hn
        linarith [ha n]
    intro n
    rw [hform n, hd0]
    ring
  have hpos_sol : ∀ n : ℕ, p (n : ℤ) = (1 / 2 : ℝ) ^ n * p 0 :=
    hsolve (fun n => p (n : ℤ)) (fun n => hp_nonneg _)
      (fun N => by
        have hinj : Set.InjOn (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) (Finset.range N : Set ℕ) :=
          fun a _ b _ (hab : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) => by omega
        calc
          ∑ n ∈ Finset.range N, p (((n + 1 : ℕ) : ℤ))
              = ∑ k ∈ (Finset.range N).image (fun n : ℕ => ((n + 1 : ℕ) : ℤ)), p k :=
                (Finset.sum_image hinj).symm
          _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), p k :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk => by
                    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
                    rw [Finset.mem_range] at hn
                    rw [Finset.mem_Icc]
                    omega)
                  (fun k _ _ => hp_nonneg k)
          _ ≤ 1 := hp_sum_le N)
      (fun n => by
        have h := hrec ((n + 1 : ℕ) : ℤ) (by omega)
        have h1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
        have h2 : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) := by omega
        rwa [h1, h2] at h)
  have hneg_sol : ∀ n : ℕ, p (-(n : ℤ)) = (1 / 2 : ℝ) ^ n * p 0 :=
    hsolve (fun n => p (-(n : ℤ))) (fun n => hp_nonneg _)
      (fun N => by
        have hinj : Set.InjOn (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) (Finset.range N : Set ℕ) :=
          fun a _ b _ (hab : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ)) => by omega
        calc
          ∑ n ∈ Finset.range N, p (-((n + 1 : ℕ) : ℤ))
              = ∑ k ∈ (Finset.range N).image (fun n : ℕ => -((n + 1 : ℕ) : ℤ)), p k :=
                (Finset.sum_image hinj).symm
          _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), p k :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk => by
                    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
                    rw [Finset.mem_range] at hn
                    rw [Finset.mem_Icc]
                    omega)
                  (fun k _ _ => hp_nonneg k)
          _ ≤ 1 := hp_sum_le N)
      (fun n => by
        have h := hrec_neg ((n + 1 : ℕ) : ℤ) (by omega)
        have h1 : -(((n + 1 : ℕ) : ℤ) - 1) = -(n : ℤ) := by omega
        have h2 : -(((n + 1 : ℕ) : ℤ) + 1) = -((n + 2 : ℕ) : ℤ) := by omega
        rwa [h1, h2] at h)
  by_cases hm : 0 ≤ m
  · have heq : m = (m.natAbs : ℤ) := by omega
    conv_lhs => rw [heq]
    exact hpos_sol m.natAbs
  · have heq : m = -(m.natAbs : ℤ) := by omega
    conv_lhs => rw [heq]
    exact hneg_sol m.natAbs

private lemma geom_half_sum (M : ℕ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((1 / 2 : ℝ) ^ k.natAbs) =
      3 - 2 * (1 / 2 : ℝ) ^ M := by
  induction M with
  | zero => simp; norm_num
  | succ M ih =>
    have hsplit : ∑ k ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
        ((1 / 2 : ℝ) ^ k.natAbs) =
        (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((1 / 2 : ℝ) ^ k.natAbs)) +
          (1 / 2 : ℝ) ^ (M + 1) + (1 / 2 : ℝ) ^ (M + 1) := by
      have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert (-((M + 1 : ℕ) : ℤ))
            (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hni1 : -((M + 1 : ℕ) : ℤ) ∉
          insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hni2 : ((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert hni1, Finset.sum_insert hni2]
      have ha1 : (-((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by omega
      have ha2 : (((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by omega
      rw [ha1, ha2]
      ring
    rw [hsplit, ih, pow_succ]
    ring

private lemma finset_sum_boundedFunc_apply {G : Type u} {ι : Type*} (S : Finset ι)
    (g : ι → BoundedFunc G) (x : G) :
    (∑ i ∈ S, g i) x = ∑ i ∈ S, g i x := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]

private lemma lamp_partition_identity (M : ℕ) :
    lampUpperTail M + lampLowerTail M +
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), lampLevelInd k = constOne Lamplighter := by
  ext x
  simp only [lp.coeFn_add, Pi.add_apply, finset_sum_boundedFunc_apply,
    lampUpperTail_apply, lampLowerTail_apply, lampLevelInd_apply, constOne_apply]
  set z := lampQuotientInt x
  by_cases h1 : (M : ℤ) < z
  · rw [if_pos h1, if_neg (by omega),
      Finset.sum_eq_zero fun k hk => if_neg (by rw [Finset.mem_Icc] at hk; omega)]
    ring
  · by_cases h2 : z < -(M : ℤ)
    · rw [if_neg h1, if_pos h2,
        Finset.sum_eq_zero fun k hk => if_neg (by rw [Finset.mem_Icc] at hk; omega)]
      ring
    · have hmem : z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [if_neg h1, if_neg h2, Finset.sum_eq_single z
        (fun k _ hk => if_neg hk.symm) (fun h => (h hmem).elim), if_pos rfl]
      ring

private lemma lamp_levelZero_le_third {ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) : ν (lampLevelInd 0) ≤ 1 / 3 := by
  by_contra hgt
  have hlt : 1 / 3 < ν (lampLevelInd 0) := lt_of_not_ge hgt
  have hp0 : 0 < ν (lampLevelInd 0) := by linarith
  have hsum : ∀ M : ℕ, (3 - 2 * (1 / 2 : ℝ) ^ M) * ν (lampLevelInd 0) ≤ 1 := fun M => by
    have hpart := congrArg ν (lamp_partition_identity M)
    rw [map_add, map_add, map_sum, hν.2.1] at hpart
    have hmid : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ν (lampLevelInd k) =
        (3 - 2 * (1 / 2 : ℝ) ^ M) * ν (lampLevelInd 0) := by
      rw [Finset.sum_congr rfl fun k _ => lamp_stationary_law hν k, ← Finset.sum_mul, geom_half_sum]
    have hu : 0 ≤ ν (lampUpperTail M) :=
      hν.1 _ fun x => by simp only [lampUpperTail_apply]; split_ifs <;> norm_num
    have hl : 0 ≤ ν (lampLowerTail M) :=
      hν.1 _ fun x => by simp only [lampLowerTail_apply]; split_ifs <;> norm_num
    linarith
  have ht : Filter.Tendsto
      (fun M : ℕ => (3 - 2 * (1 / 2 : ℝ) ^ M) * ν (lampLevelInd 0))
      Filter.atTop (nhds (3 * ν (lampLevelInd 0))) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using ((tendsto_const_nhds (x :=
      (3 : ℝ))).sub (hp.const_mul 2)).mul_const (ν (lampLevelInd 0))
  obtain ⟨M, hM⟩ := (ht.eventually (Ioi_mem_nhds (by linarith : 1 < 3 * ν (lampLevelInd 0)))).exists
  linarith [hsum M]

private lemma lamp_mass_balance_and_character {ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (hq : IsCocycleBounded lampQuotient) :
    (∀ M : ℕ, ν (lampUpperTail M) = upperEscape ν + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0)) ∧
    (∀ M : ℕ, ν (lampLowerTail M) = lowerEscape ν + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0)) ∧
    0 ≤ upperEscape ν ∧ 0 ≤ lowerEscape ν ∧
    3 * ν (lampLevelInd 0) + upperEscape ν + lowerEscape ν = 1 ∧
    meanCharacter ν lampQuotient hq lampFlip = 0 ∧
    meanCharacter ν lampQuotient hq lampShift = (upperEscape ν - lowerEscape ν) / 3 := by
  have hu_nn : ∀ M : ℕ, 0 ≤ ν (lampUpperTail M) := fun M =>
    hν.1 _ fun x => by simp only [lampUpperTail_apply]; split_ifs <;> norm_num
  have hl_nn : ∀ M : ℕ, 0 ≤ ν (lampLowerTail M) := fun M =>
    hν.1 _ fun x => by simp only [lampLowerTail_apply]; split_ifs <;> norm_num
  have hu_bdd : BddBelow (Set.range fun M : ℕ => ν (lampUpperTail M)) :=
    ⟨0, Set.forall_mem_range.2 hu_nn⟩
  have hl_bdd : BddBelow (Set.range fun M : ℕ => ν (lampLowerTail M)) :=
    ⟨0, Set.forall_mem_range.2 hl_nn⟩
  have hu_step : ∀ M : ℕ,
      ν (lampUpperTail M) = ν (lampUpperTail (M + 1)) +
        (1 / 2 : ℝ) ^ (M + 1) * ν (lampLevelInd 0) := fun M => by
    have heq : lampUpperTail M = lampUpperTail (M + 1) + lampLevelInd ((M + 1 : ℕ) : ℤ) := by
      ext x
      simp only [lp.coeFn_add, Pi.add_apply, lampUpperTail_apply, lampLevelInd_apply]
      have hcast : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by push_cast; rfl
      simp only [hcast]; generalize lampQuotientInt x = qx; split_ifs <;>
        first | (exfalso; omega) | norm_num
    rw [heq, map_add, lamp_stationary_law hν]
    have ha : (((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by omega
    rw [ha]
  have hl_step : ∀ M : ℕ,
      ν (lampLowerTail M) = ν (lampLowerTail (M + 1)) +
        (1 / 2 : ℝ) ^ (M + 1) * ν (lampLevelInd 0) := fun M => by
    have heq : lampLowerTail M = lampLowerTail (M + 1) + lampLevelInd (-((M + 1 : ℕ) : ℤ)) := by
      ext x
      simp only [lp.coeFn_add, Pi.add_apply, lampLowerTail_apply, lampLevelInd_apply]
      have hcast : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by push_cast; rfl
      simp only [hcast]; generalize lampQuotientInt x = qx; split_ifs <;>
        first | (exfalso; omega) | norm_num
    rw [heq, map_add, lamp_stationary_law hν]
    have ha : (-((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by omega
    rw [ha]
  have hu_const : ∀ M : ℕ,
      ν (lampUpperTail M) - (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0) =
        ν (lampUpperTail 0) - ν (lampLevelInd 0) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have h := hu_step M
      rw [pow_succ] at h ⊢
      linarith
  have hl_const : ∀ M : ℕ,
      ν (lampLowerTail M) - (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0) =
        ν (lampLowerTail 0) - ν (lampLevelInd 0) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have h := hl_step M
      rw [pow_succ] at h ⊢
      linarith
  have hu_ant : Antitone fun M : ℕ => ν (lampUpperTail M) :=
    antitone_nat_of_succ_le fun M => by
      have hp0 : 0 ≤ ν (lampLevelInd 0) :=
        hν.1 _ fun x => by simp only [lampLevelInd_apply]; split_ifs <;> norm_num
      have hpw : 0 ≤ (1 / 2 : ℝ) ^ (M + 1) * ν (lampLevelInd 0) := mul_nonneg (by positivity) hp0
      linarith [hu_step M]
  have hl_ant : Antitone fun M : ℕ => ν (lampLowerTail M) :=
    antitone_nat_of_succ_le fun M => by
      have hp0 : 0 ≤ ν (lampLevelInd 0) :=
        hν.1 _ fun x => by simp only [lampLevelInd_apply]; split_ifs <;> norm_num
      have hpw : 0 ≤ (1 / 2 : ℝ) ^ (M + 1) * ν (lampLevelInd 0) := mul_nonneg (by positivity) hp0
      linarith [hl_step M]
  have hu_tend : Filter.Tendsto (fun M : ℕ => ν (lampUpperTail M))
      Filter.atTop (nhds (upperEscape ν)) :=
    tendsto_atTop_ciInf hu_ant hu_bdd
  have hl_tend : Filter.Tendsto (fun M : ℕ => ν (lampLowerTail M))
      Filter.atTop (nhds (lowerEscape ν)) :=
    tendsto_atTop_ciInf hl_ant hl_bdd
  have hp_half := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hu_eq0 : upperEscape ν = ν (lampUpperTail 0) - ν (lampLevelInd 0) := by
    have ht2 : Filter.Tendsto (fun M : ℕ => ν (lampUpperTail M)) Filter.atTop
        (nhds (ν (lampUpperTail 0) - ν (lampLevelInd 0))) := by
      have hrew : (fun M : ℕ => ν (lampUpperTail M)) = fun M : ℕ =>
          (ν (lampUpperTail 0) - ν (lampLevelInd 0)) + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0) := by
        ext M; linarith [hu_const M]
      rw [hrew]
      simpa using tendsto_const_nhds.add (hp_half.mul_const (ν (lampLevelInd 0)))
    exact tendsto_nhds_unique hu_tend ht2
  have hl_eq0 : lowerEscape ν = ν (lampLowerTail 0) - ν (lampLevelInd 0) := by
    have ht2 : Filter.Tendsto (fun M : ℕ => ν (lampLowerTail M)) Filter.atTop
        (nhds (ν (lampLowerTail 0) - ν (lampLevelInd 0))) := by
      have hrew : (fun M : ℕ => ν (lampLowerTail M)) = fun M : ℕ =>
          (ν (lampLowerTail 0) - ν (lampLevelInd 0)) + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0) := by
        ext M; linarith [hl_const M]
      rw [hrew]
      simpa using tendsto_const_nhds.add (hp_half.mul_const (ν (lampLevelInd 0)))
    exact tendsto_nhds_unique hl_tend ht2
  have hu_form : ∀ M : ℕ,
      ν (lampUpperTail M) = upperEscape ν + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0) :=
    fun M => by linarith [hu_const M, hu_eq0]
  have hl_form : ∀ M : ℕ,
      ν (lampLowerTail M) = lowerEscape ν + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0) :=
    fun M => by linarith [hl_const M, hl_eq0]
  have hpart0 := congrArg ν (lamp_partition_identity 0)
  simp only [map_add, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, hν.2.1]
    at hpart0
  have hbal : 3 * ν (lampLevelInd 0) + upperEscape ν + lowerEscape ν = 1 := by
    linarith [hu_eq0, hl_eq0, hpart0]
  have hchar_a : meanCharacter ν lampQuotient hq lampFlip = 0 := by
    have h3 := meanCharacter_pow hν lampQuotient hq lampFlip 3
    rw [lampFlip_pow_three, meanCharacter_one] at h3
    push_cast at h3
    linarith
  have hchar_t : meanCharacter ν lampQuotient hq lampShift =
      (upperEscape ν - lowerEscape ν) / 3 := by
    set σt := coarseCocycle lampQuotient hq lampShift
    set avg := leftShift (1 : Lamplighter) σt + leftShift lampFlip⁻¹ σt +
      leftShift (lampFlip ^ 2)⁻¹ σt
    have hνavg : ν avg = 3 * meanCharacter ν lampQuotient hq lampShift := by
      simp only [avg, map_add, hν.2.2, meanCharacter]
      ring
    have hpt : avg = lampUpperTail 0 - lampLowerTail 0 := by
      ext x
      have hterm : ∀ c : ℕ, leftShift (lampFlip ^ c)⁻¹ σt x =
          (lampQuotientInt x : ℝ) -
            (driftStep (lampQuotientInt x) ((c : ZMod 3) + x.lamp 0) : ℝ) := fun c => by
        simp only [leftShift_apply, inv_inv, σt, coarseCocycle_apply]
        simp only [lampQuotient, lampQuotientInt_shift_inv, lampQuotientInt_flip_pow]
        congr 3
        rw [lampFlip_pow_lamp]
        change Finsupp.single 0 (c : ZMod 3) 0 + shiftFinsupp 0 x.lamp 0 = _
        rw [Finsupp.single_eq_same, shiftFinsupp_zero]
      have h0 := hterm 0; simp only [pow_zero, Nat.cast_zero, zero_add] at h0
      have h1 := hterm 1; simp only [pow_one, Nat.cast_one] at h1
      have h2 := hterm 2; simp only [Nat.cast_ofNat] at h2
      change leftShift (1 : Lamplighter) σt x + leftShift lampFlip⁻¹ σt x +
        leftShift (lampFlip ^ 2)⁻¹ σt x = lampUpperTail 0 x - lampLowerTail 0 x
      have h0' : leftShift (1 : Lamplighter) σt x =
          (lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) (0 + x.lamp 0) : ℝ) := by
        simpa [lampUpperTail_apply, leftShift_apply] using h0
      have h1' : leftShift lampFlip⁻¹ σt x =
          (lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) (1 + x.lamp 0) : ℝ) := by
        simpa [lampLowerTail_apply, leftShift_apply] using h1
      rw [h0', h1', h2]
      have hsym := zmod3_sum_add (x.lamp 0) fun b =>
        (lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) b : ℝ)
      have htail0 : lampUpperTail 0 x - lampLowerTail 0 x =
          (if (0 : ℤ) < lampQuotientInt x then 1 else 0) -
          (if lampQuotientInt x < 0 then 1 else 0) := by
        simp [lampUpperTail_apply, lampLowerTail_apply]
      have hsym' : ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) (0 + x.lamp 0) : ℝ)) +
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) (1 + x.lamp 0) : ℝ)) +
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) (2 + x.lamp 0) : ℝ)) =
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) 0 : ℝ)) +
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) 1 : ℝ)) +
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) 2 : ℝ)) := by
        rw [zero_add]; exact hsym
      rw [htail0, hsym', driftStep_zero, driftStep_one, driftStep_two]
      set z := lampQuotientInt x
      by_cases hzp : 0 < z
      · simp only [if_pos hzp, if_neg (show ¬ z < 0 by omega)]
        push_cast; ring
      · by_cases hzn : z < 0
        · simp only [if_neg hzp, if_pos hzn]
          push_cast; ring
        · have hz0 : z = 0 := by omega
          rw [hz0]
          simp
    rw [hpt, map_sub] at hνavg
    linarith [hu_eq0, hl_eq0, hνavg]
  exact ⟨hu_form, hl_form, le_ciInf hu_nn, le_ciInf hl_nn, hbal, hchar_a, hchar_t⟩

/-! ### Exact unreduced `1`-coboundary and norm formulas in the tight phase `ν(1_{q = 0}) = 1/3` -/

private def clampInt (M : ℕ) (z : ℤ) : ℤ :=
  max (-(M : ℤ)) (min (M : ℤ) z)

private lemma clampInt_of_gt {M : ℕ} {z : ℤ} (h : (M : ℤ) < z) : clampInt M z = (M : ℤ) := by
  rw [clampInt, min_eq_left h.le, max_eq_right (by omega)]

private lemma clampInt_of_lt {M : ℕ} {z : ℤ} (h : z < -(M : ℤ)) : clampInt M z = -(M : ℤ) := by
  rw [clampInt, min_eq_right (by omega), max_eq_left h.le]

private lemma clampInt_of_mem {M : ℕ} {z : ℤ} (h1 : -(M : ℤ) ≤ z) (h2 : z ≤ (M : ℤ)) :
    clampInt M z = z := by
  rw [clampInt, min_eq_right h2, max_eq_right h1]

private lemma clampInt_ge {M : ℕ} {z : ℤ} {a : ℤ} (h1 : a ≤ (M : ℤ)) (h2 : a ≤ z) :
    a ≤ clampInt M z :=
  le_max_of_le_right (le_min h1 h2)

private lemma clampInt_le {M : ℕ} {z : ℤ} {a : ℤ} (h1 : -(M : ℤ) ≤ a) (h2 : z ≤ a) :
    clampInt M z ≤ a :=
  max_le h1 (min_le_of_right_le h2)

private lemma clampInt_sub_abs_le (M : ℕ) (z₁ z₂ : ℤ) :
    |clampInt M z₁ - clampInt M z₂| ≤ |z₁ - z₂| := by
  have h1 : |z₁ - z₂| = max (z₁ - z₂) (z₂ - z₁) := abs_eq_max_neg.trans (by simp)
  by_cases ha : (M : ℤ) < z₁
  · rw [clampInt_of_gt ha]
    by_cases hb : (M : ℤ) < z₂
    · rw [clampInt_of_gt hb]; simp
    · have hc : -(M : ℤ) ≤ clampInt M z₂ ∧ clampInt M z₂ ≤ (M : ℤ) :=
        ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
      have hge : min (-(M : ℤ)) z₂ ≤ clampInt M z₂ := by
        by_cases hlt : z₂ < -(M : ℤ)
        · rw [clampInt_of_lt hlt]; exact min_le_left _ _
        · rw [clampInt_of_mem (by omega) (by omega)]; exact min_le_right _ _
      rw [abs_le]; constructor <;>
        (by_cases hlt : z₂ < -(M : ℤ)
         · rw [clampInt_of_lt hlt] at *; linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)]
         · rw [clampInt_of_mem (by omega) (by omega)] at *
           linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)])
  · by_cases ha2 : z₁ < -(M : ℤ)
    · rw [clampInt_of_lt ha2]
      rw [abs_le]; constructor <;>
        (by_cases hb : (M : ℤ) < z₂
         · rw [clampInt_of_gt hb]; linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)]
         · by_cases hb2 : z₂ < -(M : ℤ)
           · rw [clampInt_of_lt hb2]; linarith [abs_nonneg (z₁ - z₂)]
           · rw [clampInt_of_mem (by omega) (by omega)]
             linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)])
    · rw [clampInt_of_mem (by omega) (by omega)]
      rw [abs_le]; constructor <;>
        (by_cases hb : (M : ℤ) < z₂
         · rw [clampInt_of_gt hb]; linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)]
         · by_cases hb2 : z₂ < -(M : ℤ)
           · rw [clampInt_of_lt hb2]; linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)]
           · rw [clampInt_of_mem (by omega) (by omega)]
             linarith [le_abs_self (z₁ - z₂), neg_le_abs (z₁ - z₂)])

private noncomputable def lampTrunc (M : ℕ) : BoundedFunc Lamplighter :=
  mkBounded (fun x => (clampInt M (lampQuotientInt x) : ℝ)) (M : ℝ) fun x => by
    have h : |clampInt M (lampQuotientInt x)| ≤ (M : ℤ) :=
      abs_le.2 ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
    exact_mod_cast h

private lemma lampTrunc_apply (M : ℕ) (x : Lamplighter) :
    lampTrunc M x = (clampInt M (lampQuotientInt x) : ℝ) :=
  rfl

private lemma weighted_sq_half_sum (M : ℕ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m.natAbs) =
      12 - (2 * (M : ℝ) ^ 2 + 8 * (M : ℝ) + 12) * (1 / 2 : ℝ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ))
          (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hni1 : -((M + 1 : ℕ) : ℤ) ∉ insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hni2 : ((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hni1, Finset.sum_insert hni2, ih]
    have ha1 : (-((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by omega
    have ha2 : (((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by omega
    rw [ha1, ha2, pow_succ]
    push_cast
    ring

private lemma sq_mul_half_pow_tendsto :
    Filter.Tendsto (fun M : ℕ => ((M : ℝ) ^ 2) * (1 / 2 : ℝ) ^ M) Filter.atTop (nhds 0) := by
  have hle : ∀ M : ℕ, (M : ℝ) ^ 2 ≤ ((4 : ℝ) / 3) ^ M * 100 := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      push_cast
      by_cases hM : M ≤ 6
      · interval_cases M <;> norm_num
      · have hratio : ((M : ℝ) + 1) ^ 2 ≤ (4 / 3 : ℝ) * (M : ℝ) ^ 2 := by
          have hM7 : (7 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 7 ≤ M by omega)
          nlinarith
        calc
          ((M : ℝ) + 1) ^ 2 ≤ (4 / 3 : ℝ) * (M : ℝ) ^ 2 := hratio
          _ ≤ (4 / 3 : ℝ) * (((4 : ℝ) / 3) ^ M * 100) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = ((4 : ℝ) / 3) ^ (M + 1) * 100 := by rw [pow_succ]; ring
  refine squeeze_zero (f := fun M : ℕ => ((M : ℝ) ^ 2) * (1 / 2 : ℝ) ^ M)
    (g := fun M : ℕ => 100 * ((2 : ℝ) / 3) ^ M) (fun M => by positivity) (fun M => ?_) ?_
  · calc
      (M : ℝ) ^ 2 * (1 / 2 : ℝ) ^ M ≤ (((4 : ℝ) / 3) ^ M * 100) * (1 / 2 : ℝ) ^ M :=
        mul_le_mul_of_nonneg_right (hle M) (by positivity)
      _ = 100 * ((2 : ℝ) / 3) ^ M := by
        have hpw : ((4 : ℝ) / 3) ^ M * (1 / 2 : ℝ) ^ M = ((2 : ℝ) / 3) ^ M := by
          rw [← mul_pow]; norm_num
        rw [mul_right_comm, hpw, mul_comm]
  · simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ) / 3 < 1)).const_mul 100

private lemma lin_mul_half_pow_tendsto :
    Filter.Tendsto (fun M : ℕ => (M : ℝ) * (1 / 2 : ℝ) ^ M) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun M => by positivity)
    (fun M => mul_le_mul_of_nonneg_right
      (by
        by_cases h : M = 0
        · subst h; norm_num
        · have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
          nlinarith)
      (by positivity))
    sq_mul_half_pow_tendsto

private lemma lamp_tight_phase_coboundary {ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (hp0 : ν (lampLevelInd 0) = 1 / 3)
    (hq : IsCocycleBounded lampQuotient) (R : GNSRepresentation ν) :
    let _ : NormedAddCommGroup R.H := R.instNormed
    (∃ ξ : R.H, (∀ s : Lamplighter, R.embed (coarseCocycle lampQuotient hq s) = ξ - R.act s ξ) ∧
      @inner ℝ R.H R.instInner.toInner ξ (R.embed (constOne Lamplighter)) = 0 ∧
      ‖ξ‖ = 2) ∧
    ‖R.embed (coarseCocycle lampQuotient hq lampShift)‖ ^ 2 = 8 / 9 := by
  let _ : NormedAddCommGroup R.H := R.instNormed
  let _ : InnerProductSpace ℝ R.H := R.instInner
  let _ : CompleteSpace R.H := R.instComplete
  obtain ⟨hu_form, hl_form, hu_nn, hl_nn, hbal, _, _⟩ := lamp_mass_balance_and_character hν hq
  have hru : upperEscape ν = 0 := by linarith
  have hrl : lowerEscape ν = 0 := by linarith
  have htail : ∀ M : ℕ, ν (lampUpperTail M + lampLowerTail M) = (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ M := by
    intro M
    rw [map_add, hu_form M, hl_form M, hru, hrl, hp0]
    ring
  have htrunc_sq : ∀ M : ℕ,
      ν (pointwiseMul (lampTrunc M) (lampTrunc M)) =
        4 - ((8 / 3 : ℝ) * (M : ℝ) + 4) * (1 / 2 : ℝ) ^ M := by
    intro M
    have hpt : pointwiseMul (lampTrunc M) (lampTrunc M) =
        ((M : ℝ) ^ 2) • (lampUpperTail M + lampLowerTail M) +
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((m : ℝ) ^ 2) • lampLevelInd m := by
      ext x
      simp only [pointwiseMul_apply, lampTrunc_apply, lp.coeFn_add, Pi.add_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, finset_sum_boundedFunc_apply,
        lampUpperTail_apply, lampLowerTail_apply, lampLevelInd_apply]
      set z := lampQuotientInt x
      by_cases h1 : (M : ℤ) < z
      · have hc : clampInt M z = (M : ℤ) := clampInt_of_gt (by omega)
        rw [hc, if_pos h1, if_neg (by omega),
          Finset.sum_eq_zero fun k hk => by
            rw [if_neg (by rw [Finset.mem_Icc] at hk; omega), mul_zero]]
        push_cast; ring
      · by_cases h2 : z < -(M : ℤ)
        · have hc : clampInt M z = -(M : ℤ) := clampInt_of_lt (by omega)
          rw [hc, if_neg h1, if_pos h2,
            Finset.sum_eq_zero fun k hk => by
              rw [if_neg (by rw [Finset.mem_Icc] at hk; omega), mul_zero]]
          push_cast; ring
        · have hmem : z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
          have hc : clampInt M z = z := clampInt_of_mem (by omega) (by omega)
          rw [hc, if_neg h1, if_neg h2, Finset.sum_eq_single z
            (fun k _ hk => by rw [if_neg hk.symm, mul_zero]) (fun h => (h hmem).elim), if_pos rfl]
          ring
    rw [hpt, map_add, map_smul, smul_eq_mul, htail M, map_sum]
    have hsum : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ν (((m : ℝ) ^ 2) • lampLevelInd m) =
        (1 / 3 : ℝ) * (12 - (2 * (M : ℝ) ^ 2 + 8 * (M : ℝ) + 12) * (1 / 2 : ℝ) ^ M) := by
      calc
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ν (((m : ℝ) ^ 2) • lampLevelInd m)
            = ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                ((m : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ m.natAbs * (1 / 3 : ℝ))) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [map_smul, smul_eq_mul, lamp_stationary_law hν, hp0]
        _ = (1 / 3 : ℝ) *
              ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m.natAbs) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
        _ = _ := by rw [weighted_sq_half_sum M]
    rw [hsum]
    ring
  have hdiff_sq : ∀ M N : ℕ, M ≤ N →
      ‖R.embed (lampTrunc N) - R.embed (lampTrunc M)‖ ^ 2 ≤
        ((8 / 3 : ℝ) * (M : ℝ) + 4) * (1 / 2 : ℝ) ^ M := by
    intro M N hMN
    rw [← map_sub, gns_norm_embed_sq R]
    have hpt : ∀ x : Lamplighter,
        (lampTrunc N x - lampTrunc M x) ^ 2 ≤ (lampTrunc N x) ^ 2 - (lampTrunc M x) ^ 2 := by
      intro x
      simp only [lampTrunc_apply]
      set z := lampQuotientInt x
      have h1 : (clampInt N z - clampInt M z) ^ 2 ≤ (clampInt N z) ^ 2 - (clampInt M z) ^ 2 := by
        by_cases ha : (M : ℤ) < z
        · have hcM : clampInt M z = (M : ℤ) := clampInt_of_gt (by omega)
          have hcN : (M : ℤ) ≤ clampInt N z := clampInt_ge (by omega) (by omega)
          rw [hcM]; nlinarith
        · by_cases hb : z < -(M : ℤ)
          · have hcM : clampInt M z = -(M : ℤ) := clampInt_of_lt (by omega)
            have hcN : clampInt N z ≤ -(M : ℤ) := clampInt_le (by omega) (by omega)
            rw [hcM]; nlinarith
          · have hcM : clampInt M z = z := clampInt_of_mem (by omega) (by omega)
            have hcN : clampInt N z = z := clampInt_of_mem (by omega) (by omega)
            rw [hcM, hcN]; norm_num
      exact_mod_cast h1
    calc
      ν (pointwiseMul (lampTrunc N - lampTrunc M) (lampTrunc N - lampTrunc M))
          ≤ ν (pointwiseMul (lampTrunc N) (lampTrunc N) -
              pointwiseMul (lampTrunc M) (lampTrunc M)) :=
            mean_mono hν fun x => by simpa [pointwiseMul_apply, sq] using hpt x
      _ = ν (pointwiseMul (lampTrunc N) (lampTrunc N)) -
            ν (pointwiseMul (lampTrunc M) (lampTrunc M)) := map_sub ν _ _
      _ ≤ 4 - (4 - ((8 / 3 : ℝ) * (M : ℝ) + 4) * (1 / 2 : ℝ) ^ M) := by
            rw [htrunc_sq N, htrunc_sq M]
            have hnn : 0 ≤ ((8 / 3 : ℝ) * (N : ℝ) + 4) * (1 / 2 : ℝ) ^ N := by positivity
            linarith
      _ = ((8 / 3 : ℝ) * (M : ℝ) + 4) * (1 / 2 : ℝ) ^ M := by ring
  have hdecay : Filter.Tendsto
      (fun M : ℕ => ((8 / 3 : ℝ) * (M : ℝ) + 4) * (1 / 2 : ℝ) ^ M)
      Filter.atTop (nhds 0) := by
    have hrew : (fun M : ℕ => ((8 / 3 : ℝ) * (M : ℝ) + 4) * (1 / 2 : ℝ) ^ M) =
        fun M : ℕ => (8 / 3 : ℝ) * ((M : ℝ) * (1 / 2 : ℝ) ^ M) + 4 * (1 / 2 : ℝ) ^ M := by
      ext M; ring
    rw [hrew]
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using (lin_mul_half_pow_tendsto.const_mul (8 / 3 : ℝ)).add (hp.const_mul 4)
  have hcauchy : CauchySeq (fun M : ℕ => R.embed (lampTrunc M)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε2 : 0 < (ε / 2) ^ 2 := by positivity
    obtain ⟨M₀, hM₀⟩ := (hdecay.eventually (Iio_mem_nhds hε2)).exists
    refine ⟨M₀, fun a ha b hb => ?_⟩
    have hda : ‖R.embed (lampTrunc a) - R.embed (lampTrunc M₀)‖ < ε / 2 := by
      have hsq := (hdiff_sq M₀ a ha).trans_lt hM₀
      nlinarith [norm_nonneg (R.embed (lampTrunc a) - R.embed (lampTrunc M₀))]
    have hdb : ‖R.embed (lampTrunc b) - R.embed (lampTrunc M₀)‖ < ε / 2 := by
      have hsq := (hdiff_sq M₀ b hb).trans_lt hM₀
      nlinarith [norm_nonneg (R.embed (lampTrunc b) - R.embed (lampTrunc M₀))]
    rw [dist_eq_norm]
    have htri := norm_sub_le (R.embed (lampTrunc a) - R.embed (lampTrunc M₀))
      (R.embed (lampTrunc b) - R.embed (lampTrunc M₀))
    rw [sub_sub_sub_cancel_right] at htri
    linarith
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcob : ∀ s : Lamplighter, R.embed (coarseCocycle lampQuotient hq s) = ξ - R.act s ξ := by
    intro s
    let L : ℕ := wordLength lampGenSet s⁻¹
    have hstep_s :
        ∀ x : Lamplighter, |lampQuotientInt x - lampQuotientInt (s⁻¹ * x)| ≤ (L : ℤ) := by
      intro x
      have h := abs_sub_le_mul_wordLength_right lampGenSet_isSymmGenSet
        (fun g hg z => lampQuotient_gen_step hg z) s⁻¹ x
      rw [one_mul, abs_sub_comm] at h
      simp only [lampQuotient] at h
      exact_mod_cast h
    have hcob_tend : Filter.Tendsto
        (fun M : ℕ => R.embed (coarseCocycle lampQuotient hq s) -
          (R.embed (lampTrunc (M + L)) - R.act s (R.embed (lampTrunc (M + L)))))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : ∀ M : ℕ,
          ‖R.embed (coarseCocycle lampQuotient hq s) -
            (R.embed (lampTrunc (M + L)) - R.act s (R.embed (lampTrunc (M + L))))‖ ^ 2 ≤
            (4 * ((L : ℝ) ^ 2) * (2 / 3 : ℝ)) * (1 / 2 : ℝ) ^ M := by
        intro M
        rw [R.act_embed, ← map_sub, ← map_sub, gns_norm_embed_sq R]
        set D := coarseCocycle lampQuotient hq s -
          (lampTrunc (M + L) - leftShift s (lampTrunc (M + L)))
        have hpt : ∀ x : Lamplighter,
            (D x) ^ 2 ≤ 4 * (L : ℝ) ^ 2 * (lampUpperTail M x + lampLowerTail M x) := by
          intro x
          have hL := hstep_s x
          set z₁ := lampQuotientInt x
          set z₂ := lampQuotientInt (s⁻¹ * x)
          by_cases hmid : |z₁| ≤ (M : ℤ)
          · have hz1b := abs_le.1 hmid
            have hLb := abs_le.1 hL
            have hc1 : clampInt (M + L) z₁ = z₁ := clampInt_of_mem (by omega) (by omega)
            have hc2 : clampInt (M + L) z₂ = z₂ := clampInt_of_mem (by omega) (by omega)
            have hD0 : D x = 0 := by
              change (z₁ : ℝ) - (z₂ : ℝ)
                - ((clampInt (M + L) z₁ : ℝ) - (clampInt (M + L) z₂ : ℝ)) = 0
              rw [hc1, hc2]; ring
            rw [hD0, zero_pow (by norm_num)]
            have h1 : 0 ≤ lampUpperTail M x := by
              simp only [lampUpperTail_apply]; split_ifs <;> norm_num
            have h2 : 0 ≤ lampLowerTail M x := by
              simp only [lampLowerTail_apply]; split_ifs <;> norm_num
            positivity
          · have htail1 : 1 ≤ lampUpperTail M x + lampLowerTail M x := by
              simp only [lampUpperTail_apply, lampLowerTail_apply]
              have hnot : ¬ (-(M : ℤ) ≤ z₁ ∧ z₁ ≤ (M : ℤ)) := fun h => hmid (abs_le.2 h)
              by_cases hu : (M : ℤ) < z₁
              · rw [if_pos hu, if_neg (by omega)]; norm_num
              · rw [if_neg hu, if_pos (by omega)]; norm_num
            have hclamp_lip : |clampInt (M + L) z₁ - clampInt (M + L) z₂| ≤ (L : ℤ) :=
              (clampInt_sub_abs_le (M + L) z₁ z₂).trans hL
            have hDabs : |D x| ≤ 2 * (L : ℝ) := by
              have h1 : |(z₁ : ℝ) - (z₂ : ℝ)| ≤ (L : ℝ) := by exact_mod_cast hL
              have h2 : |(clampInt (M + L) z₁ : ℝ) - (clampInt (M + L) z₂ : ℝ)| ≤ (L : ℝ) := by
                exact_mod_cast hclamp_lip
              change |((z₁ : ℝ) - (z₂ : ℝ)) -
                ((clampInt (M + L) z₁ : ℝ) - (clampInt (M + L) z₂ : ℝ))| ≤ 2 * (L : ℝ)
              linarith [abs_sub ((z₁ : ℝ) - (z₂ : ℝ))
                ((clampInt (M + L) z₁ : ℝ) - (clampInt (M + L) z₂ : ℝ))]
            have hDsq : (D x) ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by nlinarith [abs_le.1 hDabs]
            nlinarith
        calc
          ν (pointwiseMul D D)
              ≤ ν ((4 * (L : ℝ) ^ 2) • (lampUpperTail M + lampLowerTail M)) :=
                mean_mono hν fun x => by
                  change (D x) * (D x) ≤ 4 * (L : ℝ) ^ 2 * (lampUpperTail M x + lampLowerTail M x)
                  simpa [pointwiseMul_apply, sq] using hpt x
          _ = 4 * (L : ℝ) ^ 2 * ((2 / 3 : ℝ) * (1 / 2 : ℝ) ^ M) := by
                rw [map_smul, smul_eq_mul, htail M]
          _ = (4 * (L : ℝ) ^ 2 * (2 / 3 : ℝ)) * (1 / 2 : ℝ) ^ M := by ring
      have hrhs : Filter.Tendsto
          (fun M : ℕ => √((4 * (L : ℝ) ^ 2 * (2 / 3 : ℝ)) * (1 / 2 : ℝ) ^ M))
          Filter.atTop (nhds 0) := by
        have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)
        have h0 := Real.continuous_sqrt.continuousAt.tendsto.comp
          (hp.const_mul (4 * (L : ℝ) ^ 2 * (2 / 3 : ℝ)))
        rwa [mul_zero, Real.sqrt_zero] at h0
      refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hrhs
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hbd M)
    have hshift_tend : Filter.Tendsto (fun M : ℕ => R.embed (lampTrunc (M + L)))
        Filter.atTop (nhds ξ) := hξ.comp (Filter.tendsto_add_atTop_nat L)
    have hlim2 : Filter.Tendsto
        (fun M : ℕ => R.embed (coarseCocycle lampQuotient hq s) -
          (R.embed (lampTrunc (M + L)) - R.act s (R.embed (lampTrunc (M + L)))))
        Filter.atTop (nhds (R.embed (coarseCocycle lampQuotient hq s) - (ξ - R.act s ξ))) :=
      tendsto_const_nhds.sub (hshift_tend.sub ((R.act s).continuous.continuousAt.tendsto.comp
        hshift_tend))
    exact sub_eq_zero.1 (tendsto_nhds_unique hlim2 hcob_tend)
  have hmean0 : @inner ℝ R.H _ ξ (R.embed (constOne Lamplighter)) = 0 := by
    have htr_mean : ∀ M : ℕ, ν (lampTrunc M) = 0 := fun M => by
      have hpt : lampTrunc M = (M : ℝ) • lampUpperTail M - (M : ℝ) • lampLowerTail M +
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (m : ℝ) • lampLevelInd m := by
        ext x
        simp only [lampTrunc_apply, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, finset_sum_boundedFunc_apply,
          lampUpperTail_apply, lampLowerTail_apply, lampLevelInd_apply]
        set z := lampQuotientInt x
        by_cases h1 : (M : ℤ) < z
        · have hc : clampInt M z = (M : ℤ) := clampInt_of_gt (by omega)
          rw [hc, if_pos h1, if_neg (by omega), Finset.sum_eq_zero fun k hk => by
            rw [if_neg (by rw [Finset.mem_Icc] at hk; omega), mul_zero]]
          push_cast; ring
        · by_cases h2 : z < -(M : ℤ)
          · have hc : clampInt M z = -(M : ℤ) := clampInt_of_lt h2
            rw [hc, if_neg h1, if_pos h2, Finset.sum_eq_zero fun k hk => by
              rw [if_neg (by rw [Finset.mem_Icc] at hk; omega), mul_zero]]
            push_cast; ring
          · have hmem : z ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
            have hc : clampInt M z = z := clampInt_of_mem (by omega) (by omega)
            rw [hc, if_neg h1, if_neg h2, Finset.sum_eq_single z
              (fun k _ hk => by rw [if_neg hk.symm, mul_zero]) (fun h => (h hmem).elim), if_pos rfl]
            ring
      rw [hpt, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hu_form M, hl_form M, hru, hrl, sub_self, zero_add, map_sum]
      have hodd : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ν ((m : ℝ) • lampLevelInd m) = 0 := by
        have hrew : ∀ m : ℤ, ν ((m : ℝ) • lampLevelInd m) =
            (m : ℝ) * ((1 / 2 : ℝ) ^ m.natAbs * ν (lampLevelInd 0)) := fun m => by
          rw [map_smul, smul_eq_mul, lamp_stationary_law hν]
        simp_rw [hrew]
        have hneg : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (m : ℝ) * ((1 / 2 : ℝ) ^ m.natAbs * ν (lampLevelInd 0)) =
            -(∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              (m : ℝ) * ((1 / 2 : ℝ) ^ m.natAbs * ν (lampLevelInd 0))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun m _ => -m) (fun m hm => by
            rw [Finset.mem_Icc] at hm ⊢; omega)
            (fun _ _ _ _ h => neg_inj.1 h)
            (fun m hm => ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩)
            fun m _ => by simp
        linarith
      exact hodd
    have ht1 : Filter.Tendsto
        (fun M : ℕ => @inner ℝ R.H _ (R.embed (lampTrunc M)) (R.embed (constOne Lamplighter)))
        Filter.atTop (nhds (@inner ℝ R.H _ ξ (R.embed (constOne Lamplighter)))) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hξ
    have ht2 : (fun M : ℕ =>
        @inner ℝ R.H _ (R.embed (lampTrunc M)) (R.embed (constOne Lamplighter))) =
        fun _ => (0 : ℝ) := by
      ext M
      rw [R.inner_embed, pointwiseMul_constOne, htr_mean M]
    rw [ht2] at ht1
    exact tendsto_nhds_unique ht1 tendsto_const_nhds
  have hnorm_xi : ‖ξ‖ = 2 := by
    have ht1 : Filter.Tendsto (fun M : ℕ => ‖R.embed (lampTrunc M)‖ ^ 2)
        Filter.atTop (nhds (‖ξ‖ ^ 2)) :=
      (hξ.norm).pow 2
    have ht2 : Filter.Tendsto (fun M : ℕ => ‖R.embed (lampTrunc M)‖ ^ 2)
        Filter.atTop (nhds 4) := by
      have hrew : (fun M : ℕ => ‖R.embed (lampTrunc M)‖ ^ 2) =
          fun M : ℕ => 4 - ((8 / 3 : ℝ) * (M : ℝ) + 4) * (1 / 2 : ℝ) ^ M := by
        ext M
        rw [gns_norm_embed_sq R, htrunc_sq M]
      rw [hrew]
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub hdecay
    have hsq : ‖ξ‖ ^ 2 = 4 := tendsto_nhds_unique ht1 ht2
    nlinarith [norm_nonneg ξ]
  have hnorm_sig : ‖R.embed (coarseCocycle lampQuotient hq lampShift)‖ ^ 2 = 8 / 9 := by
    rw [gns_norm_embed_sq R]
    set sqt := pointwiseMul (coarseCocycle lampQuotient hq lampShift)
      (coarseCocycle lampQuotient hq lampShift)
    set avg := leftShift (1 : Lamplighter) sqt + leftShift lampFlip⁻¹ sqt +
      leftShift (lampFlip ^ 2)⁻¹ sqt
    have hνavg : ν avg = 3 * ν sqt := by
      simp only [avg, map_add, hν.2.2]
      ring
    have hpt : avg = (3 : ℝ) • constOne Lamplighter - lampLevelInd 0 := by
      ext x
      have hterm : ∀ c : ℕ, leftShift (lampFlip ^ c)⁻¹ sqt x =
          ((lampQuotientInt x : ℝ) -
            (driftStep (lampQuotientInt x) ((c : ZMod 3) + x.lamp 0) : ℝ)) ^ 2 := fun c => by
        simp only [leftShift_apply, inv_inv, sqt, pointwiseMul_apply, coarseCocycle_apply]
        simp only [lampQuotient, lampQuotientInt_shift_inv, lampQuotientInt_flip_pow, sq]
        have hl : (lampFlip ^ c * x).lamp 0 = (c : ZMod 3) + x.lamp 0 := by
          rw [lampFlip_pow_lamp]
          change Finsupp.single 0 (c : ZMod 3) 0 + shiftFinsupp 0 x.lamp 0 = _
          rw [Finsupp.single_eq_same, shiftFinsupp_zero]
        rw [hl]
      have h0 := hterm 0; simp only [pow_zero, Nat.cast_zero, zero_add] at h0
      have h1 := hterm 1; simp only [pow_one, Nat.cast_one] at h1
      have h2 := hterm 2; simp only [Nat.cast_ofNat] at h2
      change leftShift (1 : Lamplighter) sqt x + leftShift lampFlip⁻¹ sqt x +
        leftShift (lampFlip ^ 2)⁻¹ sqt x = 3 * 1 - lampLevelInd 0 x
      have h0' : leftShift (1 : Lamplighter) sqt x =
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) (0 + x.lamp 0) : ℝ)) ^ 2 := by
        simpa [lampLevelInd_apply, leftShift_apply] using h0
      have h1' : leftShift lampFlip⁻¹ sqt x =
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) (1 + x.lamp 0) : ℝ)) ^ 2 := by
        simpa [lampLevelInd_apply, leftShift_apply] using h1
      have hsym' : ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) (0 +
        x.lamp 0) : ℝ)) ^ 2 +
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) (1 + x.lamp 0) : ℝ)) ^ 2 +
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) (2 + x.lamp 0) : ℝ)) ^ 2 =
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) 0 : ℝ)) ^ 2 +
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) 1 : ℝ)) ^ 2 +
          ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) 2 : ℝ)) ^ 2 :=
        by
          rw [zero_add]
          exact zmod3_sum_add (x.lamp 0) fun b =>
            ((lampQuotientInt x : ℝ) - (driftStep (lampQuotientInt x) b : ℝ)) ^ 2
      change leftShift (1 : Lamplighter) sqt x + leftShift lampFlip⁻¹ sqt x +
        leftShift (lampFlip ^ 2)⁻¹ sqt x = 3 * 1 - (if lampQuotientInt x = 0 then (1 : ℝ) else 0)
      rw [h0', h1', h2, hsym', driftStep_zero, driftStep_one, driftStep_two]
      set z := lampQuotientInt x
      by_cases hzp : 0 < z
      · simp only [if_pos hzp, if_neg (show ¬ z = 0 by omega)]
        push_cast; ring
      · by_cases hzn : z < 0
        · simp only [if_neg hzp, if_pos hzn, if_neg (show ¬ z = 0 by omega)]
          push_cast; ring
        · have hz0 : z = 0 := by omega
          rw [hz0]; simp; norm_num
    rw [hpt, map_sub, map_smul, smul_eq_mul, hν.2.1, hp0] at hνavg
    linarith
  exact ⟨⟨ξ, hcob, hmean0, hnorm_xi⟩, hnorm_sig⟩

/-! ### Left-Folner sets on `Lamplighter` and nonemptiness of all three extremal phases -/

private noncomputable def lampFolner (N : ℕ) : Finset Lamplighter := by
  let ks : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ks.biUnion fun k => ?_
  let coords : Finset (Fin (2 * N + 1) → ZMod 3) := Finset.univ
  refine coords.image fun w =>
    ⟨∑ i : Fin (2 * N + 1), Finsupp.single (k - (N : ℤ) + (i.1 : ℤ)) (w i), k⟩

private lemma mem_lampFolner_iff (N : ℕ) (x : Lamplighter) :
    x ∈ lampFolner N ↔
      x.pos ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
      ∀ j : ℤ, j < x.pos - (N : ℤ) ∨ x.pos + (N : ℤ) < j → x.lamp j = 0 := by
  simp only [lampFolner, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, w, rfl⟩
    refine ⟨hk, fun j hj => ?_⟩
    change j < k - (N : ℤ) ∨ k + (N : ℤ) < j at hj
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by omega)
  · rintro ⟨hk, hsupp⟩
    refine ⟨x.pos, hk, fun i => x.lamp (x.pos - (N : ℤ) + (i.1 : ℤ)), lamplighter_ext ?_ rfl⟩
    ext j
    rw [Finsupp.finsetSum_apply]
    by_cases hj : x.pos - (N : ℤ) ≤ j ∧ j ≤ x.pos + (N : ℤ)
    · let idx : Fin (2 * N + 1) := ⟨(j - (x.pos - (N : ℤ))).toNat, by omega⟩
      have hidx : x.pos - (N : ℤ) + (idx.1 : ℤ) = j := by simp only [idx]; omega
      rw [Finset.sum_eq_single idx
        (fun b _ hb => Finsupp.single_eq_of_ne fun heq => hb (Fin.ext (by omega)))
        (fun h => (h (Finset.mem_univ idx)).elim), hidx, Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by omega),
        hsupp j (by omega)]

private lemma lampFolner_sum (N : ℕ) (g : Lamplighter → ℝ) :
    ∑ x ∈ lampFolner N, g x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ w : Fin (2 * N + 1) → ZMod 3,
          g ⟨∑ i : Fin (2 * N + 1), Finsupp.single (k - (N : ℤ) + (i.1 : ℤ)) (w i), k⟩ := by
  simp only [lampFolner]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_image fun w₁ _ w₂ _ h => ?_
    ext i
    have hl : (∑ a : Fin (2 * N + 1), Finsupp.single (k - (N : ℤ) + (a.1 : ℤ)) (w₁ a))
        (k - (N : ℤ) + (i.1 : ℤ)) =
        (∑ a : Fin (2 * N + 1), Finsupp.single (k - (N : ℤ) + (a.1 : ℤ)) (w₂ a))
        (k - (N : ℤ) + (i.1 : ℤ)) :=
      congrArg (fun x : Lamplighter => x.lamp (k - (N : ℤ) + (i.1 : ℤ))) h
    simp only [Finsupp.finsetSum_apply] at hl
    have heval : ∀ w : Fin (2 * N + 1) → ZMod 3,
        ∑ a : Fin (2 * N + 1),
          Finsupp.single (k - (N : ℤ) + (a.1 : ℤ)) (w a) (k - (N : ℤ) + (i.1 : ℤ)) = w i :=
      fun w => by
        rw [Finset.sum_eq_single i
          (fun b _ hb => Finsupp.single_eq_of_ne fun heq => hb (Fin.ext (by omega)))
          (fun h => (h (Finset.mem_univ i)).elim), Finsupp.single_eq_same]
    rwa [heval, heval] at hl
  · intro k₁ _ k₂ _ hne s hs1 hs2 x hx
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.1 (hs1 hx)
    obtain ⟨w₂, _, heq⟩ := Finset.mem_image.1 (hs2 hx)
    exact (hne (congrArg Lamplighter.pos heq).symm).elim

private lemma lampFolner_card (N : ℕ) :
    (lampFolner N).card = (2 * N + 1) * 3 ^ (2 * N + 1) := by
  have h := lampFolner_sum N fun _ => (1 : ℝ)
  have hcard_k : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hcard_k] at h
  exact_mod_cast h

private lemma lampFolner_nonempty (N : ℕ) : (lampFolner N).Nonempty :=
  Finset.card_pos.1 (by rw [lampFolner_card]; positivity)

private lemma lampFolner_boundary_tendsto :
      ∀ s ∈ lampGenSet, Filter.Tendsto
      (fun N : ℕ => (((lampFolner N).filter fun x => s⁻¹ * x ∉ lampFolner N).card : ℝ) /
        ((lampFolner N).card : ℝ))
      Filter.atTop (nhds 0) := by
  intro s hs
  have hbd : ∀ N : ℕ,
      (((lampFolner N).filter fun x => s⁻¹ * x ∉ lampFolner N).card : ℝ) /
        ((lampFolner N).card : ℝ) ≤ 1 / (2 * (N : ℝ) + 1) := by
    intro N
    have hflip_mem : ∀ (c : ℕ) (x : Lamplighter), x ∈ lampFolner N →
        lampFlip ^ c * x ∈ lampFolner N := by
      intro c x hx
      rw [mem_lampFolner_iff] at hx ⊢
      rw [lampFlip_pow_lamp]
      have hpos : (⟨Finsupp.single 0 (c : ZMod 3), 0⟩ * x : Lamplighter).pos = x.pos :=
        zero_add x.pos
      rw [hpos]
      refine ⟨hx.1, fun j hj => ?_⟩
      change Finsupp.single 0 (c : ZMod 3) j + shiftFinsupp 0 x.lamp j = 0
      rw [shiftFinsupp_zero, hx.2 j hj, add_zero]
      rw [Finset.mem_Icc] at hx
      exact Finsupp.single_eq_of_ne (by omega)
    simp only [lampGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · have hemp : ((lampFolner N).filter fun x => lampFlip⁻¹ * x ∉ lampFolner N) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        rw [← lampFlip_sq_eq]
        exact not_not.2 (hflip_mem 2 x hx)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    · have hemp : ((lampFolner N).filter fun x => lampFlip⁻¹⁻¹ * x ∉ lampFolner N) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        simpa using hflip_mem 1 x hx
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    · have hsub : ((lampFolner N).filter fun x => lampShift⁻¹ * x ∉ lampFolner N) ⊆
          (lampFolner N).filter fun x => x.pos = -(N : ℤ) := by
        intro x hx
        obtain ⟨hxF, hxnot⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨hxF, ?_⟩
        rw [mem_lampFolner_iff] at hxF hxnot
        rw [Finset.mem_Icc] at hxF
        by_contra hne
        refine hxnot ⟨?_, fun j hj => ?_⟩
        · rw [lampShift_inv_eq]
          change -1 + x.pos ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
          rw [Finset.mem_Icc]; omega
        · rw [lampShift_inv_eq] at hj ⊢
          change (0 + shiftFinsupp (-1) x.lamp) j = 0
          change j < (-1 + x.pos) - (N : ℤ) ∨ (-1 + x.pos) + (N : ℤ) < j at hj
          simp only [zero_add, shiftFinsupp_apply]
          exact hxF.2 (j - -1) (by omega)
      have hcard_sub : ((lampFolner N).filter fun x => x.pos = -(N : ℤ)).card =
          3 ^ (2 * N + 1) := by
        have h := lampFolner_sum N fun x => if x.pos = -(N : ℤ) then (1 : ℝ) else 0
        have hL : ∑ x ∈ lampFolner N, (if x.pos = -(N : ℤ) then (1 : ℝ) else 0) =
            (((lampFolner N).filter fun x => x.pos = -(N : ℤ)).card : ℝ) := by
          rw [← Finset.sum_filter]; simp
        rw [hL] at h
        have hmem : -(N : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
          Finset.mem_Icc.2 ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (-(N : ℤ))
          (fun k _ hk => Finset.sum_eq_zero fun _ _ => if_neg hk)
          (fun hm => (hm hmem).elim)] at h
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
        exact_mod_cast h
      have hle : (((lampFolner N).filter fun x => lampShift⁻¹ * x ∉ lampFolner N).card : ℝ) ≤
          (3 : ℝ) ^ (2 * N + 1) := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard_sub
      rw [lampFolner_card, Nat.cast_mul, Nat.cast_pow]
      have hpos : (0 : ℝ) < (2 * (N : ℝ) + 1) * (3 : ℝ) ^ (2 * N + 1) := by positivity
      have h3 : (3 : ℝ) ^ (2 * N + 1) ≠ 0 := by positivity
      have h2N : (2 * N + 1 : ℕ) = (2 * (N : ℝ) + 1) := by push_cast; ring
      calc
        (((lampFolner N).filter fun x => lampShift⁻¹ * x ∉ lampFolner N).card : ℝ) /
            (((2 * N + 1 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) ^ (2 * N + 1))
            ≤ (3 : ℝ) ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (3 : ℝ) ^ (2 * N + 1)) := by
              have hcast : (((2 * N + 1 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) ^ (2 * N + 1)) =
                  (2 * (N : ℝ) + 1) * (3 : ℝ) ^ (2 * N + 1) := by push_cast; ring
              rw [hcast]
              exact div_le_div_of_nonneg_right hle hpos.le
        _ = 1 / (2 * (N : ℝ) + 1) := by field_simp [h3]
    · have hsub : ((lampFolner N).filter fun x => lampShift⁻¹⁻¹ * x ∉ lampFolner N) ⊆
          (lampFolner N).filter fun x => x.pos = (N : ℤ) := by
        intro x hx
        obtain ⟨hxF, hxnot⟩ := Finset.mem_filter.1 hx
        rw [inv_inv] at hxnot
        refine Finset.mem_filter.2 ⟨hxF, ?_⟩
        rw [mem_lampFolner_iff] at hxF hxnot
        rw [Finset.mem_Icc] at hxF
        by_contra hne
        refine hxnot ⟨?_, fun j hj => ?_⟩
        · change 1 + x.pos ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
          rw [Finset.mem_Icc]; omega
        · change (0 + shiftFinsupp 1 x.lamp) j = 0
          change j < (1 + x.pos) - (N : ℤ) ∨ (1 + x.pos) + (N : ℤ) < j at hj
          simp only [zero_add, shiftFinsupp_apply]
          exact hxF.2 (j - 1) (by omega)
      have hcard_sub : ((lampFolner N).filter fun x => x.pos = (N : ℤ)).card =
          3 ^ (2 * N + 1) := by
        have h := lampFolner_sum N fun x => if x.pos = (N : ℤ) then (1 : ℝ) else 0
        have hL : ∑ x ∈ lampFolner N, (if x.pos = (N : ℤ) then (1 : ℝ) else 0) =
            (((lampFolner N).filter fun x => x.pos = (N : ℤ)).card : ℝ) := by
          rw [← Finset.sum_filter]; simp
        rw [hL] at h
        have hmem : (N : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (N : ℤ)
          (fun k _ hk => Finset.sum_eq_zero fun _ _ => if_neg hk)
          (fun hm => (hm hmem).elim)] at h
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
        exact_mod_cast h
      have hle : (((lampFolner N).filter fun x => lampShift⁻¹⁻¹ * x ∉ lampFolner N).card : ℝ) ≤
          (3 : ℝ) ^ (2 * N + 1) := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard_sub
      rw [lampFolner_card]
      have hcast : (((2 * N + 1) * 3 ^ (2 * N + 1) : ℕ) : ℝ) =
          (2 * (N : ℝ) + 1) * (3 : ℝ) ^ (2 * N + 1) := by push_cast; ring
      rw [hcast]
      have hpos : (0 : ℝ) < (2 * (N : ℝ) + 1) * (3 : ℝ) ^ (2 * N + 1) := by positivity
      have h3 : (3 : ℝ) ^ (2 * N + 1) ≠ 0 := by positivity
      calc
        _ ≤ (3 : ℝ) ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (3 : ℝ) ^ (2 * N + 1)) :=
            div_le_div_of_nonneg_right hle hpos.le
        _ = 1 / (2 * (N : ℝ) + 1) := by field_simp [h3]
  have hinv_tend : Filter.Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => by positivity) (fun N => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact squeeze_zero (fun N => by positivity) hbd hinv_tend

private lemma uniform_prefix_avg {A B : ℕ} (Φ : (Fin A → ZMod 3) → ℝ) :
    ∑ w : Fin (A + B) → ZMod 3, Φ (fun i : Fin A => w (Fin.castAdd B i)) =
      (3 : ℝ) ^ B * ∑ u : Fin A → ZMod 3, Φ u := by
  let e : ((Fin A → ZMod 3) × (Fin B → ZMod 3)) ≃ (Fin (A + B) → ZMod 3) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun w => (fun i => w (Fin.castAdd B i), fun j => w (Fin.natAdd A j))
      left_inv := fun p => by ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun w => by
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
          simp [Fin.append_left, Fin.append_right] }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have h : ∀ u : Fin A → ZMod 3,
      ∑ v : Fin B → ZMod 3, Φ (fun i : Fin A => (e (u, v)) (Fin.castAdd B i)) =
        (3 : ℝ) ^ B * Φ u := fun u => by
    simp [e, Fin.append_left, ZMod.card]
  simp_rw [h, ← Finset.mul_sum]

private lemma lamp_exists_extremal_tight :
    ∃ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ,
      IsExtremalMean ν ∧ ν (lampLevelInd 0) = 1 / 3 := by
  obtain ⟨φ, hφ, hcl⟩ := exists_folner_cluster_mean lampGenSet_isSymmGenSet lampFolner
    lampFolner_nonempty lampFolner_boundary_tendsto
  have htail_avg : ∀ (N M : ℕ),
      finsetAvg (lampFolner N) (lampUpperTail M + lampLowerTail M) ≤
        7 * ((2 : ℝ) / 3) ^ (M + 1) := by
    intro N M
    rw [finsetAvg_apply, lampFolner_card, lampFolner_sum]
    have hinner : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ w : Fin (2 * N + 1) → ZMod 3,
          (lampUpperTail M + lampLowerTail M)
            ⟨∑ i : Fin (2 * N + 1), Finsupp.single (k - (N : ℤ) + (i.1 : ℤ)) (w i), k⟩ ≤
        (3 : ℝ) ^ (2 * N + 1) * (7 * ((2 : ℝ) / 3) ^ (M + 1)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      let T : ℕ := (N - k).toNat
      let B : ℕ := 2 * N + 1 - T
      have hTB : T + B = 2 * N + 1 := by omega
      have hq_eq : ∀ w : Fin (2 * N + 1) → ZMod 3,
          lampQuotientInt
            ⟨∑ i : Fin (2 * N + 1), Finsupp.single (k - (N : ℤ) + (i.1 : ℤ)) (w i), k⟩ =
          runDrift 0 (fun i : Fin T => w ⟨i.1, by omega⟩) := by
        intro w
        set f : ℤ →₀ ZMod 3 :=
          ∑ i : Fin (2 * N + 1), Finsupp.single (k - (N : ℤ) + (i.1 : ℤ)) (w i)
        change driftFoldAt f 0 = _
        have hstart : (0 : ℤ) - (T : ℤ) = k - (N : ℤ) := by omega
        rw [driftFoldAt_eq_of_forall_lt (L := T) fun j hj => by
          rw [hstart] at hj
          simp only [f, Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by omega)]
        rw [foldDrift_eq_runDrift, hstart]
        congr 1
        ext i
        simp only [f, Finsupp.finsetSum_apply]
        let idx : Fin (2 * N + 1) := ⟨i.1, by omega⟩
        rw [Finset.sum_eq_single idx
          (fun b _ hb => Finsupp.single_eq_of_ne fun heq =>
            hb (Fin.ext (by change b.1 = i.1; omega)))
          (fun h => (h (Finset.mem_univ idx)).elim), Finsupp.single_eq_same]
      have hpt : ∀ w : Fin (2 * N + 1) → ZMod 3,
          (lampUpperTail M + lampLowerTail M)
            ⟨∑ i : Fin (2 * N + 1), Finsupp.single (k - (N : ℤ) + (i.1 : ℤ)) (w i), k⟩ =
          if M + 1 ≤ (runDrift 0 (fun i : Fin T => w ⟨i.1, by omega⟩)).natAbs
            then (1 : ℝ) else 0 := fun w => by
        simp only [lp.coeFn_add, Pi.add_apply, lampUpperTail_apply, lampLowerTail_apply, hq_eq w]
        set z := runDrift 0 (fun i : Fin T => w ⟨i.1, by omega⟩)
        by_cases h1 : (M : ℤ) < z
        · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]; ring
        · by_cases h2 : z < -(M : ℤ)
          · rw [if_neg h1, if_pos h2, if_pos (by omega)]; ring
          · rw [if_neg h1, if_neg h2, if_neg (by omega)]; ring
      simp_rw [hpt]
      have hsum_eq : ∑ w : Fin (2 * N + 1) → ZMod 3,
          (if M + 1 ≤ (runDrift 0 (fun i : Fin T => w ⟨i.1, by omega⟩)).natAbs
            then (1 : ℝ) else 0) =
          (3 : ℝ) ^ B * ∑ u : Fin T → ZMod 3,
            (if M + 1 ≤ (runDrift 0 u).natAbs then (1 : ℝ) else 0) := by
        let ec : (Fin (T + B) → ZMod 3) ≃ (Fin (2 * N + 1) → ZMod 3) :=
          Equiv.piCongrLeft' (fun _ => ZMod 3) (finCongr hTB)
        rw [← ec.sum_comp, ← uniform_prefix_avg
          (fun u : Fin T → ZMod 3 => if M + 1 ≤ (runDrift 0 u).natAbs then (1 : ℝ) else 0)]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hfun : (fun i : Fin T => ec w ⟨i.1, by omega⟩) =
            fun i : Fin T => w (Fin.castAdd B i) := by
          ext i; simp [ec, Equiv.piCongrLeft']; rfl
        rw [hfun]
      rw [hsum_eq]
      have htl := uniform_tail_le T (M + 1)
      have h3T : (0 : ℝ) < (3 : ℝ) ^ T := by positivity
      have htl' : ∑ u : Fin T → ZMod 3,
          (if M + 1 ≤ (runDrift 0 u).natAbs then (1 : ℝ) else 0) ≤
          (3 : ℝ) ^ T * (7 * ((2 : ℝ) / 3) ^ (M + 1)) := by
        have hm := mul_le_mul_of_nonneg_left htl h3T.le
        rwa [← mul_assoc, mul_inv_cancel₀ h3T.ne', one_mul] at hm
      calc
        (3 : ℝ) ^ B * ∑ u : Fin T → ZMod 3,
            (if M + 1 ≤ (runDrift 0 u).natAbs then (1 : ℝ) else 0)
            ≤ (3 : ℝ) ^ B * ((3 : ℝ) ^ T * (7 * ((2 : ℝ) / 3) ^ (M + 1))) :=
              mul_le_mul_of_nonneg_left htl' (by positivity)
        _ = (3 : ℝ) ^ (2 * N + 1) * (7 * ((2 : ℝ) / 3) ^ (M + 1)) := by
              rw [← mul_assoc, ← pow_add, add_comm B T, hTB]
    have hsum_le := Finset.sum_le_sum hinner
    have hck : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
      rw [Int.card_Icc]; omega
    simp only [Finset.sum_const, hck, nsmul_eq_mul] at hsum_le
    have hpos : (0 : ℝ) < (((2 * N + 1) * 3 ^ (2 * N + 1) : ℕ) : ℝ) := by positivity
    have hcast : (((2 * N + 1) * 3 ^ (2 * N + 1) : ℕ) : ℝ) =
        ((2 * N + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (2 * N + 1) := by push_cast; ring
    calc
      (((2 * N + 1) * 3 ^ (2 * N + 1) : ℕ) : ℝ)⁻¹ * _
          ≤ (((2 * N + 1) * 3 ^ (2 * N + 1) : ℕ) : ℝ)⁻¹ *
              (((2 * N + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ (2 * N + 1) * (7 * ((2 : ℝ) / 3) ^ (M + 1)))) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hpos.le)
      _ = 7 * ((2 : ℝ) / 3) ^ (M + 1) := by
            rw [hcast, ← mul_assoc]
            field_simp [show ((2 * N + 1 : ℕ) : ℝ) ≠ 0 by positivity,
              show (3 : ℝ) ^ (2 * N + 1) ≠ 0 by positivity]
  let ν₀ : BoundedFunc Lamplighter →ₗ[ℝ] ℝ := (WeakDual.toStrongDual φ).toLinearMap
  have hν₀ : IsInvariantMean ν₀ := hφ
  have hφ_tail : ∀ M : ℕ, ν₀ (lampUpperTail M + lampLowerTail M) ≤
      7 * ((2 : ℝ) / 3) ^ (M + 1) := fun M =>
    mapClusterPt_le_of_eventually
      (mapClusterPt_comp hcl (WeakDual.eval_continuous (lampUpperTail M + lampLowerTail M)))
      (Filter.Eventually.of_forall fun N => htail_avg N M)
  obtain ⟨hu_f, hl_f, hu_nn, hl_nn, hbal, _, _⟩ :=
    lamp_mass_balance_and_character hν₀ lampQuotient_isCocycleBounded
  have hesc0 : upperEscape ν₀ + lowerEscape ν₀ = 0 := by
    refine le_antisymm ?_ (add_nonneg hu_nn hl_nn)
    have hle : ∀ M : ℕ, upperEscape ν₀ + lowerEscape ν₀ ≤ 7 * ((2 : ℝ) / 3) ^ (M + 1) := fun M => by
      have h1 := hφ_tail M
      rw [map_add, hu_f M, hl_f M] at h1
      have hp0_nn : 0 ≤ ν₀ (lampLevelInd 0) :=
        hν₀.1 _ fun x => by simp only [lampLevelInd_apply]; split_ifs <;> norm_num
      have hpw : 0 ≤ (1 / 2 : ℝ) ^ M * ν₀ (lampLevelInd 0) := mul_nonneg (by positivity) hp0_nn
      linarith
    have ht : Filter.Tendsto (fun M : ℕ => 7 * ((2 : ℝ) / 3) ^ (M + 1)) Filter.atTop (nhds 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2 : ℝ) / 3 < 1)).comp (Filter.tendsto_add_atTop_nat 1)
      simpa [mul_zero] using hp.const_mul 7
    exact ge_of_tendsto' ht hle
  have hp0_eq : ν₀ (lampLevelInd 0) = 1 / 3 := by linarith
  refine exists_extremalMean_in_face (fun ν => ν (lampLevelInd 0) = 1 / 3) ?_ ⟨ν₀, hν₀, hp0_eq⟩ ?_
  · exact isClosed_weakInvariantMeans.inter
      (isClosed_eq (WeakDual.eval_continuous (lampLevelInd 0)) continuous_const)
  · intro μ ν hμ hν a b ha hb hab hcomb
    have hμ_le := lamp_levelZero_le_third hμ
    have hν_le := lamp_levelZero_le_third hν
    change a * μ (lampLevelInd 0) + b * ν (lampLevelInd 0) = 1 / 3 at hcomb
    nlinarith

private lemma lamp_exists_extremal_escape (pos : Bool) :
    ∃ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ,
      IsExtremalMean ν ∧
      (if pos then upperEscape ν = 1 else lowerEscape ν = 1) := by
  let sym : ZMod 3 := if pos then 1 else 2
  let anchor : ℕ → Lamplighter := fun N =>
    ⟨∑ j ∈ Finset.Icc (-((4 * N : ℕ) : ℤ)) ((4 * N : ℕ) : ℤ), Finsupp.single j sym, 0⟩
  let F : ℕ → Finset Lamplighter := fun N => (lampFolner N).image fun x => x * anchor N
  have hinj : ∀ N : ℕ, Set.InjOn (fun x : Lamplighter => x * anchor N) (lampFolner N) :=
    fun N _ _ _ _ h => mul_right_cancel h
  have hne : ∀ N : ℕ, (F N).Nonempty := fun N => (lampFolner_nonempty N).image _
  have hfol : ∀ s ∈ lampGenSet, Filter.Tendsto
      (fun N : ℕ => (((F N).filter fun x => s⁻¹ * x ∉ F N).card : ℝ) / ((F N).card : ℝ))
      Filter.atTop (nhds 0) := by
    intro s hs
    have heq : (fun N : ℕ => (((F N).filter fun x => s⁻¹ * x ∉ F N).card : ℝ) /
        ((F N).card : ℝ)) =
        fun N : ℕ => (((lampFolner N).filter fun x => s⁻¹ * x ∉ lampFolner N).card : ℝ) /
          ((lampFolner N).card : ℝ) := by
      ext N
      have hc1 : (F N).card = (lampFolner N).card := Finset.card_image_of_injOn (hinj N)
      have hc2 : ((F N).filter fun x => s⁻¹ * x ∉ F N).card =
          ((lampFolner N).filter fun x => s⁻¹ * x ∉ lampFolner N).card := by
        have himg : ((F N).filter fun x => s⁻¹ * x ∉ F N) =
            ((lampFolner N).filter fun x => s⁻¹ * x ∉ lampFolner N).image
              (fun x => x * anchor N) := by
          ext y
          simp only [F, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
            refine ⟨x, ⟨hx, fun hmem => hnot ⟨s⁻¹ * x, hmem, mul_assoc _ _ _⟩⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩
            refine ⟨⟨x, hx, rfl⟩, ?_⟩
            rintro ⟨z, hz, hzeq⟩
            rw [← mul_assoc] at hzeq
            exact hnot ((mul_right_cancel hzeq).symm ▸ hz)
        rw [himg, Finset.card_image_of_injOn (fun a _ b _ h => mul_right_cancel h)]
      rw [hc1, hc2]
    rw [heq]
    exact lampFolner_boundary_tendsto s hs
  obtain ⟨φ, hφ, hcl⟩ := exists_folner_cluster_mean lampGenSet_isSymmGenSet F hne hfol
  have hval_on_F : ∀ (N : ℕ) (x : Lamplighter), x ∈ lampFolner N →
      (if pos then (N : ℤ) ≤ lampQuotientInt (x * anchor N)
       else lampQuotientInt (x * anchor N) ≤ -(N : ℤ)) := by
    intro N x hx
    obtain ⟨hk, hsupp⟩ := (mem_lampFolner_iff N x).1 hx
    rw [Finset.mem_Icc] at hk
    set f := (x * anchor N).lamp
    have hf_apply : ∀ j : ℤ, f j = x.lamp j +
        (if j - x.pos ∈ Finset.Icc (-((4 * N : ℕ) : ℤ)) ((4 * N : ℕ) : ℤ) then sym else 0) := by
      intro j
      change x.lamp j + shiftFinsupp x.pos (anchor N).lamp j = _
      rw [shiftFinsupp_apply]
      congr 1
      simp only [anchor, Finsupp.finsetSum_apply]
      by_cases hm : j - x.pos ∈ Finset.Icc (-((4 * N : ℕ) : ℤ)) ((4 * N : ℕ) : ℤ)
      · rw [if_pos hm, Finset.sum_eq_single (j - x.pos)
          (fun b _ hb => Finsupp.single_eq_of_ne hb.symm) (fun h => (h hm).elim),
          Finsupp.single_eq_same]
      · rw [if_neg hm, Finset.sum_eq_zero fun b hb => Finsupp.single_eq_of_ne fun heq =>
          hm (by rwa [heq])]
    let L : ℕ := (4 * N - x.pos).toNat
    have hstart : (0 : ℤ) - (L : ℤ) = x.pos - (4 * N : ℤ) := by omega
    have hq_fold : lampQuotientInt (x * anchor N) = foldDrift (fun j => f j) (0 - (L : ℤ)) L :=
      driftFoldAt_eq_of_forall_lt (L := L) fun j hj => by
        rw [hstart] at hj
        rw [hf_apply j, hsupp j (by omega), if_neg (by rw [Finset.mem_Icc]; omega), add_zero]
    have hfirst : ∀ r : ℕ, r ≤ 3 * N →
        foldDrift (fun j => f j) (0 - (L : ℤ)) r = if pos then (r : ℤ) else -(r : ℤ) := by
      intro r hr
      induction r with
      | zero => simp [foldDrift]
      | succ r ih =>
        rw [foldDrift, ih (Nat.le_of_succ_le hr)]
        have hfj : f (0 - (L : ℤ) + (r : ℤ)) = sym := by
          rw [hf_apply, hsupp _ (by omega), if_pos (by rw [Finset.mem_Icc]; omega), zero_add]
        rw [hfj]
        cases pos
        · simp only [sym, Bool.false_eq_true, ↓reduceIte, driftStep_two, Nat.cast_add, Nat.cast_one]
          ring
        · simp [sym, driftStep_one, Nat.cast_add]
    have hrest : ∀ d : ℕ,
        |foldDrift (fun j => f j) (0 - (L : ℤ)) (3 * N + d) -
          foldDrift (fun j => f j) (0 - (L : ℤ)) (3 * N)| ≤ (d : ℤ) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show 3 * N + (d + 1) = (3 * N + d) + 1 by omega, foldDrift]
        have hs := driftStep_step_bound (foldDrift (fun j => f j) (0 - (L : ℤ)) (3 * N + d))
          (f (0 - (L : ℤ) + ((3 * N + d : ℕ) : ℤ)))
        have ht := abs_sub_le
          (driftStep (foldDrift (fun j => f j) (0 - (L : ℤ)) (3 * N + d))
            (f (0 - (L : ℤ) + ((3 * N + d : ℕ) : ℤ))))
          (foldDrift (fun j => f j) (0 - (L : ℤ)) (3 * N + d))
          (foldDrift (fun j => f j) (0 - (L : ℤ)) (3 * N))
        omega
    have h3N_le : 3 * N ≤ L := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h3N_le
    have hd_le : d ≤ 2 * N := by omega
    rw [hq_fold, hd]
    have hr := hrest d
    rw [hfirst (3 * N) le_rfl] at hr
    rw [abs_le] at hr
    have hfv : foldDrift (fun j => f j) (0 - ((3 * N + d : ℕ) : ℤ)) (3 * N + d) =
        foldDrift (fun j => f j) (0 - (L : ℤ)) (3 * N + d) := by
      have hLeq : 3 * N + d = L := by omega
      rw [hLeq]
    rw [hfv]
    generalize foldDrift (fun j => f j) (0 - (L : ℤ)) (3 * N + d) = fv at hr ⊢
    cases pos <;> simp only [↓reduceIte, Bool.false_eq_true] at hr ⊢ <;> omega
  let tailInd : ℕ → BoundedFunc Lamplighter :=
    fun M => if pos then lampUpperTail M else lampLowerTail M
  have htail_one : ∀ M : ℕ, (WeakDual.toStrongDual φ).toLinearMap (tailInd M) = 1 := fun M => by
    refine mapClusterPt_real_eq_of_tendsto
      (mapClusterPt_comp hcl (WeakDual.eval_continuous (tailInd M))) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop M] with N hNM
    have hall : ∀ y ∈ F N, tailInd M y = 1 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hv := hval_on_F N x hx
      cases pos <;> simp only [tailInd, ↓reduceIte, Bool.false_eq_true,
        lampUpperTail_apply, lampLowerTail_apply] at hv ⊢ <;>
        exact if_pos (by omega)
    have hpos : ((F N).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hne N).card_pos.ne'
    rw [finsetAvg_apply, Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hpos]
  obtain ⟨ν, hνext, hνall⟩ := exists_extremalMean_in_face
    (fun μ => ∀ M : ℕ, μ (tailInd M) = 1)
    (by
      have heq : {φ : WeakDual ℝ (BoundedFunc Lamplighter) |
          IsWeakInvariantMean φ ∧
            ∀ M : ℕ, (WeakDual.toStrongDual φ).toLinearMap (tailInd M) = 1} =
          {φ | IsWeakInvariantMean φ} ∩ ⋂ M : ℕ, {φ | φ (tailInd M) = 1} := by
        ext φ
        simp only [Set.mem_inter_iff, Set.mem_iInter]
        rfl
      rw [heq]
      exact isClosed_weakInvariantMeans.inter
        (isClosed_iInter fun M => isClosed_eq (WeakDual.eval_continuous (tailInd M))
          continuous_const))
    ⟨(WeakDual.toStrongDual φ).toLinearMap, hφ, htail_one⟩
    (fun μ₁ μ₂ hμ₁ hμ₂ a b ha hb hab hcomb M => by
      have h1 : μ₁ (tailInd M) ≤ 1 := mean_le_of_forall_le hμ₁ _ fun x => by
        cases pos <;> simp [tailInd, lampUpperTail_apply, lampLowerTail_apply] <;>
          split_ifs <;> norm_num
      have h2 : μ₂ (tailInd M) ≤ 1 := mean_le_of_forall_le hμ₂ _ fun x => by
        cases pos <;> simp [tailInd, lampUpperTail_apply, lampLowerTail_apply] <;>
          split_ifs <;> norm_num
      have hc : a * μ₁ (tailInd M) + b * μ₂ (tailInd M) = 1 := hcomb M
      nlinarith)
  refine ⟨ν, hνext, ?_⟩
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, lowerEscape]
    simp only [tailInd, Bool.false_eq_true, ↓reduceIte] at hνall
    simp [hνall]
  · simp only [↓reduceIte, upperEscape]
    simp only [tailInd, ↓reduceIte] at hνall
    simp [hνall]

/-! ### Three-phase decomposition of extremal means on `Lamplighter` -/

private lemma lamp_tail_functional {ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ}
    (hν : IsInvariantMean ν) (pos : Bool) :
    let tail : ℕ → BoundedFunc Lamplighter :=
      fun M => if pos then lampUpperTail M else lampLowerTail M
    let esc : ℝ := if pos then upperEscape ν else lowerEscape ν
    ∃ μ : BoundedFunc Lamplighter →ₗ[ℝ] ℝ,
      (∀ f : BoundedFunc Lamplighter,
        Filter.Tendsto (fun M : ℕ => ν (pointwiseMul f (tail M))) Filter.atTop (nhds (μ f))) ∧
      (∀ f : BoundedFunc Lamplighter, (∀ x, 0 ≤ f x) → 0 ≤ μ f) ∧
      μ (constOne Lamplighter) = esc ∧
      (∀ M : ℕ, μ (tail M) = esc) ∧
      (∀ (s : Lamplighter) (f : BoundedFunc Lamplighter), μ (leftShift s f) = μ f) := by
  intro tail esc
  obtain ⟨hu_f, hl_f, _, _, _, _, _⟩ :=
    lamp_mass_balance_and_character hν lampQuotient_isCocycleBounded
  have htail_form : ∀ M : ℕ, ν (tail M) = esc + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0) := fun M => by
    cases pos
    · simpa [tail, esc] using hl_f M
    · simpa [tail, esc] using hu_f M
  have htail_pt_mono : ∀ {M N : ℕ}, M ≤ N → ∀ x : Lamplighter, tail N x ≤ tail M x := by
    intro M N hMN x
    have hMNz : (M : ℤ) ≤ (N : ℤ) := Nat.cast_le.2 hMN
    cases pos <;> simp only [tail, ↓reduceIte, Bool.false_eq_true,
      lampUpperTail_apply, lampLowerTail_apply] <;>
      (generalize lampQuotientInt x = qx; split_ifs <;> first | (exfalso; omega) | norm_num)
  have hcauchy : ∀ f : BoundedFunc Lamplighter,
      CauchySeq (fun M : ℕ => ν (pointwiseMul f (tail M))) := by
    intro f
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp0_nn : 0 ≤ ν (lampLevelInd 0) :=
      hν.1 _ fun x => by simp only [lampLevelInd_apply]; split_ifs <;> norm_num
    have hdec : Filter.Tendsto
        (fun M : ℕ => ‖f‖ * ((1 / 2 : ℝ) ^ M * ν (lampLevelInd 0))) Filter.atTop (nhds 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      simpa [mul_zero] using (hp.mul_const (ν (lampLevelInd 0))).const_mul ‖f‖
    obtain ⟨M₀, hM₀⟩ := (hdec.eventually (Iio_mem_nhds (half_pos hε))).exists
    have hstep : ∀ M N : ℕ, M ≤ N →
        |ν (pointwiseMul f (tail M)) - ν (pointwiseMul f (tail N))| ≤
          ‖f‖ * ((1 / 2 : ℝ) ^ M * ν (lampLevelInd 0)) := by
      intro M N hMN
      rw [← map_sub]
      have hle1 : ν (pointwiseMul f (tail M) - pointwiseMul f (tail N)) ≤
          ν (‖f‖ • (tail M - tail N)) := mean_mono hν fun x => by
        change f x * tail M x - f x * tail N x ≤ ‖f‖ * (tail M x - tail N x)
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_right ((abs_le.1 (boundedFunc_abs_le_norm f x)).2)
          (sub_nonneg.2 (htail_pt_mono hMN x))
      have hle2 : -ν (‖f‖ • (tail M - tail N)) ≤
          ν (pointwiseMul f (tail M) - pointwiseMul f (tail N)) := by
        rw [← map_neg]
        refine mean_mono hν fun x => ?_
        change -(‖f‖ * (tail M x - tail N x)) ≤ f x * tail M x - f x * tail N x
        rw [← mul_sub, ← neg_mul]
        exact mul_le_mul_of_nonneg_right ((abs_le.1 (boundedFunc_abs_le_norm f x)).1)
          (sub_nonneg.2 (htail_pt_mono hMN x))
      have hrhs : ν (‖f‖ • (tail M - tail N)) ≤ ‖f‖ * ((1 / 2 : ℝ) ^ M * ν (lampLevelInd 0)) := by
        rw [map_smul, smul_eq_mul, map_sub, htail_form M, htail_form N]
        have : 0 ≤ (1 / 2 : ℝ) ^ N * ν (lampLevelInd 0) := mul_nonneg (by positivity) hp0_nn
        exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg f)
      exact (abs_le.2 ⟨hle2, hle1⟩).trans hrhs
    refine ⟨M₀, fun a ha b hb => ?_⟩
    rw [Real.dist_eq]
    have ha' := (hstep M₀ a ha).trans_lt hM₀
    have hb' := (hstep M₀ b hb).trans_lt hM₀
    have htri := abs_sub_le (ν (pointwiseMul f (tail a))) (ν (pointwiseMul f (tail M₀)))
      (ν (pointwiseMul f (tail b)))
    rw [abs_sub_comm (ν (pointwiseMul f (tail a))) (ν (pointwiseMul f (tail M₀)))] at htri
    linarith
  let limFn : BoundedFunc Lamplighter → ℝ :=
    fun f => (cauchySeq_tendsto_of_complete (hcauchy f)).choose
  have hlim : ∀ f : BoundedFunc Lamplighter,
      Filter.Tendsto (fun M : ℕ => ν (pointwiseMul f (tail M))) Filter.atTop (nhds (limFn f)) :=
    fun f => (cauchySeq_tendsto_of_complete (hcauchy f)).choose_spec
  let μ : BoundedFunc Lamplighter →ₗ[ℝ] ℝ :=
    { toFun := limFn
      map_add' := fun f g => tendsto_nhds_unique (hlim (f + g)) (by
        have hrew : (fun M : ℕ => ν (pointwiseMul (f + g) (tail M))) =
            fun M : ℕ => ν (pointwiseMul f (tail M)) + ν (pointwiseMul g (tail M)) := by
          ext M; rw [pointwiseMul_add_left, map_add]
        rw [hrew]
        exact (hlim f).add (hlim g))
      map_smul' := fun c f => tendsto_nhds_unique (hlim (c • f)) (by
        have hrew : (fun M : ℕ => ν (pointwiseMul (c • f) (tail M))) =
            fun M : ℕ => c * ν (pointwiseMul f (tail M)) := by
          ext M; rw [pointwiseMul_smul_left, map_smul, smul_eq_mul]
        rw [hrew]
        simpa using (hlim f).const_mul c) }
  have hpos : ∀ f : BoundedFunc Lamplighter, (∀ x, 0 ≤ f x) → 0 ≤ μ f := fun f hf =>
    ge_of_tendsto' (hlim f) fun M => hν.1 _ fun x => mul_nonneg (hf x) (by
      cases pos <;> simp only [tail, ↓reduceIte, Bool.false_eq_true,
        lampUpperTail_apply, lampLowerTail_apply] <;> split_ifs <;> norm_num)
  have htail_tend : Filter.Tendsto (fun M : ℕ => ν (tail M)) Filter.atTop (nhds esc) := by
    have hrew : (fun M : ℕ => ν (tail M)) =
        fun M : ℕ => esc + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0) := funext htail_form
    rw [hrew]
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using tendsto_const_nhds.add (hp.mul_const (ν (lampLevelInd 0)))
  have hone : μ (constOne Lamplighter) = esc := by
    refine tendsto_nhds_unique (hlim (constOne Lamplighter)) ?_
    have hrew : (fun M : ℕ => ν (pointwiseMul (constOne Lamplighter) (tail M))) =
        fun M : ℕ => ν (tail M) := by
      ext M; rw [pointwiseMul_comm, pointwiseMul_constOne]
    rwa [hrew]
  have hμ_tail : ∀ M₀ : ℕ, μ (tail M₀) = esc := fun M₀ => by
    refine tendsto_nhds_unique (hlim (tail M₀)) (htail_tend.congr' ?_)
    filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
    congr 1
    ext x
    have hMz : (M₀ : ℤ) ≤ (M : ℤ) := Nat.cast_le.2 hM
    cases pos <;> simp only [tail, ↓reduceIte, Bool.false_eq_true, pointwiseMul_apply,
      lampUpperTail_apply, lampLowerTail_apply] <;>
      (generalize lampQuotientInt x = qx; split_ifs <;> first | (exfalso; omega) | norm_num)
  have hshift_diff : ∀ s ∈ lampGenSet, ∀ M : ℕ,
      ν (mkBounded (fun x => |tail M x - leftShift s (tail M) x|) 2 fun x => by
        have h1 : |tail M x| ≤ 1 := by
          cases pos <;> simp [tail, lampUpperTail_apply, lampLowerTail_apply] <;>
            split_ifs <;> norm_num
        have h2 : |leftShift s (tail M) x| ≤ 1 := by
          cases pos <;>
            simp [tail, leftShift_apply, lampUpperTail_apply, lampLowerTail_apply] <;>
            split_ifs <;> norm_num
        rw [abs_abs]; linarith [abs_sub (tail M x) (leftShift s (tail M) x)]) ≤
      2 * (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0) := by
    intro s hs M
    have hpt : ∀ x : Lamplighter,
        |tail M x - leftShift s (tail M) x| ≤
          lampLevelInd (if pos then (M : ℤ) else -(M : ℤ)) x +
          lampLevelInd (if pos then ((M + 1 : ℕ) : ℤ) else -((M + 1 : ℕ) : ℤ)) x := by
      intro x
      have hst : |lampQuotientInt (s⁻¹ * x) - lampQuotientInt x| ≤ 1 := by
        have h := lampQuotient_gen_step (lampGenSet_isSymmGenSet.1 s hs) x
        simp only [lampQuotient] at h
        exact_mod_cast h
      cases pos <;>
        simp only [tail, ↓reduceIte, Bool.false_eq_true, leftShift_apply,
          lampUpperTail_apply, lampLowerTail_apply, lampLevelInd_apply] <;>
        (have hMc : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by push_cast; rfl
         simp only [hMc]; rw [abs_le] at hst
         generalize lampQuotientInt x = q1 at hst ⊢
         generalize lampQuotientInt (s⁻¹ * x) = q2 at hst ⊢
         split_ifs <;> first | (exfalso; omega) | norm_num)
    calc
      ν (mkBounded _ 2 _)
          ≤ ν (lampLevelInd (if pos then (M : ℤ) else -(M : ℤ)) +
              lampLevelInd (if pos then ((M + 1 : ℕ) : ℤ) else -((M + 1 : ℕ) : ℤ))) :=
            mean_mono hν hpt
      _ = ((1 / 2 : ℝ) ^ M + (1 / 2 : ℝ) ^ (M + 1)) * ν (lampLevelInd 0) := by
            let m₁ : ℤ := if pos then (M : ℤ) else -(M : ℤ)
            let m₂ : ℤ := if pos then ((M + 1 : ℕ) : ℤ) else -((M + 1 : ℕ) : ℤ)
            change ν (lampLevelInd m₁ + lampLevelInd m₂) = _
            rw [map_add, lamp_stationary_law hν m₁, lamp_stationary_law hν m₂]
            have hm1 : m₁.natAbs = M := by cases pos <;> simp [m₁]
            have hm2 : m₂.natAbs = M + 1 := by
              cases pos <;> simp only [m₂, ↓reduceIte, Bool.false_eq_true] <;> omega
            rw [hm1, hm2]
            ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0) := by
            have hp0_nn : 0 ≤ ν (lampLevelInd 0) :=
              hν.1 _ fun x => by simp only [lampLevelInd_apply]; split_ifs <;> norm_num
            rw [pow_succ]
            nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M by positivity]
  have hinv_gen : ∀ s ∈ lampGenSet, ∀ f : BoundedFunc Lamplighter, μ (leftShift s f) = μ f := by
    intro s hs f
    have hdiff0 : Filter.Tendsto
        (fun M : ℕ => ν (pointwiseMul (leftShift s f) (tail M)) - ν (pointwiseMul f (tail M)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun M => ?_) (by
        have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)
        simpa [mul_zero, zero_mul] using
          ((hp.const_mul 2).mul_const (ν (lampLevelInd 0))).const_mul ‖f‖)
      rw [Real.norm_eq_abs]
      have hinv_eq : ν (pointwiseMul f (tail M)) =
          ν (pointwiseMul (leftShift s f) (leftShift s (tail M))) := by
        rw [← leftShift_pointwiseMul, hν.2.2]
      rw [hinv_eq, ← map_sub]
      set D := mkBounded (fun x => |tail M x - leftShift s (tail M) x|) 2 fun x => by
        have h1 : |tail M x| ≤ 1 := by
          cases pos <;> simp [tail, lampUpperTail_apply, lampLowerTail_apply] <;>
            split_ifs <;> norm_num
        have h2 : |leftShift s (tail M) x| ≤ 1 := by
          cases pos <;>
            simp [tail, leftShift_apply, lampUpperTail_apply, lampLowerTail_apply] <;>
            split_ifs <;> norm_num
        rw [abs_abs]; linarith [abs_sub (tail M x) (leftShift s (tail M) x)]
      have hub : ν (pointwiseMul (leftShift s f) (tail M) -
          pointwiseMul (leftShift s f) (leftShift s (tail M))) ≤ ‖f‖ * ν D := by
        rw [← smul_eq_mul, ← map_smul]
        refine mean_mono hν fun x => ?_
        simp only [lp.coeFn_sub, Pi.sub_apply, pointwiseMul_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, ← mul_sub]
        calc
          leftShift s f x * (tail M x - leftShift s (tail M) x)
              ≤ |leftShift s f x * (tail M x - leftShift s (tail M) x)| := le_abs_self _
          _ = |leftShift s f x| * D x := abs_mul _ _
          _ ≤ ‖f‖ * D x := mul_le_mul_of_nonneg_right
              (boundedFunc_abs_le_norm f (s⁻¹ * x)) (abs_nonneg _)
      have hlb : -(‖f‖ * ν D) ≤ ν (pointwiseMul (leftShift s f) (tail M) -
          pointwiseMul (leftShift s f) (leftShift s (tail M))) := by
        rw [← smul_eq_mul, ← map_smul, ← map_neg]
        refine mean_mono hν fun x => ?_
        simp only [lp.coeFn_neg, Pi.neg_apply, lp.coeFn_sub, Pi.sub_apply, pointwiseMul_apply,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub]
        have h1 : |leftShift s f x * (tail M x - leftShift s (tail M) x)| ≤ ‖f‖ * D x := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (boundedFunc_abs_le_norm f (s⁻¹ * x)) (abs_nonneg _)
        exact (abs_le.1 h1).1
      refine (abs_le.2 ⟨hlb, hub⟩).trans ?_
      exact (mul_le_mul_of_nonneg_left (hshift_diff s hs M) (norm_nonneg f)).trans_eq
        (by rw [one_div, inv_pow])
    have hlim_sub := (hlim (leftShift s f)).sub (hlim f)
    exact sub_eq_zero.1 (tendsto_nhds_unique hlim_sub hdiff0)
  have hinv_all : ∀ (g : Lamplighter) (f : BoundedFunc Lamplighter), μ (leftShift g f) = μ f := by
    let K : Subgroup Lamplighter :=
      { carrier := {g | ∀ f, μ (leftShift g f) = μ f}
        one_mem' := fun f => by rw [leftShift_one]
        mul_mem' := fun {a b} ha hb f => by rw [leftShift_mul, ha, hb]
        inv_mem' := fun {a} ha f => by
          have h := ha (leftShift a⁻¹ f)
          rw [← leftShift_mul, mul_inv_cancel, leftShift_one] at h
          exact h.symm }
    have hle : Subgroup.closure (lampGenSet : Set Lamplighter) ≤ K :=
      (Subgroup.closure_le K).2 fun s hs => hinv_gen s hs
    intro g
    have hg : g ∈ Subgroup.closure (lampGenSet : Set Lamplighter) := by
      rw [lampGenSet_isSymmGenSet.2]; exact Subgroup.mem_top g
    exact hle hg
  exact ⟨μ, hlim, hpos, hone, hμ_tail, hinv_all⟩

private lemma lamp_extremal_trichotomy {ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ}
    (hν_ext : IsExtremalMean ν) :
    (ν (lampLevelInd 0) = 1 / 3 ∧ upperEscape ν = 0 ∧ lowerEscape ν = 0) ∨
    (ν (lampLevelInd 0) = 0 ∧ upperEscape ν = 1 ∧ lowerEscape ν = 0) ∨
    (ν (lampLevelInd 0) = 0 ∧ upperEscape ν = 0 ∧ lowerEscape ν = 1) := by
  have hν : IsInvariantMean ν := (mem_extremePoints_iff_left.1 hν_ext).1
  have hext := (mem_extremePoints_iff_left.1 hν_ext).2
  obtain ⟨_, _, hu_nn, hl_nn, hbal, _, _⟩ :=
    lamp_mass_balance_and_character hν lampQuotient_isCocycleBounded
  have hsub_le : ∀ pos : Bool,
      (if pos then upperEscape ν else lowerEscape ν) = 0 ∨
      (if pos then upperEscape ν else lowerEscape ν) = 1 := by
    intro pos
    obtain ⟨μ, hlim, hμ_pos, hμ_one, hμ_tail, hμ_inv⟩ := lamp_tail_functional hν pos
    set esc : ℝ := if pos then upperEscape ν else lowerEscape ν
    set tail : ℕ → BoundedFunc Lamplighter :=
      fun M => if pos then lampUpperTail M else lampLowerTail M
    have hesc_nn : 0 ≤ esc := by cases pos <;> simp [esc, hu_nn, hl_nn]
    have hμ_le : ∀ f : BoundedFunc Lamplighter, (∀ x, 0 ≤ f x) → μ f ≤ ν f := fun f hf =>
      le_of_tendsto' (hlim f) fun M => mean_mono hν fun x => by
        change f x * tail M x ≤ f x
        have ht : tail M x ≤ 1 := by
          cases pos <;> simp only [tail, ↓reduceIte, Bool.false_eq_true,
            lampUpperTail_apply, lampLowerTail_apply] <;> split_ifs <;> norm_num
        nlinarith [hf x]
    have hesc_le : esc ≤ 1 := by rw [← hμ_one, ← hν.2.1]; exact hμ_le _ fun _ => zero_le_one
    by_cases h0 : esc = 0
    · exact Or.inl h0
    · by_cases h1 : esc = 1
      · exact Or.inr h1
      · exfalso
        have hp : 0 < esc := lt_of_le_of_ne hesc_nn (Ne.symm h0)
        have hq1 : 0 < 1 - esc := sub_pos.2 (lt_of_le_of_ne hesc_le h1)
        let ν₁ : BoundedFunc Lamplighter →ₗ[ℝ] ℝ := esc⁻¹ • μ
        let ν₂ : BoundedFunc Lamplighter →ₗ[ℝ] ℝ := (1 - esc)⁻¹ • (ν - μ)
        have hν₁ : IsInvariantMean ν₁ :=
          ⟨fun f hf => mul_nonneg (inv_nonneg.2 hp.le) (hμ_pos f hf),
           by change esc⁻¹ * μ (constOne Lamplighter) = 1; rw [hμ_one, inv_mul_cancel₀ h0],
           fun s f => by change esc⁻¹ * μ (leftShift s f) = esc⁻¹ * μ f; rw [hμ_inv]⟩
        have hν₂ : IsInvariantMean ν₂ :=
          ⟨fun f hf => mul_nonneg (inv_nonneg.2 hq1.le) (sub_nonneg.2 (hμ_le f hf)),
           by
             change (1 - esc)⁻¹ * (ν (constOne Lamplighter) - μ (constOne Lamplighter)) = 1
             rw [hν.2.1, hμ_one, inv_mul_cancel₀ hq1.ne'],
           fun s f => by
             change (1 - esc)⁻¹ * (ν (leftShift s f) - μ (leftShift s f)) =
               (1 - esc)⁻¹ * (ν f - μ f)
             rw [hν.2.2, hμ_inv]⟩
        have hseg : ν ∈ openSegment ℝ ν₁ ν₂ := by
          refine ⟨esc, 1 - esc, hp, hq1, by ring, ?_⟩
          ext f
          change esc * (esc⁻¹ * μ f) + (1 - esc) * ((1 - esc)⁻¹ * (ν f - μ f)) = ν f
          rw [mul_inv_cancel_left₀ h0, mul_inv_cancel_left₀ hq1.ne']
          ring
        have heq : ν₁ = ν := hext ν₁ hν₁ ν₂ hν₂ hseg
        have hall : ∀ M : ℕ, ν (tail M) = 1 := fun M => by
          rw [← heq]
          change esc⁻¹ * μ (tail M) = 1
          rw [hμ_tail M, inv_mul_cancel₀ h0]
        have hesc1 : esc = 1 := by
          cases pos
          · simp only [esc, Bool.false_eq_true, ↓reduceIte, lowerEscape]
            simp only [tail, Bool.false_eq_true, ↓reduceIte] at hall
            simp [hall]
          · simp only [esc, ↓reduceIte, upperEscape]
            simp only [tail, ↓reduceIte] at hall
            simp [hall]
        exact h1 hesc1
  have hu01 : upperEscape ν = 0 ∨ upperEscape ν = 1 := by simpa using hsub_le true
  have hl01 : lowerEscape ν = 0 ∨ lowerEscape ν = 1 := by simpa using hsub_le false
  have hp0_nn : 0 ≤ ν (lampLevelInd 0) :=
    hν.1 _ fun x => by simp only [lampLevelInd_apply]; split_ifs <;> norm_num
  rcases hu01 with hu0 | hu1 <;> rcases hl01 with hl0 | hl1
  · exact Or.inl ⟨by linarith, hu0, hl0⟩
  · exact Or.inr (Or.inr ⟨by linarith, hu0, hl1⟩)
  · exact Or.inr (Or.inl ⟨by linarith, hu1, hl0⟩)
  · linarith

/-! ### Simultaneous left/right word-metric counterexamples on `(A × A) ≀ ℤ` -/

private lemma dw_ext {A : Type} [Zero A] {x y : DoubleWreath A}
    (h1 : x.lamp1 = y.lamp1) (h2 : x.lamp2 = y.lamp2) (h3 : x.pos = y.pos) : x = y := by
  cases x
  cases y
  simp_all

private noncomputable instance dwDecEq (A : Type) [Zero A] : DecidableEq (DoubleWreath A) :=
  Classical.decEq (DoubleWreath A)

end Helpers

/-- Canonical group structure on `DoubleWreath A = (A × A) ≀ ℤ`. -/
noncomputable instance instGroupDoubleWreath (A : Type) [AddCommGroup A] :
    Group (DoubleWreath A) where
  mul := DoubleWreath.mul
  one := DoubleWreath.one A
  inv := DoubleWreath.inv
  mul_assoc x y z := by
    cases x with | mk f1 f2 px =>
    cases y with | mk g1 g2 py =>
    cases z with | mk h1 h2 pz =>
    change DoubleWreath.mk _ _ _ = DoubleWreath.mk _ _ _
    rw [DoubleWreath.mk.injEq]
    have hidx : ∀ j : ℤ, j + -(px + py) = j + -px + -py := fun j => by ring
    refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_, add_assoc px py pz⟩
    · change (f1 j + g1 (j + -px)) + h1 (j + -(px + py)) =
        f1 j + (g1 (j + -px) + h1 (j + -px + -py))
      rw [hidx j, add_assoc]
    · change (f2 j + g2 (j + -px)) + h2 (j + -(px + py)) =
        f2 j + (g2 (j + -px) + h2 (j + -px + -py))
      rw [hidx j, add_assoc]
  one_mul x := by
    cases x with | mk f1 f2 px =>
    change DoubleWreath.mk _ _ _ = DoubleWreath.mk _ _ _
    rw [DoubleWreath.mk.injEq]
    refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_, zero_add px⟩
    · change (0 : A) + f1 (j + -(0 : ℤ)) = f1 j; simp
    · change (0 : A) + f2 (j + -(0 : ℤ)) = f2 j; simp
  mul_one x := by
    cases x with | mk f1 f2 px =>
    change DoubleWreath.mk _ _ _ = DoubleWreath.mk _ _ _
    rw [DoubleWreath.mk.injEq]
    refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun j => ?_, add_zero px⟩
    · change f1 j + (0 : A) = f1 j; exact add_zero _
    · change f2 j + (0 : A) = f2 j; exact add_zero _
  inv_mul_cancel x := by
    cases x with | mk f1 f2 px =>
    change DoubleWreath.mk _ _ _ = DoubleWreath.mk _ _ _
    rw [DoubleWreath.mk.injEq]
    exact ⟨neg_add_cancel _, neg_add_cancel _, neg_add_cancel px⟩
section Helpers

private lemma dw_one_def (A : Type) [AddCommGroup A] : (1 : DoubleWreath A) = ⟨0, 0, 0⟩ := rfl

private lemma dw_mul_def {A : Type} [AddCommGroup A] (x y : DoubleWreath A) :
    x * y = ⟨x.lamp1 + shiftFinsupp x.pos y.lamp1,
      x.lamp2 + shiftFinsupp x.pos y.lamp2, x.pos + y.pos⟩ :=
  rfl

private lemma dw_inv_def {A : Type} [AddCommGroup A] (x : DoubleWreath A) :
    x⁻¹ = ⟨-(shiftFinsupp (-x.pos) x.lamp1), -(shiftFinsupp (-x.pos) x.lamp2), -x.pos⟩ :=
  rfl

private lemma dwFlip1_inv {A : Type} [AddCommGroup A] (a : A) :
    (dwFlip1 a)⁻¹ = dwFlip1 (-a) := by
  refine dw_ext ?_ ?_ (by simp [dw_inv_def, dwFlip1])
  · change -(shiftFinsupp (-0) (Finsupp.single (0 : ℤ) a)) = Finsupp.single 0 (-a)
    rw [neg_zero, shiftFinsupp_zero, Finsupp.single_neg]
  · change -(shiftFinsupp (-0) (0 : ℤ →₀ A)) = 0
    rw [shiftFinsupp_map_zero, neg_zero]

private lemma dwFlip2_inv {A : Type} [AddCommGroup A] (a : A) :
    (dwFlip2 a)⁻¹ = dwFlip2 (-a) := by
  refine dw_ext ?_ ?_ (by simp [dw_inv_def, dwFlip2])
  · change -(shiftFinsupp (-0) (0 : ℤ →₀ A)) = 0
    rw [shiftFinsupp_map_zero, neg_zero]
  · change -(shiftFinsupp (-0) (Finsupp.single (0 : ℤ) a)) = Finsupp.single 0 (-a)
    rw [neg_zero, shiftFinsupp_zero, Finsupp.single_neg]

private lemma dwShift_zpow {A : Type} [AddCommGroup A] (k : ℤ) :
    (dwShift A) ^ k = (⟨0, 0, k⟩ : DoubleWreath A) := by
  have hnat : ∀ n : ℕ, (dwShift A) ^ n = (⟨0, 0, (n : ℤ)⟩ : DoubleWreath A) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact dw_one_def A
    | succ n ih =>
      rw [pow_succ, ih, dw_mul_def]
      refine dw_ext ?_ ?_ (by simp [dwShift])
      · simp [dwShift, shiftFinsupp_map_zero]
      · simp [dwShift, shiftFinsupp_map_zero]
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat (n + 1), dw_inv_def]
    refine dw_ext ?_ ?_ rfl
    · simp [shiftFinsupp_map_zero]
    · simp [shiftFinsupp_map_zero]

private noncomputable def dwGenSet {A : Type} [AddCommGroup A] (oneA : A) :
    Finset (DoubleWreath A) :=
  {dwFlip1 oneA, (dwFlip1 oneA)⁻¹, dwFlip2 oneA, (dwFlip2 oneA)⁻¹, dwShift A, (dwShift A)⁻¹}

private lemma dwGenSet_isSymmGenSet {A : Type} [AddCommGroup A] {oneA : A}
    (hgen : ∀ a : A, ∃ z : ℤ, z • oneA = a) : IsSymmGenSet (dwGenSet oneA) := by
  let S := dwGenSet oneA
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [dwGenSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [eq_top_iff]
    intro x _
    let H := Subgroup.closure (S : Set (DoubleWreath A))
    have ha1 : dwFlip1 oneA ∈ H := Subgroup.subset_closure (by simp [S, dwGenSet])
    have ha2 : dwFlip2 oneA ∈ H := Subgroup.subset_closure (by simp [S, dwGenSet])
    have ht : dwShift A ∈ H := Subgroup.subset_closure (by simp [S, dwGenSet])
    have hsingle1_zsmul : ∀ (j z : ℤ), (⟨Finsupp.single j (z • oneA), 0,
      0⟩ : DoubleWreath A) ∈ H := by
      intro j z
      have h1 : (⟨Finsupp.single j oneA, 0, 0⟩ : DoubleWreath A) ∈ H := by
        have heq : (dwShift A) ^ j * dwFlip1 oneA * (dwShift A) ^ (-j) =
            ⟨Finsupp.single j oneA, 0, 0⟩ := by
          rw [dwShift_zpow, dwShift_zpow, dw_mul_def, dw_mul_def]
          refine dw_ext ?_ ?_ (by simp [dwFlip1])
          · simp [dwFlip1, shiftFinsupp_single, shiftFinsupp_map_zero]
          · simp [dwFlip1, shiftFinsupp_map_zero]
        rw [← heq]
        exact H.mul_mem (H.mul_mem (H.zpow_mem ht j) ha1) (H.zpow_mem ht (-j))
      have hzpow : ∀ m : ℤ, (⟨Finsupp.single j oneA, 0, 0⟩ : DoubleWreath A) ^ m =
          ⟨Finsupp.single j (m • oneA), 0, 0⟩ := by
        have hnat : ∀ n : ℕ, (⟨Finsupp.single j oneA, 0, 0⟩ : DoubleWreath A) ^ n =
            ⟨Finsupp.single j ((n : ℤ) • oneA), 0, 0⟩ := by
          intro n
          induction n with
          | zero =>
            rw [pow_zero, dw_one_def]
            exact dw_ext (by simp) rfl rfl
          | succ n ih =>
            rw [pow_succ, ih, dw_mul_def]
            refine dw_ext ?_ ?_ (by simp)
            · simp [shiftFinsupp_zero, add_smul, Finsupp.single_add]
            · simp [shiftFinsupp_map_zero]
        intro m
        cases m with
        | ofNat n => simpa using hnat n
        | negSucc n =>
          rw [zpow_negSucc, hnat (n + 1), dw_inv_def]
          refine dw_ext ?_ ?_ (by simp)
          · change -(shiftFinsupp (-0) (Finsupp.single j (((n + 1 : ℕ) : ℤ) • oneA))) =
              Finsupp.single j (Int.negSucc n • oneA)
            rw [neg_zero, shiftFinsupp_zero, ← Finsupp.single_neg, ← neg_smul]
            rfl
          · simp [shiftFinsupp_map_zero]
      rw [← hzpow z]
      exact H.zpow_mem h1 z
    have hsingle2_zsmul : ∀ (j z : ℤ), (⟨0, Finsupp.single j (z • oneA),
      0⟩ : DoubleWreath A) ∈ H := by
      intro j z
      have h1 : (⟨0, Finsupp.single j oneA, 0⟩ : DoubleWreath A) ∈ H := by
        have heq : (dwShift A) ^ j * dwFlip2 oneA * (dwShift A) ^ (-j) =
            ⟨0, Finsupp.single j oneA, 0⟩ := by
          rw [dwShift_zpow, dwShift_zpow, dw_mul_def, dw_mul_def]
          refine dw_ext ?_ ?_ (by simp [dwFlip2])
          · simp [dwFlip2, shiftFinsupp_map_zero]
          · simp [dwFlip2, shiftFinsupp_single, shiftFinsupp_map_zero]
        rw [← heq]
        exact H.mul_mem (H.mul_mem (H.zpow_mem ht j) ha2) (H.zpow_mem ht (-j))
      have hzpow : ∀ m : ℤ, (⟨0, Finsupp.single j oneA, 0⟩ : DoubleWreath A) ^ m =
          ⟨0, Finsupp.single j (m • oneA), 0⟩ := by
        have hnat : ∀ n : ℕ, (⟨0, Finsupp.single j oneA, 0⟩ : DoubleWreath A) ^ n =
            ⟨0, Finsupp.single j ((n : ℤ) • oneA), 0⟩ := by
          intro n
          induction n with
          | zero =>
            rw [pow_zero, dw_one_def]
            exact dw_ext rfl (by simp) rfl
          | succ n ih =>
            rw [pow_succ, ih, dw_mul_def]
            refine dw_ext ?_ ?_ (by simp)
            · simp [shiftFinsupp_map_zero]
            · simp [shiftFinsupp_zero, add_smul, Finsupp.single_add]
        intro m
        cases m with
        | ofNat n => simpa using hnat n
        | negSucc n =>
          rw [zpow_negSucc, hnat (n + 1), dw_inv_def]
          refine dw_ext ?_ ?_ (by simp)
          · simp [shiftFinsupp_map_zero]
          · change -(shiftFinsupp (-0) (Finsupp.single j (((n + 1 : ℕ) : ℤ) • oneA))) =
              Finsupp.single j (Int.negSucc n • oneA)
            rw [neg_zero, shiftFinsupp_zero, ← Finsupp.single_neg, ← neg_smul]
            rfl
      rw [← hzpow z]
      exact H.zpow_mem h1 z
    have hconf1 : ∀ f : ℤ →₀ A, (⟨f, 0, 0⟩ : DoubleWreath A) ∈ H := fun f => by
      refine Finsupp.induction f (by rw [← dw_one_def A]; exact H.one_mem) fun j a g _ _ hg => ?_
      obtain ⟨z, rfl⟩ := hgen a
      have heq : (⟨Finsupp.single j (z • oneA), 0, 0⟩ : DoubleWreath A) * ⟨g, 0, 0⟩ =
          ⟨Finsupp.single j (z • oneA) + g, 0, 0⟩ := by
        rw [dw_mul_def]
        exact dw_ext (by simp [shiftFinsupp_zero]) (by simp [shiftFinsupp_map_zero]) (by simp)
      rw [← heq]
      exact H.mul_mem (hsingle1_zsmul j z) hg
    have hconf2 : ∀ f : ℤ →₀ A, (⟨0, f, 0⟩ : DoubleWreath A) ∈ H := fun f => by
      refine Finsupp.induction f (by rw [← dw_one_def A]; exact H.one_mem) fun j a g _ _ hg => ?_
      obtain ⟨z, rfl⟩ := hgen a
      have heq : (⟨0, Finsupp.single j (z • oneA), 0⟩ : DoubleWreath A) * ⟨0, g, 0⟩ =
          ⟨0, Finsupp.single j (z • oneA) + g, 0⟩ := by
        rw [dw_mul_def]
        exact dw_ext (by simp [shiftFinsupp_map_zero]) (by simp [shiftFinsupp_zero]) (by simp)
      rw [← heq]
      exact H.mul_mem (hsingle2_zsmul j z) hg
    have hdecomp : (⟨x.lamp1, 0, 0⟩ : DoubleWreath A) * ⟨0, x.lamp2,
      0⟩ * (dwShift A) ^ x.pos = x := by
      rw [dwShift_zpow, dw_mul_def, dw_mul_def]
      exact dw_ext (by simp [shiftFinsupp_map_zero])
        (by simp [shiftFinsupp_zero, shiftFinsupp_map_zero]) (by simp)
    rw [← hdecomp]
    exact H.mul_mem (H.mul_mem (hconf1 x.lamp1) (hconf2 x.lamp2)) (H.zpow_mem ht x.pos)

private lemma torsionFreeDoubleWreath_torsionFree (g : TorsionFreeDoubleWreath) (n : ℕ)
    (hn : 0 < n) (hgn : g ^ n = 1) : g = 1 := by
  have hpos_pow : ∀ k : ℕ, (g ^ k).pos = (k : ℤ) * g.pos := by
    intro k
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [pow_succ, dw_mul_def, ih]
      push_cast
      ring
  have hgpos : g.pos = 0 := by
    have h1 : (n : ℤ) * g.pos = 0 := by
      rw [← hpos_pow n, hgn]
      rfl
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hn.ne')
  have hlamp_pow : ∀ k : ℕ, (g ^ k).lamp1 = k • g.lamp1 ∧ (g ^ k).lamp2 = k • g.lamp2 := by
    intro k
    induction k with
    | zero => exact ⟨by simp; rfl, by simp; rfl⟩
    | succ k ih =>
      rw [pow_succ, dw_mul_def]
      dsimp only
      rw [ih.1, ih.2, hpos_pow k, hgpos, mul_zero, shiftFinsupp_zero, shiftFinsupp_zero,
        succ_nsmul, succ_nsmul]
      exact ⟨rfl, rfl⟩
  have hl1 : g.lamp1 = 0 := by
    ext j
    have h1 : (n • g.lamp1) j = 0 := by
      rw [← (hlamp_pow n).1, hgn]
      rfl
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] at h1 ⊢
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hn.ne')
  have hl2 : g.lamp2 = 0 := by
    ext j
    have h1 : (n • g.lamp2) j = 0 := by
      rw [← (hlamp_pow n).2, hgn]
      rfl
    simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] at h1 ⊢
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hn.ne')
  exact dw_ext hl1 hl2 hgpos

private lemma mapMod3_apply {A : Type} [AddCommGroup A] (π : A →+ ZMod 3) (f : ℤ →₀ A) (j : ℤ) :
    mapMod3 π f j = π (f j) :=
  rfl

private lemma mapMod3_add {A : Type} [AddCommGroup A] (π : A →+ ZMod 3) (f g : ℤ →₀ A) :
    mapMod3 π (f + g) = mapMod3 π f + mapMod3 π g := by
  ext j
  simp [mapMod3_apply]

private lemma mapMod3_zero {A : Type} [AddCommGroup A] (π : A →+ ZMod 3) :
    mapMod3 π (0 : ℤ →₀ A) = 0 := by
  ext j
  simp [mapMod3_apply]

private lemma mapMod3_neg {A : Type} [AddCommGroup A] (π : A →+ ZMod 3) (f : ℤ →₀ A) :
    mapMod3 π (-f) = -mapMod3 π f := by
  ext j
  simp [mapMod3_apply]

private lemma mapMod3_shift {A : Type} [AddCommGroup A] (π : A →+ ZMod 3) (k : ℤ) (f : ℤ →₀ A) :
    mapMod3 π (shiftFinsupp k f) = shiftFinsupp k (mapMod3 π f) := by
  ext j
  simp [mapMod3_apply, shiftFinsupp_apply]

private lemma mapMod3_single {A : Type} [AddCommGroup A] (π : A →+ ZMod 3) (j : ℤ) (a : A) :
    mapMod3 π (Finsupp.single j a) = Finsupp.single j (π a) := by
  ext i
  by_cases h : i = j
  · subst h; simp [mapMod3_apply]
  · simp [mapMod3_apply, Finsupp.single_eq_of_ne h]

private noncomputable def dwProjLamp {A : Type} [AddCommGroup A] (π : A →+ ZMod 3) :
    DoubleWreath A →* Lamplighter where
  toFun x := ⟨mapMod3 π x.lamp1, x.pos⟩
  map_one' := lamplighter_ext (mapMod3_zero π) rfl
  map_mul' x y := lamplighter_ext
    (by
      change mapMod3 π (x.lamp1 + shiftFinsupp x.pos y.lamp1) =
        mapMod3 π x.lamp1 + shiftFinsupp x.pos (mapMod3 π y.lamp1)
      rw [mapMod3_add, mapMod3_shift])
    rfl

private noncomputable def dwQInt {A : Type} [AddCommGroup A] (π : A →+ ZMod 3)
    (x : DoubleWreath A) : ℤ :=
  driftFoldAt (mapMod3 π x.lamp1) 0 + driftFoldAt (mapMod3 π x.lamp2) x.pos

private noncomputable def dwQ1 {A : Type} [AddCommGroup A] (π : A →+ ZMod 3)
    (x : DoubleWreath A) : ℝ :=
  (driftFoldAt (mapMod3 π x.lamp1) 0 : ℝ)

private noncomputable def dwQ2 {A : Type} [AddCommGroup A] (π : A →+ ZMod 3)
    (x : DoubleWreath A) : ℝ :=
  (driftFoldAt (mapMod3 π x.lamp2) x.pos : ℝ)

private lemma dwQuotient_eq_add {A : Type} [AddCommGroup A] (π : A →+ ZMod 3)
    (x : DoubleWreath A) : dwQuotient π x = dwQ1 π x + dwQ2 π x := by
  simp [dwQuotient, dwQ1, dwQ2]

private lemma dwQ1_eq_comp {A : Type} [AddCommGroup A] (π : A →+ ZMod 3) (x : DoubleWreath A) :
    dwQ1 π x = lampQuotient (dwProjLamp π x) :=
  rfl

private lemma dw_step_bounds {A : Type} [AddCommGroup A] {oneA : A} {π : A →+ ZMod 3}
    (hgen : ∀ a : A, ∃ z : ℤ, z • oneA = a) (hπ1 : π oneA = 1) :
    (∀ s ∈ dwGenSet oneA, ∀ x : DoubleWreath A, |dwQuotient π (s * x) - dwQuotient π x| ≤ 2) ∧
    (∀ s ∈ dwGenSet oneA, ∀ x : DoubleWreath A, |dwQuotient π (x * s) - dwQuotient π x| ≤ 2) ∧
    (∀ s ∈ dwGenSet oneA, ∀ x : DoubleWreath A, |dwQ1 π (s * x) - dwQ1 π x| ≤ 1) ∧
    (∀ s ∈ dwGenSet oneA, ∀ x : DoubleWreath A, |dwQ2 π (s * x) - dwQ2 π x| ≤ 2) ∧
    IsCoarseQuotient (rightWordDist (dwGenSet oneA)) (dwQuotient π) ∧
    IsCoarseQuotient (leftWordDist (dwGenSet oneA)) (dwQuotient π) := by
  have hS : IsSymmGenSet (dwGenSet oneA) := dwGenSet_isSymmGenSet hgen
  have hq1_left : ∀ (a : A) (x : DoubleWreath A), dwQ1 π (dwFlip1 a * x) = dwQ1 π x := by
    intro a x
    simp only [dwQ1, dw_mul_def, dwFlip1, shiftFinsupp_zero, zero_add]
    congr 1
    refine driftFoldAt_congr fun j hj => ?_
    rw [mapMod3_add, mapMod3_single, Finsupp.add_apply,
      Finsupp.single_eq_of_ne (by omega), zero_add]
  have hq2_flip1 : ∀ (a : A) (x : DoubleWreath A), dwQ2 π (dwFlip1 a * x) = dwQ2 π x := by
    intro a x
    simp [dwQ2, dw_mul_def, dwFlip1, shiftFinsupp_zero]
  have hq1_flip2 : ∀ (a : A) (x : DoubleWreath A), dwQ1 π (dwFlip2 a * x) = dwQ1 π x := by
    intro a x
    simp [dwQ1, dw_mul_def, dwFlip2, shiftFinsupp_zero]
  have hq2_flip2 : ∀ (a : A) (x : DoubleWreath A),
      |dwQ2 π (dwFlip2 a * x) - dwQ2 π x| ≤ 2 := by
    intro a x
    simp only [dwQ2, dw_mul_def, dwFlip2, shiftFinsupp_zero, zero_add]
    exact_mod_cast driftFoldAt_single_change_le 0 x.pos fun j hj => by
      rw [mapMod3_add, mapMod3_single, Finsupp.add_apply, Finsupp.single_eq_of_ne hj, zero_add]
  have hq2_t : ∀ (k : ℤ) (x : DoubleWreath A),
      dwQ2 π ((dwShift A) ^ k * x) = dwQ2 π x := by
    intro k x
    simp only [dwQ2, dwShift_zpow, dw_mul_def, zero_add, mapMod3_shift]
    rw [add_comm k x.pos, driftFoldAt_shift]
  have hq1_tinv : ∀ x : DoubleWreath A,
      driftFoldAt (mapMod3 π ((dwShift A)⁻¹ * x).lamp1) 0 =
        driftStep (driftFoldAt (mapMod3 π x.lamp1) 0) (π (x.lamp1 0)) := by
    intro x
    have hinv : (dwShift A)⁻¹ = (dwShift A) ^ (-1 : ℤ) := (zpow_neg_one _).symm
    rw [hinv, dwShift_zpow, dw_mul_def]
    dsimp only
    rw [zero_add, mapMod3_shift]
    have h0 : (0 : ℤ) = 1 + (-1) := by omega
    conv_lhs => rw [h0]
    rw [driftFoldAt_shift, show (1 : ℤ) = 0 + 1 from rfl, driftFoldAt_succ, mapMod3_apply]
  have hq1_t : ∀ x : DoubleWreath A, |dwQ1 π (dwShift A * x) - dwQ1 π x| ≤ 1 := by
    intro x
    have h1 := hq1_tinv (dwShift A * x)
    rw [inv_mul_cancel_left] at h1
    simp only [dwQ1]
    rw [abs_sub_comm]
    exact_mod_cast (h1 ▸ driftStep_step_bound _ _)
  have hstep1 : ∀ s ∈ dwGenSet oneA, ∀ x : DoubleWreath A, |dwQ1 π (s * x) - dwQ1 π x| ≤ 1 := by
    intro s hs x
    simp only [dwGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hq1_left]; norm_num
    · rw [dwFlip1_inv, hq1_left]; norm_num
    · rw [hq1_flip2]; norm_num
    · rw [dwFlip2_inv, hq1_flip2]; norm_num
    · exact hq1_t x
    · simp only [dwQ1, hq1_tinv]
      exact_mod_cast driftStep_step_bound _ _
  have hstep2 : ∀ s ∈ dwGenSet oneA, ∀ x : DoubleWreath A, |dwQ2 π (s * x) - dwQ2 π x| ≤ 2 := by
    intro s hs x
    simp only [dwGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hq2_flip1]; norm_num
    · rw [dwFlip1_inv, hq2_flip1]; norm_num
    · exact hq2_flip2 oneA x
    · rw [dwFlip2_inv]; exact hq2_flip2 (-oneA) x
    · have h := hq2_t 1 x; rw [zpow_one] at h; rw [h]; norm_num
    · have h := hq2_t (-1) x; rw [zpow_neg_one] at h; rw [h]; norm_num
  have hstepR : ∀ s ∈ dwGenSet oneA, ∀ x : DoubleWreath A,
      |dwQuotient π (s * x) - dwQuotient π x| ≤ 2 := by
    intro s hs x
    simp only [dwGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rw [dwQuotient_eq_add, dwQuotient_eq_add]
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hq1_left, hq2_flip1]; norm_num
    · rw [dwFlip1_inv, hq1_left, hq2_flip1]; norm_num
    · rw [hq1_flip2, add_sub_add_left_eq_sub]; exact hq2_flip2 oneA x
    · rw [dwFlip2_inv, hq1_flip2, add_sub_add_left_eq_sub]; exact hq2_flip2 (-oneA) x
    · have h2 := hq2_t 1 x; rw [zpow_one] at h2; rw [h2, add_sub_add_right_eq_sub]
      linarith [hq1_t x]
    · have h2 := hq2_t (-1) x; rw [zpow_neg_one] at h2; rw [h2, add_sub_add_right_eq_sub]
      have h1 : |dwQ1 π ((dwShift A)⁻¹ * x) - dwQ1 π x| ≤ 1 := hstep1 _ (by simp [dwGenSet]) x
      linarith
  have hq2_rshift : ∀ x : DoubleWreath A,
      driftFoldAt (mapMod3 π (x * dwShift A).lamp2) (x * dwShift A).pos =
        driftStep (driftFoldAt (mapMod3 π x.lamp2) x.pos) (π (x.lamp2 x.pos)) := by
    intro x
    simp only [dw_mul_def, dwShift, shiftFinsupp_map_zero, add_zero]
    rw [driftFoldAt_succ, mapMod3_apply]
  have hstepL : ∀ s ∈ dwGenSet oneA, ∀ x : DoubleWreath A,
      |dwQuotient π (x * s) - dwQuotient π x| ≤ 2 := by
    intro s hs x
    simp only [dwGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rw [dwQuotient_eq_add, dwQuotient_eq_add]
    have hr1 : ∀ a : A, |dwQ1 π (x * dwFlip1 a) - dwQ1 π x| ≤ 2 ∧
        dwQ2 π (x * dwFlip1 a) = dwQ2 π x := fun a => by
      refine ⟨?_, by simp [dwQ2, dw_mul_def, dwFlip1, shiftFinsupp_map_zero]⟩
      simp only [dwQ1, dw_mul_def, dwFlip1, shiftFinsupp_single, zero_add]
      exact_mod_cast driftFoldAt_single_change_le x.pos 0 fun j hj => by
        rw [mapMod3_add, mapMod3_single, Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero]
    have hr2 : ∀ a : A, dwQ1 π (x * dwFlip2 a) = dwQ1 π x ∧
        dwQ2 π (x * dwFlip2 a) = dwQ2 π x := fun a => by
      refine ⟨by simp [dwQ1, dw_mul_def, dwFlip2, shiftFinsupp_map_zero], ?_⟩
      simp only [dwQ2, dw_mul_def, dwFlip2, shiftFinsupp_single, zero_add, add_zero]
      congr 1
      refine driftFoldAt_congr fun j hj => ?_
      rw [mapMod3_add, mapMod3_single, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (by omega), add_zero]
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(hr1 oneA).2, add_sub_add_right_eq_sub]; exact (hr1 oneA).1
    · rw [dwFlip1_inv, (hr1 (-oneA)).2, add_sub_add_right_eq_sub]; exact (hr1 (-oneA)).1
    · rw [(hr2 oneA).1, (hr2 oneA).2]; norm_num
    · rw [dwFlip2_inv, (hr2 (-oneA)).1, (hr2 (-oneA)).2]; norm_num
    · have h1 : dwQ1 π (x * dwShift A) = dwQ1 π x := by
        simp [dwQ1, dw_mul_def, dwShift, shiftFinsupp_map_zero]
      rw [h1, add_sub_add_left_eq_sub]
      have h2 : |dwQ2 π (x * dwShift A) - dwQ2 π x| ≤ 1 := by
        simp only [dwQ2, hq2_rshift]
        exact_mod_cast driftStep_step_bound _ _
      linarith
    · have h1 : dwQ1 π (x * (dwShift A)⁻¹) = dwQ1 π x := by
        have hinv : (dwShift A)⁻¹ = ⟨0, 0, -1⟩ := by
          rw [← zpow_neg_one, dwShift_zpow]
        simp [dwQ1, hinv, dw_mul_def, shiftFinsupp_map_zero]
      rw [h1, add_sub_add_left_eq_sub, abs_sub_comm]
      have h2 := hq2_rshift (x * (dwShift A)⁻¹)
      rw [inv_mul_cancel_right] at h2
      have h3 : |dwQ2 π x - dwQ2 π (x * (dwShift A)⁻¹)| ≤ 1 := by
        simp only [dwQ2]
        exact_mod_cast (h2 ▸ driftStep_step_bound _ _)
      linarith
  have hchooseA : ∀ d : ZMod 3, ∃ c : A,
      (c = 0 ∨ c = oneA ∨ c = -oneA) ∧ π c = d := by
    intro d
    rcases zmod3_cases d with rfl | rfl | rfl
    · exact ⟨0, Or.inl rfl, π.map_zero⟩
    · exact ⟨oneA, Or.inr (Or.inl rfl), hπ1⟩
    · refine ⟨-oneA, Or.inr (Or.inr rfl), ?_⟩
      rw [map_neg, hπ1]
      rfl
  have hunitR : ∀ (b_tar : ZMod 3) (x : DoubleWreath A),
      ∃ y : DoubleWreath A, rightWordDist (dwGenSet oneA) x y ≤ 2 ∧
        dwQInt π y = driftStep (driftFoldAt (mapMod3 π x.lamp1) 0) b_tar +
          driftFoldAt (mapMod3 π x.lamp2) x.pos := by
    intro b_tar x
    obtain ⟨c, hc, hπc⟩ := hchooseA (b_tar - π (x.lamp1 0))
    let w : DoubleWreath A := dwFlip1 c
    have hw_len : wordLength (dwGenSet oneA) w ≤ 1 := by
      rcases hc with rfl | rfl | rfl
      · have hw1 : w = 1 := by rw [dw_one_def]; exact dw_ext (by simp [w, dwFlip1]) rfl rfl
        rw [hw1, wordLength_one]; omega
      · exact wordLength_le_one_of_mem (by simp [w, dwGenSet])
      · have hwi : w = (dwFlip1 oneA)⁻¹ := (dwFlip1_inv oneA).symm
        rw [hwi]; exact wordLength_le_one_of_mem (by simp [dwGenSet])
    refine ⟨(dwShift A)⁻¹ * (w * x), ?_, ?_⟩
    · simp only [rightWordDist]
      have heq : (dwShift A)⁻¹ * (w * x) * x⁻¹ = (dwShift A)⁻¹ * w := by group
      rw [heq]
      have ht_len : wordLength (dwGenSet oneA) (dwShift A)⁻¹ ≤ 1 :=
        wordLength_le_one_of_mem (by simp [dwGenSet])
      exact_mod_cast (wordLength_mul_le hS _ _).trans (Nat.add_le_add ht_len hw_len)
    · simp only [dwQInt]
      rw [hq1_tinv (w * x)]
      have hq1w : driftFoldAt (mapMod3 π (w * x).lamp1) 0 =
          driftFoldAt (mapMod3 π x.lamp1) 0 := Int.cast_injective (α := ℝ) (hq1_left c x)
      have h0w : π ((w * x).lamp1 0) = b_tar := by
        simp only [w, dw_mul_def, dwFlip1, shiftFinsupp_zero, Finsupp.add_apply,
          Finsupp.single_eq_same, map_add, hπc]
        ring
      have hq2w : driftFoldAt (mapMod3 π ((dwShift A)⁻¹ * (w * x)).lamp2)
          ((dwShift A)⁻¹ * (w * x)).pos = driftFoldAt (mapMod3 π x.lamp2) x.pos := by
        have h2 := hq2_t (-1) (w * x)
        rw [zpow_neg_one, hq2_flip1] at h2
        exact Int.cast_injective (α := ℝ) h2
      rw [hq1w, h0w, hq2w]
  have hunitL : ∀ (b_tar : ZMod 3) (x : DoubleWreath A),
      ∃ y : DoubleWreath A, leftWordDist (dwGenSet oneA) x y ≤ 2 ∧
        dwQInt π y = driftFoldAt (mapMod3 π x.lamp1) 0 +
          driftStep (driftFoldAt (mapMod3 π x.lamp2) x.pos) b_tar := by
    intro b_tar x
    obtain ⟨c, hc, hπc⟩ := hchooseA (b_tar - π (x.lamp2 x.pos))
    let w : DoubleWreath A := dwFlip2 c
    have hw_len : wordLength (dwGenSet oneA) w ≤ 1 := by
      rcases hc with rfl | rfl | rfl
      · have hw1 : w = 1 := by rw [dw_one_def]; exact dw_ext rfl (by simp [w, dwFlip2]) rfl
        rw [hw1, wordLength_one]; omega
      · exact wordLength_le_one_of_mem (by simp [w, dwGenSet])
      · have hwi : w = (dwFlip2 oneA)⁻¹ := (dwFlip2_inv oneA).symm
        rw [hwi]; exact wordLength_le_one_of_mem (by simp [dwGenSet])
    refine ⟨x * w * dwShift A, ?_, ?_⟩
    · simp only [leftWordDist]
      have heq : x⁻¹ * (x * w * dwShift A) = w * dwShift A := by group
      rw [heq]
      have ht_len : wordLength (dwGenSet oneA) (dwShift A) ≤ 1 :=
        wordLength_le_one_of_mem (by simp [dwGenSet])
      exact_mod_cast (wordLength_mul_le hS _ _).trans (Nat.add_le_add hw_len ht_len)
    · simp only [dwQInt]
      rw [hq2_rshift (x * w)]
      have hq1w : driftFoldAt (mapMod3 π (x * w * dwShift A).lamp1) 0 =
          driftFoldAt (mapMod3 π x.lamp1) 0 := by
        simp [w, dw_mul_def, dwFlip2, dwShift, shiftFinsupp_map_zero]
      have hq2w : driftFoldAt (mapMod3 π (x * w).lamp2) (x * w).pos =
          driftFoldAt (mapMod3 π x.lamp2) x.pos := by
        simp only [w, dw_mul_def, dwFlip2, shiftFinsupp_single, zero_add, add_zero]
        refine driftFoldAt_congr fun j hj => ?_
        rw [mapMod3_add, mapMod3_single, Finsupp.add_apply,
          Finsupp.single_eq_of_ne (by omega), add_zero]
      have hkw : π ((x * w).lamp2 (x * w).pos) = b_tar := by
        simp only [w, dw_mul_def, dwFlip2, shiftFinsupp_single, zero_add, add_zero,
          Finsupp.add_apply, Finsupp.single_eq_same, map_add, hπc]
        ring
      rw [hq1w, hq2w, hkw]
  have hcqR : IsCoarseQuotient (rightWordDist (dwGenSet oneA)) (dwQuotient π) := by
    have h := isCoarseQuotient_of_unit_steps (rightWordDist_self _)
      (rightWordDist_triangle hS) (q := dwQInt π) (L := 2) (c := 2) (by norm_num) (by norm_num)
      (fun x y => by
        have h0 := abs_sub_le_mul_wordLength_right hS hstepR (y * x⁻¹) x
        have heq : y * x⁻¹ * x = y := by group
        rw [heq] at h0
        simpa [dwQInt, dwQuotient, rightWordDist] using h0)
      (fun x => by
        obtain ⟨y, hd, hy⟩ := hunitR 1 x
        exact ⟨y, hd, by rw [hy, driftStep_one]; simp [dwQInt]; ring⟩)
      (fun x => by
        obtain ⟨y, hd, hy⟩ := hunitR 2 x
        exact ⟨y, hd, by rw [hy, driftStep_two]; simp [dwQInt]; ring⟩)
    have hfn : (fun x : DoubleWreath A => ((dwQInt π x : ℤ) : ℝ)) = dwQuotient π := rfl
    rwa [hfn] at h
  have hcqL : IsCoarseQuotient (leftWordDist (dwGenSet oneA)) (dwQuotient π) := by
    have h := isCoarseQuotient_of_unit_steps (leftWordDist_self _)
      (leftWordDist_triangle hS) (q := dwQInt π) (L := 2) (c := 2) (by norm_num) (by norm_num)
      (fun x y => by
        have h0 := abs_sub_le_mul_wordLength_left hS hstepL (x⁻¹ * y) x
        have heq : x * (x⁻¹ * y) = y := by group
        rw [heq] at h0
        simpa [dwQInt, dwQuotient, leftWordDist] using h0)
      (fun x => by
        obtain ⟨y, hd, hy⟩ := hunitL 1 x
        exact ⟨y, hd, by rw [hy, driftStep_one]; simp [dwQInt]; ring⟩)
      (fun x => by
        obtain ⟨y, hd, hy⟩ := hunitL 2 x
        exact ⟨y, hd, by rw [hy, driftStep_two]; simp [dwQInt]; ring⟩)
    have hfn : (fun x : DoubleWreath A => ((dwQInt π x : ℤ) : ℝ)) = dwQuotient π := rfl
    rwa [hfn] at h
  exact ⟨hstepR, hstepL, hstep1, hstep2, hcqR, hcqL⟩

private lemma box_pi_avg_eq_zmod3 {A : Type} [AddCommGroup A]
    (π : A →+ ZMod 3) {B : Finset A} {m : ℕ} (hm : 0 < m) (hcard : B.card = 3 * m)
    (hfiber : ∀ b : ZMod 3, ((B.filter fun a => π a = b).card) = m)
    (L : ℕ) (Φ : (Fin L → ZMod 3) → ℝ) :
    (((B.card : ℝ) ^ L)⁻¹) *
      ∑ u ∈ Fintype.piFinset (fun _ : Fin L => B), Φ (fun i => π (u i)) =
      (((3 : ℝ) ^ L)⁻¹) * ∑ w : Fin L → ZMod 3, Φ w := by
  have hsum : ∑ u ∈ Fintype.piFinset (fun _ : Fin L => B), Φ (fun i => π (u i)) =
      ((m : ℝ) ^ L) * ∑ w : Fin L → ZMod 3, Φ w := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun u : Fin L → A => fun i => π (u i)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hfeq : ((Fintype.piFinset fun _ : Fin L => B).filter
        fun u : Fin L → A => (fun i => π (u i)) = w) =
        Fintype.piFinset fun i : Fin L => B.filter fun a => π a = w i := by
      ext u
      simp [Fintype.mem_piFinset, funext_iff, forall_and]
    have hfc : ((Fintype.piFinset fun i : Fin L => B.filter fun a => π a = w i).card : ℝ) =
        (m : ℝ) ^ L := by
      simp [Fintype.card_piFinset, hfiber]
    rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.1 hu).2]),
      Finset.sum_const, hfeq, nsmul_eq_mul, hfc]
  have hmne : ((m : ℝ) ^ L) ≠ 0 := pow_ne_zero L (Nat.cast_ne_zero.2 hm.ne')
  have hcast3 : ((3 * m : ℕ) : ℝ) ^ L = (3 : ℝ) ^ L * (m : ℝ) ^ L := by push_cast; rw [mul_pow]
  rw [hsum, hcard, hcast3, mul_inv, ← mul_assoc,
    mul_assoc (((3 : ℝ) ^ L)⁻¹), inv_mul_cancel₀ hmne, mul_one]

private noncomputable def dwConfig {A : Type} [AddCommGroup A] (k : ℤ) (N : ℕ)
    (u : Fin (2 * N + 1) → A) : ℤ →₀ A :=
  ∑ i : Fin (2 * N + 1), Finsupp.single (k - (N : ℤ) + (i.1 : ℤ)) (u i)

private lemma dwConfig_apply_idx {A : Type} [AddCommGroup A] (k : ℤ) (N : ℕ)
    (u : Fin (2 * N + 1) → A) (i : Fin (2 * N + 1)) :
    dwConfig k N u (k - (N : ℤ) + (i.1 : ℤ)) = u i := by
  simp only [dwConfig, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i
    (fun b _ hb => Finsupp.single_eq_of_ne fun heq => hb (Fin.ext (by omega)))
    (fun h => (h (Finset.mem_univ i)).elim), Finsupp.single_eq_same]

private lemma dwConfig_apply_outside {A : Type} [AddCommGroup A] (k : ℤ) (N : ℕ)
    (u : Fin (2 * N + 1) → A) {j : ℤ} (hj : j < k - (N : ℤ) ∨ k + (N : ℤ) < j) :
    dwConfig k N u j = 0 := by
  simp only [dwConfig, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by omega)

private noncomputable def dwFolner {A : Type} [AddCommGroup A] [DecidableEq A]
    (box : ℕ → Finset A) (N : ℕ) : Finset (DoubleWreath A) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).biUnion fun k =>
    let P := Fintype.piFinset fun _ : Fin (2 * N + 1) => box N
    (P ×ˢ P).image fun p => ⟨dwConfig k N p.1, dwConfig k N p.2, k⟩

private lemma mem_dwFolner_iff {A : Type} [AddCommGroup A] [DecidableEq A]
    (box : ℕ → Finset A) {N : ℕ} (h0 : (0 : A) ∈ box N) (x : DoubleWreath A) :
    x ∈ dwFolner box N ↔
      x.pos ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
      (∀ j : ℤ, x.lamp1 j ∈ box N) ∧
      (∀ j : ℤ, x.lamp2 j ∈ box N) ∧
      (∀ j : ℤ, j < x.pos - (N : ℤ) ∨ x.pos + (N : ℤ) < j →
        x.lamp1 j = 0 ∧ x.lamp2 j = 0) := by
  simp only [dwFolner, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨k, hk, ⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, rfl⟩
    have hmem : ∀ (u : Fin (2 * N + 1) → A), (∀ i, u i ∈ box N) →
        ∀ j : ℤ, dwConfig k N u j ∈ box N := fun u hu j => by
      by_cases hj : k - (N : ℤ) ≤ j ∧ j ≤ k + (N : ℤ)
      · let idx : Fin (2 * N + 1) := ⟨(j - (k - (N : ℤ))).toNat, by omega⟩
        have hidx : k - (N : ℤ) + (idx.1 : ℤ) = j := by simp only [idx]; omega
        rw [← hidx, dwConfig_apply_idx]
        exact hu idx
      · rw [dwConfig_apply_outside k N u (by omega)]
        exact h0
    exact ⟨hk, hmem u₁ hu₁, hmem u₂ hu₂, fun j hj =>
      ⟨dwConfig_apply_outside k N u₁ hj, dwConfig_apply_outside k N u₂ hj⟩⟩
  · rintro ⟨hk, hb1, hb2, hout⟩
    refine ⟨x.pos, hk,
      ⟨fun i => x.lamp1 (x.pos - (N : ℤ) + (i.1 : ℤ)),
       fun i => x.lamp2 (x.pos - (N : ℤ) + (i.1 : ℤ))⟩,
      ⟨fun i => hb1 _, fun i => hb2 _⟩, dw_ext ?_ ?_ rfl⟩
    · ext j
      by_cases hj : x.pos - (N : ℤ) ≤ j ∧ j ≤ x.pos + (N : ℤ)
      · let idx : Fin (2 * N + 1) := ⟨(j - (x.pos - (N : ℤ))).toNat, by omega⟩
        have hidx : x.pos - (N : ℤ) + (idx.1 : ℤ) = j := by simp only [idx]; omega
        rw [← hidx, dwConfig_apply_idx]
      · rw [dwConfig_apply_outside x.pos N _ (by omega), (hout j (by omega)).1]
    · ext j
      by_cases hj : x.pos - (N : ℤ) ≤ j ∧ j ≤ x.pos + (N : ℤ)
      · let idx : Fin (2 * N + 1) := ⟨(j - (x.pos - (N : ℤ))).toNat, by omega⟩
        have hidx : x.pos - (N : ℤ) + (idx.1 : ℤ) = j := by simp only [idx]; omega
        rw [← hidx, dwConfig_apply_idx]
      · rw [dwConfig_apply_outside x.pos N _ (by omega), (hout j (by omega)).2]

private lemma dwFolner_sum {A : Type} [AddCommGroup A] [DecidableEq A]
    (box : ℕ → Finset A) (N : ℕ) (g : DoubleWreath A → ℝ) :
    ∑ x ∈ dwFolner box N, g x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
          ∑ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
            g ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ := by
  simp only [dwFolner]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_image, Finset.sum_product]
    rintro ⟨u₁, u₂⟩ _ ⟨v₁, v₂⟩ _ h
    have h1 : dwConfig k N u₁ = dwConfig k N v₁ := congrArg DoubleWreath.lamp1 h
    have h2 : dwConfig k N u₂ = dwConfig k N v₂ := congrArg DoubleWreath.lamp2 h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa [dwConfig_apply_idx] using DFunLike.congr_fun h1 (k - (N : ℤ) + (i.1 : ℤ))
    · simpa [dwConfig_apply_idx] using DFunLike.congr_fun h2 (k - (N : ℤ) + (i.1 : ℤ))
  · intro k₁ _ k₂ _ hne s hs₁ hs₂ x hx
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 (hs₁ hx)
    obtain ⟨_, _, heq⟩ := Finset.mem_image.1 (hs₂ hx)
    exact (hne (congrArg DoubleWreath.pos heq).symm).elim

private lemma dwFolner_card {A : Type} [AddCommGroup A] [DecidableEq A]
    (box : ℕ → Finset A) (N : ℕ) :
    (dwFolner box N).card =
      (2 * N + 1) * ((box N).card ^ (2 * N + 1)) * ((box N).card ^ (2 * N + 1)) := by
  have h1 : ((dwFolner box N).card : ℝ) = ∑ _x ∈ dwFolner box N, (1 : ℝ) := by simp
  have hicc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  rw [dwFolner_sum] at h1
  simp only [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hicc, nsmul_eq_mul, mul_one] at h1
  have h2 : ((dwFolner box N).card : ℝ) =
      (((2 * N + 1) * ((box N).card ^ (2 * N + 1)) *
        ((box N).card ^ (2 * N + 1)) : ℕ) : ℝ) := by
    rw [h1]; push_cast; ring
  exact Nat.cast_injective h2

private lemma dw_inv_ratio_tendsto_zero (c : ℝ) :
    Filter.Tendsto (fun N : ℕ => c / (2 * (N : ℝ) + 1)) Filter.atTop (nhds 0) := by
  by_cases hc : c = 0
  · subst hc; simp
  · refine squeeze_zero_norm (a := fun N : ℕ => |c| * ((N : ℝ) + 1)⁻¹) (fun N => ?_) ?_
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1),
        div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      exact inv_anti₀ (by positivity) (by linarith)
    · simpa [mul_zero] using
        ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul |c|)

private lemma dw_folner_boundary_tendsto {A : Type} [AddCommGroup A] [DecidableEq A]
    {oneA : A} {box : ℕ → Finset A}
    (h0 : ∀ N : ℕ, (0 : A) ∈ box N)
    (hbdry_sub : Filter.Tendsto
      (fun N : ℕ => (((box N).filter fun a => a - oneA ∉ box N).card : ℝ) / ((box N).card : ℝ))
      Filter.atTop (nhds 0))
    (hbdry_add : Filter.Tendsto
      (fun N : ℕ => (((box N).filter fun a => a + oneA ∉ box N).card : ℝ) / ((box N).card : ℝ))
      Filter.atTop (nhds 0))
    (s : DoubleWreath A) (hs : s ∈ dwGenSet oneA) :
    Filter.Tendsto
      (fun N : ℕ => (((dwFolner box N).filter fun x => s⁻¹ * x ∉ dwFolner box N).card : ℝ) /
        ((dwFolner box N).card : ℝ))
      Filter.atTop (nhds 0) := by
  have hbpos : ∀ N : ℕ, 0 < (box N).card := fun N => Finset.card_pos.2 ⟨0, h0 N⟩
  have hpi_bad : ∀ (N : ℕ) (c : A) (idx : Fin (2 * N + 1)),
      (((Fintype.piFinset fun _ : Fin (2 * N + 1) => box N).filter
          fun u : Fin (2 * N + 1) → A => u idx + c ∉ box N).card : ℝ) ≤
        (((box N).filter fun a => a + c ∉ box N).card : ℝ) *
          ((box N).card : ℝ) ^ (2 * N) := by
    intro N c idx
    let bad := (box N).filter fun a => a + c ∉ box N
    have hsub : ((Fintype.piFinset fun _ : Fin (2 * N + 1) => box N).filter
        fun u : Fin (2 * N + 1) → A => u idx + c ∉ box N) ⊆
        Fintype.piFinset fun i : Fin (2 * N + 1) => if i = idx then bad else box N := by
      intro u hu
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hu
      rw [Fintype.mem_piFinset]
      intro i
      split_ifs with hi
      · subst hi; exact Finset.mem_filter.2 ⟨hu.1 i, hu.2⟩
      · exact hu.1 i
    have hcard_rhs : (Fintype.piFinset fun i : Fin (2 * N + 1) =>
        if i = idx then bad else box N).card = bad.card * (box N).card ^ (2 * N) := by
      rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx),
        if_pos rfl]
      congr 1
      have hcongr : ∏ x ∈ Finset.univ.erase idx,
          (if x = idx then bad else box N).card =
          ∏ _x ∈ Finset.univ.erase idx, (box N).card :=
        Finset.prod_congr rfl fun x hx => by rw [if_neg (Finset.ne_of_mem_erase hx)]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ idx),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard_rhs
  have hflip1_case : ∀ (c : A),
      Filter.Tendsto
        (fun N : ℕ => (((box N).filter fun a => a + c ∉ box N).card : ℝ) / ((box N).card : ℝ))
        Filter.atTop (nhds 0) →
      Filter.Tendsto
        (fun N : ℕ =>
          (((dwFolner box N).filter fun x => dwFlip1 c * x ∉ dwFolner box N).card : ℝ) /
            ((dwFolner box N).card : ℝ))
        Filter.atTop (nhds 0) := by
    intro c htc
    refine squeeze_zero (fun _ => by positivity) (fun N => ?_) htc
    have hle : (((dwFolner box N).filter fun x => dwFlip1 c * x ∉ dwFolner box N).card : ℝ) ≤
        ((2 * N + 1 : ℕ) : ℝ) *
          ((((box N).filter fun a => a + c ∉ box N).card : ℝ) * ((box N).card : ℝ) ^ (2 * N)) *
          ((box N).card : ℝ) ^ (2 * N + 1) := by
      have hcnt : (((dwFolner box N).filter fun x =>
          dwFlip1 c * x ∉ dwFolner box N).card : ℝ) =
          ∑ x ∈ dwFolner box N, (if dwFlip1 c * x ∉ dwFolner box N then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter]; simp
      rw [hcnt, dwFolner_sum]
      have hterm : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
            ∑ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
              (if dwFlip1 c * ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ ∉ dwFolner box N
               then (1 : ℝ) else 0) ≤
            ((((box N).filter fun a => a + c ∉ box N).card : ℝ) *
              ((box N).card : ℝ) ^ (2 * N)) * ((box N).card : ℝ) ^ (2 * N + 1) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        let idx : Fin (2 * N + 1) := ⟨(N - k).toNat, by omega⟩
        have hidx : k - (N : ℤ) + (idx.1 : ℤ) = 0 := by simp only [idx]; omega
        have himp : ∀ (u₁ u₂ : Fin (2 * N + 1) → A),
            u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N) →
            u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N) →
            dwFlip1 c * ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ ∉ dwFolner box N →
            u₁ idx + c ∉ box N := by
          intro u₁ u₂ hu₁ hu₂ hnot hin
          apply hnot
          have hxmem : (⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ : DoubleWreath A) ∈
              dwFolner box N := by
            rw [dwFolner, Finset.mem_biUnion]
            exact ⟨k, Finset.mem_Icc.2 hk, Finset.mem_image.2
              ⟨(u₁, u₂), Finset.mem_product.2 ⟨hu₁, hu₂⟩, rfl⟩⟩
          obtain ⟨hk', hb1, hb2, hout⟩ := (mem_dwFolner_iff box (h0 N) _).1 hxmem
          rw [mem_dwFolner_iff box (h0 N)]
          simp only [dw_mul_def, dwFlip1, shiftFinsupp_zero, zero_add]
          refine ⟨hk', fun j => ?_, hb2, fun j hj => ⟨?_, (hout j hj).2⟩⟩
          · by_cases hj0 : j = 0
            · subst hj0
              rw [Finsupp.add_apply, Finsupp.single_eq_same, ← hidx, dwConfig_apply_idx, add_comm]
              exact hin
            · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj0, zero_add]
              exact hb1 j
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega), zero_add]
            exact (hout j hj).1
        calc
          ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
              ∑ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                (if dwFlip1 c * ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ ∉ dwFolner box N
                 then (1 : ℝ) else 0)
              ≤ ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                  ∑ _u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                    (if u₁ idx + c ∉ box N then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun u₁ hu₁ => Finset.sum_le_sum fun u₂ hu₂ => by
                  by_cases h : dwFlip1 c * ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ ∉ dwFolner box N
                  · rw [if_pos h, if_pos (himp u₁ u₂ hu₁ hu₂ h)]
                  · rw [if_neg h]; split_ifs <;> norm_num
          _ = (((Fintype.piFinset fun _ : Fin (2 * N + 1) => box N).filter
                fun u : Fin (2 * N + 1) → A => u idx + c ∉ box N).card : ℝ) *
              ((box N).card : ℝ) ^ (2 * N + 1) := by
                have hinner_c : ∀ u₁ : Fin (2 * N + 1) → A,
                    ∑ _u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                      (if u₁ idx + c ∉ box N then (1 : ℝ) else 0) =
                    (if u₁ idx + c ∉ box N then (1 : ℝ) else 0) *
                      ((box N).card : ℝ) ^ (2 * N + 1) := fun u₁ => by
                  simp [Fintype.card_piFinset, mul_comm]
                rw [Finset.sum_congr rfl fun u₁ _ => hinner_c u₁, ← Finset.sum_mul,
                  ← Finset.sum_filter]
                simp
          _ ≤ ((((box N).filter fun a => a + c ∉ box N).card : ℝ) *
                ((box N).card : ℝ) ^ (2 * N)) * ((box N).card : ℝ) ^ (2 * N + 1) :=
                mul_le_mul_of_nonneg_right (hpi_bad N c idx) (by positivity)
      have hicc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
        rw [Int.card_Icc]; omega
      calc
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), _
            ≤ ∑ _k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                ((((box N).filter fun a => a + c ∉ box N).card : ℝ) *
                  ((box N).card : ℝ) ^ (2 * N)) * ((box N).card : ℝ) ^ (2 * N + 1) :=
              Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_const, hicc, nsmul_eq_mul]; ring
    have hB : (0 : ℝ) < ((box N).card : ℝ) := Nat.cast_pos.2 (hbpos N)
    have hFpos : (0 : ℝ) < ((dwFolner box N).card : ℝ) := by
      rw [dwFolner_card]; push_cast; positivity
    refine (div_le_div_of_nonneg_right hle hFpos.le).trans_eq ?_
    rw [dwFolner_card]
    push_cast
    have hpow : ((box N).card : ℝ) ^ (2 * N + 1) =
        ((box N).card : ℝ) ^ (2 * N) * ((box N).card : ℝ) := pow_succ _ _
    field_simp [hB.ne']
    rw [hpow]
    ring
  have hflip2_case : ∀ (c : A),
      Filter.Tendsto
        (fun N : ℕ => (((box N).filter fun a => a + c ∉ box N).card : ℝ) / ((box N).card : ℝ))
        Filter.atTop (nhds 0) →
      Filter.Tendsto
        (fun N : ℕ =>
          (((dwFolner box N).filter fun x => dwFlip2 c * x ∉ dwFolner box N).card : ℝ) /
            ((dwFolner box N).card : ℝ))
        Filter.atTop (nhds 0) := by
    intro c htc
    let swap : DoubleWreath A → DoubleWreath A := fun x => ⟨x.lamp2, x.lamp1, x.pos⟩
    have hswap_mem : ∀ (N : ℕ) (x : DoubleWreath A),
        swap x ∈ dwFolner box N ↔ x ∈ dwFolner box N := fun N x => by
      simp only [mem_dwFolner_iff box (h0 N), swap]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, fun j hj => (h4 j hj).symm⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, fun j hj => (h4 j hj).symm⟩⟩
    have hswap_mul : ∀ x : DoubleWreath A, swap (dwFlip2 c * x) = dwFlip1 c * swap x := fun x => by
      simp [swap, dw_mul_def, dwFlip1, dwFlip2]
    have hcard_eq : ∀ N : ℕ,
        ((dwFolner box N).filter fun x => dwFlip2 c * x ∉ dwFolner box N).card =
          ((dwFolner box N).filter fun x => dwFlip1 c * x ∉ dwFolner box N).card := fun N => by
      refine Finset.card_bij (fun x _ => swap x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨(hswap_mem N x).2 hx.1, ?_⟩
        rw [← hswap_mul, hswap_mem]
        exact hx.2
      · intro x _ y _ h
        exact dw_ext (congrArg DoubleWreath.lamp2 h) (congrArg DoubleWreath.lamp1 h)
          (by simpa [swap] using congrArg DoubleWreath.pos h)
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨swap y, Finset.mem_filter.2 ⟨(hswap_mem N y).2 hy.1, ?_⟩,
          dw_ext rfl rfl rfl⟩
        rw [← hswap_mem N, hswap_mul]
        exact hy.2
    simpa [hcard_eq] using hflip1_case c htc
  have hshift_case : ∀ (ε : ℤ), (ε = -1 ∨ ε = 1) →
      Filter.Tendsto
        (fun N : ℕ =>
          (((dwFolner box N).filter fun x =>
              (dwShift A) ^ ε * x ∉ dwFolner box N).card : ℝ) /
            ((dwFolner box N).card : ℝ))
        Filter.atTop (nhds 0) := by
    intro ε hε
    refine squeeze_zero (fun _ => by positivity) (fun N => ?_) (dw_inv_ratio_tendsto_zero 1)
    let k_bad : ℤ := if ε = -1 then -(N : ℤ) else (N : ℤ)
    have hcnt : (((dwFolner box N).filter fun x =>
        (dwShift A) ^ ε * x ∉ dwFolner box N).card : ℝ) ≤
        ((box N).card : ℝ) ^ (2 * N + 1) * ((box N).card : ℝ) ^ (2 * N + 1) := by
      have h1 : (((dwFolner box N).filter fun x =>
          (dwShift A) ^ ε * x ∉ dwFolner box N).card : ℝ) =
          ∑ x ∈ dwFolner box N,
            (if (dwShift A) ^ ε * x ∉ dwFolner box N then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter]; simp
      rw [h1, dwFolner_sum]
      have himp : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), k ≠ k_bad →
          ∀ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
          ∀ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
            (dwShift A) ^ ε * ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ ∈ dwFolner box N := by
        intro k hk hne u₁ hu₁ u₂ hu₂
        have hxmem : (⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ : DoubleWreath A) ∈
            dwFolner box N := by
          rw [dwFolner, Finset.mem_biUnion]
          exact ⟨k, hk, Finset.mem_image.2 ⟨(u₁, u₂), Finset.mem_product.2 ⟨hu₁, hu₂⟩, rfl⟩⟩
        obtain ⟨hk', hb1, hb2, hout⟩ := (mem_dwFolner_iff box (h0 N) _).1 hxmem
        change k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) at hk'
        rw [Finset.mem_Icc] at hk'
        rw [mem_dwFolner_iff box (h0 N), dwShift_zpow, dw_mul_def]
        dsimp only
        simp only [zero_add, shiftFinsupp_apply]
        refine ⟨Finset.mem_Icc.2 (by rcases hε with rfl | rfl <;> simp [k_bad] at hne <;> omega),
          fun j => hb1 _, fun j => hb2 _,
          fun j hj => hout (j - ε) (by
            change j < ε + k - (N : ℤ) ∨ ε + k + (N : ℤ) < j at hj
            change j - ε < k - (N : ℤ) ∨ k + (N : ℤ) < j - ε
            rcases hε with rfl | rfl <;> omega)⟩
      calc
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), _
            ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                (if k = k_bad then
                  ((box N).card : ℝ) ^ (2 * N + 1) * ((box N).card : ℝ) ^ (2 * N + 1)
                 else 0) :=
              Finset.sum_le_sum fun k hk => by
                by_cases hkb : k = k_bad
                · rw [if_pos hkb]
                  calc
                    ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                        ∑ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N), _
                        ≤ ∑ _u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                            ∑ _u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                              (1 : ℝ) :=
                          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
                            split_ifs <;> norm_num
                    _ = _ := by simp [Fintype.card_piFinset]
                · rw [if_neg hkb]
                  refine le_of_eq (Finset.sum_eq_zero fun u₁ hu₁ =>
                    Finset.sum_eq_zero fun u₂ hu₂ =>
                      if_neg (not_not.2 (himp k hk hkb u₁ hu₁ u₂ hu₂)))
        _ = ((box N).card : ℝ) ^ (2 * N + 1) * ((box N).card : ℝ) ^ (2 * N + 1) := by
              have hmem : k_bad ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
                rcases hε with rfl | rfl <;> simp [k_bad]
              simp [hmem]
    have hB : (0 : ℝ) < ((box N).card : ℝ) := Nat.cast_pos.2 (hbpos N)
    have hFpos : (0 : ℝ) < ((dwFolner box N).card : ℝ) := by
      rw [dwFolner_card]; push_cast; positivity
    refine (div_le_div_of_nonneg_right hcnt hFpos.le).trans_eq ?_
    rw [dwFolner_card]
    push_cast
    field_simp [hB.ne']
  simp only [dwGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [dwFlip1_inv]
    exact hflip1_case (-oneA) (by simpa [sub_eq_add_neg] using hbdry_sub)
  · rw [inv_inv]
    exact hflip1_case oneA hbdry_add
  · rw [dwFlip2_inv]
    exact hflip2_case (-oneA) (by simpa [sub_eq_add_neg] using hbdry_sub)
  · rw [inv_inv]
    exact hflip2_case oneA hbdry_add
  · have h := hshift_case (-1) (Or.inl rfl)
    rwa [zpow_neg_one] at h
  · rw [inv_inv]
    have h := hshift_case 1 (Or.inr rfl)
    rwa [zpow_one] at h

private lemma zmod3_prefix_avg (L K : ℕ) (hKL : K ≤ L) (Ψ : (Fin K → ZMod 3) → ℝ) :
    (((3 : ℝ) ^ L)⁻¹) *
      ∑ w : Fin L → ZMod 3, Ψ (fun i : Fin K => w ⟨i.1, lt_of_lt_of_le i.2 hKL⟩) =
      (((3 : ℝ) ^ K)⁻¹) * ∑ v : Fin K → ZMod 3, Ψ v := by
  let R := L - K
  have hsum : ∑ w : Fin L → ZMod 3, Ψ (fun i : Fin K => w ⟨i.1, lt_of_lt_of_le i.2 hKL⟩) =
      ((3 : ℝ) ^ R) * ∑ v : Fin K → ZMod 3, Ψ v := by
    let e : (Fin L → ZMod 3) ≃ (Fin K → ZMod 3) × (Fin R → ZMod 3) :=
      { toFun := fun w =>
          (fun i => w ⟨i.1, lt_of_lt_of_le i.2 hKL⟩,
           fun j => w ⟨K + j.1, by omega⟩)
        invFun := fun p i =>
          if h : i.1 < K then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - K, by omega⟩
        left_inv := fun w => by
          ext i
          dsimp only
          split_ifs with h
          · rfl
          · congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun p => by
          refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
          · dsimp only; rw [dif_pos i.2]
          · dsimp only; rw [dif_neg (by omega)]
            exact congrArg p.2 (Fin.ext (by dsimp only; omega)) }
    have hesum := Fintype.sum_equiv e
      (fun w => Ψ fun i => w ⟨i.1, lt_of_lt_of_le i.2 hKL⟩) (fun p => Ψ p.1) (fun _ => rfl)
    rw [hesum, Fintype.sum_prod_type]
    simp [ZMod.card, Finset.mul_sum, mul_comm]
  have hL : (3 : ℝ) ^ L = (3 : ℝ) ^ K * (3 : ℝ) ^ R := by
    rw [← pow_add, show K + R = L by omega]
  have hRne : ((3 : ℝ) ^ R) ≠ 0 := by positivity
  rw [hsum, hL, mul_inv, ← mul_assoc, mul_assoc (((3 : ℝ) ^ K)⁻¹), inv_mul_cancel₀ hRne, mul_one]

private noncomputable def dwPullback {G H : Type u} [Group G] [Group H]
    (φ : G →* H) (f : BoundedFunc H) : BoundedFunc G :=
  ⟨fun x => f (φ x), memℓp_infty ⟨‖f‖, Set.forall_mem_range.2 fun x =>
    lp.norm_apply_le_norm ENNReal.top_ne_zero f (φ x)⟩⟩

private noncomputable def dwPushMean {G H : Type u} [Group G] [Group H]
    (φ : G →* H) (ν : BoundedFunc G →ₗ[ℝ] ℝ) : BoundedFunc H →ₗ[ℝ] ℝ where
  toFun f := ν (dwPullback φ f)
  map_add' f g := map_add ν (dwPullback φ f) (dwPullback φ g)
  map_smul' c f := map_smul ν c (dwPullback φ f)

private lemma dwPushMean_isInvariant {G H : Type u} [Group G] [Group H]
    {φ : G →* H} (hsurj : Function.Surjective φ)
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) :
    IsInvariantMean (dwPushMean φ ν) := by
  refine ⟨fun f hf => hν.1 _ fun x => hf (φ x), hν.2.1, fun t f => ?_⟩
  obtain ⟨s, rfl⟩ := hsurj t
  have heq : dwPullback φ (leftShift (φ s) f) = leftShift s (dwPullback φ f) := by
    ext x
    change f ((φ s)⁻¹ * φ x) = f (φ (s⁻¹ * x))
    rw [map_mul, map_inv]
  change ν (dwPullback φ (leftShift (φ s) f)) = ν (dwPullback φ f)
  rw [heq, hν.2.2]

private lemma dw_simultaneous_counterexample {A : Type} [AddCommGroup A] [DecidableEq A]
    {oneA : A} {π : A →+ ZMod 3} {box : ℕ → Finset A} {m : ℕ → ℕ}
    (hgen : ∀ a : A, ∃ z : ℤ, z • oneA = a) (hπ1 : π oneA = 1)
    (h0 : ∀ N : ℕ, (0 : A) ∈ box N)
    (hm : ∀ N : ℕ, 0 < m N)
    (hcard : ∀ N : ℕ, (box N).card = 3 * m N)
    (hfiber : ∀ (N : ℕ) (b : ZMod 3), ((box N).filter fun a => π a = b).card = m N)
    (hbdry_sub : Filter.Tendsto
      (fun N : ℕ => (((box N).filter fun a => a - oneA ∉ box N).card : ℝ) / ((box N).card : ℝ))
      Filter.atTop (nhds 0))
    (hbdry_add : Filter.Tendsto
      (fun N : ℕ => (((box N).filter fun a => a + oneA ∉ box N).card : ℝ) / ((box N).card : ℝ))
      Filter.atTop (nhds 0)) :
    let S := dwGenSet oneA
    let Q := dwQuotient π
    IsSymmGenSet S ∧
    IsAmenable (DoubleWreath A) ∧
    IsCoarseQuotient (leftWordDist S) Q ∧
    IsCoarseQuotient (rightWordDist S) Q ∧
    (∀ z : ℤ, ∃ x : DoubleWreath A, Q x = (z : ℝ)) ∧
    ∃ (hQ : IsCocycleBounded Q),
      (¬ ∃ u : BoundedFunc (DoubleWreath A),
        ∀ s : DoubleWreath A, coarseCocycle Q hQ s = u - leftShift s u) ∧
      (∃ χ : DoubleWreath A →* Multiplicative ℝ, ∃ g : DoubleWreath A,
        Multiplicative.toAdd (χ g) ≠ 0) ∧
      ∃ ν : BoundedFunc (DoubleWreath A) →ₗ[ℝ] ℝ,
        IsExtremalMean ν ∧
        (∀ s : DoubleWreath A, meanCharacter ν Q hQ s = 0) ∧
        (∀ R : GNSRepresentation ν,
          let _ : NormedAddCommGroup R.H := R.instNormed
          IsCoboundaryInGNS R (coarseCocycle Q hQ) ∧
          IsReducedCoboundaryInGNS R (coarseCocycle Q hQ) ∧
          ‖R.embed (coarseCocycle Q hQ (dwShift A))‖ ^ 2 = 8 / 9) := by
  intro S Q
  have hS : IsSymmGenSet S := dwGenSet_isSymmGenSet hgen
  obtain ⟨hstepR, _, hstep1, hstep2, hcqR, hcqL⟩ := dw_step_bounds hgen hπ1
  have hQ : IsCocycleBounded Q := isCocycleBounded_of_step hS hstepR
  have hQ1 : IsCocycleBounded (dwQ1 π) := isCocycleBounded_of_step hS hstep1
  have hQ2 : IsCocycleBounded (dwQ2 π) := isCocycleBounded_of_step hS hstep2
  have hproj_surj : Function.Surjective (dwProjLamp π) := by
    intro y
    have hlift_b : ∀ b : ZMod 3, ∃ a : A, π a = b := fun b => by
      rcases zmod3_cases b with rfl | rfl | rfl
      · exact ⟨0, π.map_zero⟩
      · exact ⟨oneA, hπ1⟩
      · exact ⟨-oneA, by rw [map_neg, hπ1]; rfl⟩
    let g : ℤ →₀ A := y.lamp.sum fun j b =>
      Finsupp.single j (if b = 0 then 0 else (hlift_b b).choose)
    refine ⟨⟨g, 0, y.pos⟩, lamplighter_ext ?_ rfl⟩
    change mapMod3 π g = y.lamp
    ext j
    simp only [g, Finsupp.sum, mapMod3_apply, Finsupp.finsetSum_apply, map_sum]
    by_cases hj : j ∈ y.lamp.support
    · rw [Finset.sum_eq_single j
        (fun i _ hi => by rw [Finsupp.single_eq_of_ne hi.symm, map_zero])
        (fun h => (h hj).elim), Finsupp.single_eq_same,
        if_neg (Finsupp.mem_support_iff.1 hj), (hlift_b (y.lamp j)).choose_spec]
    · rw [Finset.sum_eq_zero fun i hi => by
        rw [Finsupp.single_eq_of_ne (fun h => hj (by rwa [h])), map_zero],
        Finsupp.notMem_support_iff.1 hj]
  have hQsurj : ∀ z : ℤ, ∃ x : DoubleWreath A, Q x = (z : ℝ) := by
    intro z
    obtain ⟨y, hy⟩ := lampQuotientInt_surjective z
    obtain ⟨x, hx⟩ := hproj_surj y
    refine ⟨⟨x.lamp1, 0, x.pos⟩, ?_⟩
    have h1 : driftFoldAt (mapMod3 π x.lamp1) 0 = z := by
      have : mapMod3 π x.lamp1 = y.lamp := congrArg Lamplighter.lamp hx
      rw [this]; exact hy
    simp [Q, dwQuotient, h1, mapMod3_zero, driftFoldAt_zero]
  have hnot_bdd : ¬ ∃ u : BoundedFunc (DoubleWreath A),
      ∀ s : DoubleWreath A, coarseCocycle Q hQ s = u - leftShift s u := by
    rintro ⟨u, hu⟩
    let z : ℤ := ⌊|Q 1| + 2 * ‖u‖⌋ + 2
    obtain ⟨x, hx⟩ := hQsurj z
    have hpt := congrFun (congrArg Subtype.val (hu x)) x
    change Q x - Q (x⁻¹ * x) = u x - u (x⁻¹ * x) at hpt
    rw [inv_mul_cancel] at hpt
    have h1 := boundedFunc_abs_le_norm u x
    have h2 := boundedFunc_abs_le_norm u 1
    have h3 : |Q x - Q 1| ≤ 2 * ‖u‖ := by
      rw [hpt]
      linarith [abs_sub (u x) (u 1)]
    have h4 : |Q 1| + 2 * ‖u‖ < (z : ℝ) := by
      have := Int.lt_floor_add_one (|Q 1| + 2 * ‖u‖)
      simp only [z, Int.cast_add, Int.cast_ofNat]
      linarith
    have h5 : (z : ℝ) - |Q 1| ≤ |Q x - Q 1| := by
      rw [hx]
      have h6 := abs_sub_le (z : ℝ) (Q 1) 0
      have h7 : (0 : ℝ) ≤ (z : ℝ) := by linarith [abs_nonneg (Q 1), norm_nonneg u]
      rw [sub_zero, sub_zero, abs_of_nonneg h7] at h6
      linarith
    linarith
  have hhom : ∃ χ : DoubleWreath A →* Multiplicative ℝ,
      ∃ g : DoubleWreath A, Multiplicative.toAdd (χ g) ≠ 0 :=
    ⟨{ toFun := fun x => Multiplicative.ofAdd (x.pos : ℝ)
       map_one' := by change Multiplicative.ofAdd ((0 : ℤ) : ℝ) = 1; simp
       map_mul' := fun x y => by
         change Multiplicative.ofAdd ((x.pos + y.pos : ℤ) : ℝ) = _
         rw [Int.cast_add, ofAdd_add] },
     dwShift A, by change ((1 : ℤ) : ℝ) ≠ 0; norm_num⟩
  have hFne : ∀ N : ℕ, (dwFolner box N).Nonempty := fun N => by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hc := dwFolner_card box N
    rw [he, Finset.card_empty, hcard N] at hc
    have hpos : 0 < (2 * N + 1) * ((3 * m N) ^ (2 * N + 1)) * ((3 * m N) ^ (2 * N + 1)) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (Nat.mul_pos (by omega) (hm N))))
        (Nat.pow_pos (Nat.mul_pos (by omega) (hm N)))
    omega
  obtain ⟨φ₀, hφ₀_inv, hcl⟩ := exists_folner_cluster_mean hS (dwFolner box) hFne
    (fun s hs => dw_folner_boundary_tendsto h0 hbdry_sub hbdry_add s hs)
  let ν₀ : BoundedFunc (DoubleWreath A) →ₗ[ℝ] ℝ := (WeakDual.toStrongDual φ₀).toLinearMap
  have hν₀ : IsInvariantMean ν₀ := hφ₀_inv
  have htail_avg : ∀ (M N : ℕ),
      finsetAvg (dwFolner box N) (dwPullback (dwProjLamp π) (lampUpperTail M + lampLowerTail M)) ≤
        7 * ((2 : ℝ) / 3) ^ (M + 1) := by
    intro M N
    have hBpos : (0 : ℝ) < ((box N).card : ℝ) :=
      Nat.cast_pos.2 (by rw [hcard N]; exact Nat.mul_pos (by omega) (hm N))
    rw [finsetAvg_apply, dwFolner_sum, dwFolner_card]
    have hslice : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((box N).card : ℝ) ^ (2 * N + 1))⁻¹ *
          ((((box N).card : ℝ) ^ (2 * N + 1))⁻¹ *
            ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
              ∑ _u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                (lampUpperTail M + lampLowerTail M)
                  ⟨mapMod3 π (dwConfig k N u₁), k⟩) ≤
          7 * ((2 : ℝ) / 3) ^ (M + 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      let T : ℕ := (N - k).toNat
      have hTL : T ≤ 2 * N + 1 := by omega
      have hfold : ∀ u₁ : Fin (2 * N + 1) → A,
          lampQuotientInt ⟨mapMod3 π (dwConfig k N u₁), k⟩ =
            runDrift 0 (fun i : Fin T => π (u₁ ⟨i.1, lt_of_lt_of_le i.2 hTL⟩)) := by
        intro u₁
        change driftFoldAt (mapMod3 π (dwConfig k N u₁)) 0 = _
        have hsupp : ∀ j : ℤ, j < 0 - (T : ℤ) → mapMod3 π (dwConfig k N u₁) j = 0 := by
          intro j hj
          rw [mapMod3_apply, dwConfig_apply_outside k N u₁ (by omega), map_zero]
        rw [driftFoldAt_eq_of_forall_lt hsupp, foldDrift_eq_runDrift]
        congr 1
        ext i
        have hstart : (0 : ℤ) - (T : ℤ) = k - (N : ℤ) := by omega
        simp only [hstart, mapMod3_apply]
        exact congrArg π (dwConfig_apply_idx k N u₁ ⟨i.1, lt_of_lt_of_le i.2 hTL⟩)
      let Ψ : (Fin T → ZMod 3) → ℝ := fun v =>
        if M + 1 ≤ (runDrift 0 v).natAbs then 1 else 0
      have hval : ∀ u₁ : Fin (2 * N + 1) → A,
          (lampUpperTail M + lampLowerTail M) ⟨mapMod3 π (dwConfig k N u₁), k⟩ =
            Ψ (fun i : Fin T => π (u₁ ⟨i.1, lt_of_lt_of_le i.2 hTL⟩)) := by
        intro u₁
        simp only [lp.coeFn_add, Pi.add_apply, lampUpperTail_apply, lampLowerTail_apply,
          hfold u₁, Ψ]
        generalize runDrift 0 (fun i : Fin T => π (u₁ ⟨i.1, lt_of_lt_of_le i.2 hTL⟩)) = zv
        split_ifs <;> first | (exfalso; omega) | norm_num
      have hinner : ∀ u₁ : Fin (2 * N + 1) → A,
          ∑ _u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
            (lampUpperTail M + lampLowerTail M) ⟨mapMod3 π (dwConfig k N u₁), k⟩ =
            (((box N).card : ℝ) ^ (2 * N + 1)) *
              Ψ (fun i : Fin T => π (u₁ ⟨i.1, lt_of_lt_of_le i.2 hTL⟩)) := by
        intro u₁
        simp [hval u₁, Fintype.card_piFinset]
      have hBpow : (((box N).card : ℝ) ^ (2 * N + 1)) ≠ 0 := by positivity
      simp_rw [hinner, ← Finset.mul_sum, inv_mul_cancel_left₀ hBpow]
      rw [box_pi_avg_eq_zmod3 π (hm N) (hcard N) (hfiber N) (2 * N + 1)
          (fun w => Ψ (fun i : Fin T => w ⟨i.1, lt_of_lt_of_le i.2 hTL⟩)),
        zmod3_prefix_avg (2 * N + 1) T hTL Ψ]
      exact uniform_tail_le T (M + 1)
    have hicc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
    have hsum_le : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
          ∑ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
            dwPullback (dwProjLamp π) (lampUpperTail M + lampLowerTail M)
              ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ ≤
        ((2 * N + 1 : ℕ) : ℝ) * (((box N).card : ℝ) ^ (2 * N + 1)) *
          (((box N).card : ℝ) ^ (2 * N + 1)) * (7 * ((2 : ℝ) / 3) ^ (M + 1)) := by
      have hk_le : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
            ∑ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
              (lampUpperTail M + lampLowerTail M) ⟨mapMod3 π (dwConfig k N u₁), k⟩ ≤
          (((box N).card : ℝ) ^ (2 * N + 1)) * (((box N).card : ℝ) ^ (2 * N + 1)) *
            (7 * ((2 : ℝ) / 3) ^ (M + 1)) := by
        intro k hk
        have hP : (0 : ℝ) < ((box N).card : ℝ) ^ (2 * N + 1) := by positivity
        have hs := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hslice k hk) hP.le) hP.le
        rw [mul_inv_cancel_left₀ hP.ne', mul_inv_cancel_left₀ hP.ne'] at hs
        linarith
      calc
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), _
            ≤ ∑ _k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                (((box N).card : ℝ) ^ (2 * N + 1)) * (((box N).card : ℝ) ^ (2 * N + 1)) *
                  (7 * ((2 : ℝ) / 3) ^ (M + 1)) := Finset.sum_le_sum hk_le
        _ = _ := by rw [Finset.sum_const, hicc, nsmul_eq_mul]; ring
    have hD : (0 : ℝ) < (((2 * N + 1) * (box N).card ^ (2 * N + 1) *
        (box N).card ^ (2 * N + 1) : ℕ) : ℝ) := by push_cast; positivity
    calc
      (((2 * N + 1) * (box N).card ^ (2 * N + 1) *
          (box N).card ^ (2 * N + 1) : ℕ) : ℝ)⁻¹ * _
          ≤ (((2 * N + 1) * (box N).card ^ (2 * N + 1) *
              (box N).card ^ (2 * N + 1) : ℕ) : ℝ)⁻¹ *
            (((2 * N + 1 : ℕ) : ℝ) * (((box N).card : ℝ) ^ (2 * N + 1)) *
              (((box N).card : ℝ) ^ (2 * N + 1)) * (7 * ((2 : ℝ) / 3) ^ (M + 1))) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hD.le)
      _ = 7 * ((2 : ℝ) / 3) ^ (M + 1) := by
            have hd_eq : (((2 * N + 1) * (box N).card ^ (2 * N + 1) *
                (box N).card ^ (2 * N + 1) : ℕ) : ℝ) =
              ((2 * N + 1 : ℕ) : ℝ) * (((box N).card : ℝ) ^ (2 * N + 1)) *
                (((box N).card : ℝ) ^ (2 * N + 1)) := by push_cast; ring
            rw [← hd_eq, inv_mul_cancel_left₀ hD.ne']
  have hp0_ν₀ : ν₀ (dwPullback (dwProjLamp π) (lampLevelInd 0)) = 1 / 3 := by
    let μ₀ := dwPushMean (dwProjLamp π) ν₀
    have hμ₀ : IsInvariantMean μ₀ := dwPushMean_isInvariant hproj_surj hν₀
    obtain ⟨_, _, hru_nn, hrl_nn, hbal, _, _⟩ :=
      lamp_mass_balance_and_character hμ₀ lampQuotient_isCocycleBounded
    have hsum_le : ∀ M : ℕ, upperEscape μ₀ + lowerEscape μ₀ ≤
        7 * ((2 : ℝ) / 3) ^ (M + 1) := fun M => by
      have hu_le : upperEscape μ₀ ≤ μ₀ (lampUpperTail M) :=
        ciInf_le ⟨0, Set.forall_mem_range.2 fun K =>
          hμ₀.1 _ fun x => by simp [lampUpperTail_apply]; split_ifs <;> norm_num⟩ M
      have hl_le : lowerEscape μ₀ ≤ μ₀ (lampLowerTail M) :=
        ciInf_le ⟨0, Set.forall_mem_range.2 fun K =>
          hμ₀.1 _ fun x => by simp [lampLowerTail_apply]; split_ifs <;> norm_num⟩ M
      have hcl_M : μ₀ (lampUpperTail M + lampLowerTail M) ≤ 7 * ((2 : ℝ) / 3) ^ (M + 1) :=
        show ν₀ (dwPullback (dwProjLamp π) (lampUpperTail M + lampLowerTail M)) ≤ _ from
        mapClusterPt_le_of_eventually
          (mapClusterPt_comp hcl (WeakDual.eval_continuous
            (dwPullback (dwProjLamp π) (lampUpperTail M + lampLowerTail M))))
          (Filter.Eventually.of_forall fun N => htail_avg M N)
      rw [map_add] at hcl_M
      linarith
    have hdec : Filter.Tendsto (fun M : ℕ => 7 * ((2 : ℝ) / 3) ^ (M + 1))
        Filter.atTop (nhds 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : ((2 : ℝ) / 3) < 1)).comp (Filter.tendsto_add_atTop_nat 1)
      simpa [mul_zero] using hp.const_mul 7
    have hle0 : upperEscape μ₀ + lowerEscape μ₀ ≤ 0 :=
      ge_of_tendsto hdec (Filter.Eventually.of_forall hsum_le)
    change μ₀ (lampLevelInd 0) = 1 / 3
    linarith
  let σ₂a := coarseCocycle (dwQ2 π) hQ2 (dwFlip2 oneA)
  let sq₂ := pointwiseMul σ₂a σ₂a
  have hsq2_tend : Filter.Tendsto (fun N : ℕ => finsetAvg (dwFolner box N) sq₂)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := uniform_coupling_sq_small (show (0 : ℝ) < ε / 2 by linarith)
    have hrat : Filter.Tendsto (fun N : ℕ => (4 * (R₀ : ℝ)) / (2 * (N : ℝ) + 1))
        Filter.atTop (nhds 0) := dw_inv_ratio_tendsto_zero (4 * (R₀ : ℝ))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hrat (ε / 2) (by linarith)
    refine ⟨N₀, fun N hN => ?_⟩
    have hnn : 0 ≤ finsetAvg (dwFolner box N) sq₂ :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun x _ => mul_self_nonneg (σ₂a x))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hslice : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((box N).card : ℝ) ^ (2 * N + 1))⁻¹ *
          ((((box N).card : ℝ) ^ (2 * N + 1))⁻¹ *
            ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
              ∑ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                sq₂ ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩) ≤
          if k ≤ 0 then 0 else if k ≤ (R₀ : ℤ) then 4 else ε / 2 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hBpos : (0 : ℝ) < ((box N).card : ℝ) :=
        Nat.cast_pos.2 (by rw [hcard N]; exact Nat.mul_pos (by omega) (hm N))
      have hBpow : (((box N).card : ℝ) ^ (2 * N + 1)) ≠ 0 := by positivity
      have hform : ∀ (u₁ u₂ : Fin (2 * N + 1) → A),
          sq₂ ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ =
            ((driftFoldAt (mapMod3 π (dwConfig k N u₂)) k -
              driftFoldAt (mapMod3 π (dwConfig k N u₂) + Finsupp.single 0 (-1)) k : ℤ) : ℝ) ^ 2 :=
                by
        intro u₁ u₂
        have hmul_inv : (dwFlip2 oneA)⁻¹ * (⟨dwConfig k N u₁, dwConfig k N u₂,
          k⟩ : DoubleWreath A) =
            ⟨dwConfig k N u₁, dwConfig k N u₂ + Finsupp.single 0 (-oneA), k⟩ := by
          rw [dwFlip2_inv, dw_mul_def]
          exact dw_ext (by simp [dwFlip2, shiftFinsupp_zero])
            (by simp [dwFlip2, shiftFinsupp_zero, add_comm]) (by simp [dwFlip2])
        simp only [sq₂, pointwiseMul_apply, σ₂a, coarseCocycle_apply, hmul_inv, dwQ2,
          mapMod3_add, mapMod3_single, map_neg, hπ1]
        push_cast; ring
      by_cases hk0 : k ≤ 0
      · rw [if_pos hk0]
        have hzero : ∀ (u₁ u₂ : Fin (2 * N + 1) → A),
            sq₂ ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ = 0 := fun u₁ u₂ => by
          rw [hform]
          have heq : driftFoldAt (mapMod3 π (dwConfig k N u₂) + Finsupp.single 0 (-1)) k =
              driftFoldAt (mapMod3 π (dwConfig k N u₂)) k :=
            driftFoldAt_congr fun j hj => by
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega), add_zero]
          rw [heq]; norm_num
        simp [hzero]
      · rw [if_neg hk0]
        by_cases hkR : k ≤ (R₀ : ℤ)
        · rw [if_pos hkR]
          have hle4 : ∀ (u₁ u₂ : Fin (2 * N + 1) → A),
              sq₂ ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ ≤ 4 := fun u₁ u₂ => by
            rw [hform]
            have hd : |driftFoldAt (mapMod3 π (dwConfig k N u₂)) k -
                driftFoldAt (mapMod3 π (dwConfig k N u₂) + Finsupp.single 0 (-1)) k| ≤ 2 :=
              driftFoldAt_single_change_le 0 k fun j hj => by
                rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero]
            have hdr : |((driftFoldAt (mapMod3 π (dwConfig k N u₂)) k -
                driftFoldAt (mapMod3 π (dwConfig k N u₂) +
                  Finsupp.single 0 (-1)) k : ℤ) : ℝ)| ≤ 2 := by exact_mod_cast hd
            rw [← sq_abs]
            nlinarith [abs_nonneg ((driftFoldAt (mapMod3 π (dwConfig k N u₂)) k -
              driftFoldAt (mapMod3 π (dwConfig k N u₂) + Finsupp.single 0 (-1)) k : ℤ) : ℝ)]
          calc
            (((box N).card : ℝ) ^ (2 * N + 1))⁻¹ *
                ((((box N).card : ℝ) ^ (2 * N + 1))⁻¹ *
                  ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                    ∑ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                      sq₂ ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩)
                ≤ (((box N).card : ℝ) ^ (2 * N + 1))⁻¹ *
                  ((((box N).card : ℝ) ^ (2 * N + 1))⁻¹ *
                    ∑ _u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                      ∑ _u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N), (4 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₂ _ => hle4 u₁ u₂)
                    (by positivity)) (by positivity)
            _ = 4 := by
                  simp [Fintype.card_piFinset, inv_mul_cancel_left₀ hBpow]
        · rw [if_neg hkR]
          let P : ℕ := (N - k).toNat
          let R : ℕ := (k - 1).toNat
          have hRge : R₀ ≤ R := by omega
          have hKeq : P + 1 + R = N := by omega
          have hKL : P + 1 + R ≤ 2 * N + 1 := by omega
          let Ψ : (Fin (P + 1 + R) → ZMod 3) → ℝ := fun w =>
            let z_pre := runDrift 0 (fun i : Fin P => w (Fin.castAdd R i.castSucc))
            let b₀ := w (Fin.castAdd R (Fin.last P))
            let tail : Fin R → ZMod 3 := fun j => w (Fin.natAdd (P + 1) j)
            ((runDrift (driftStep z_pre b₀) tail -
              runDrift (driftStep z_pre (b₀ - 1)) tail : ℤ) : ℝ) ^ 2
          have hval : ∀ (u₁ u₂ : Fin (2 * N + 1) → A),
              sq₂ ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ =
                Ψ (fun i : Fin (P + 1 + R) => π (u₂ ⟨i.1, lt_of_lt_of_le i.2 hKL⟩)) := by
            intro u₁ u₂
            rw [hform]
            let w : Fin (P + 1 + R) → ZMod 3 :=
              fun i => π (u₂ ⟨i.1, lt_of_lt_of_le i.2 hKL⟩)
            have hstart : k - ((P + 1 + R : ℕ) : ℤ) = k - (N : ℤ) := by
              rw [hKeq]
            have hf1 : driftFoldAt (mapMod3 π (dwConfig k N u₂)) k =
                runDrift (driftStep (runDrift 0 (fun i : Fin P => w (Fin.castAdd R i.castSucc)))
                  (w (Fin.castAdd R (Fin.last P))))
                  (fun j : Fin R => w (Fin.natAdd (P + 1) j)) := by
              have hsupp : ∀ j : ℤ, j < k - ((P + 1 + R : ℕ) : ℤ) →
                  mapMod3 π (dwConfig k N u₂) j = 0 := fun j hj => by
                rw [mapMod3_apply, dwConfig_apply_outside k N u₂ (by omega), map_zero]
              rw [driftFoldAt_eq_of_forall_lt hsupp, foldDrift_eq_runDrift]
              have hw_eq : (fun i : Fin (P + 1 + R) =>
                  mapMod3 π (dwConfig k N u₂) (k - ((P + 1 + R : ℕ) : ℤ) + (i.1 : ℤ))) = w := by
                ext i
                rw [hstart, mapMod3_apply]
                exact congrArg π (dwConfig_apply_idx k N u₂ ⟨i.1, lt_of_lt_of_le i.2 hKL⟩)
              rw [hw_eq, runDrift_append_split (A := P + 1) (B := R) 0 w]
              rfl
            have hf2 : driftFoldAt (mapMod3 π (dwConfig k N u₂) + Finsupp.single 0 (-1)) k =
                runDrift (driftStep (runDrift 0 (fun i : Fin P => w (Fin.castAdd R i.castSucc)))
                  (w (Fin.castAdd R (Fin.last P)) - 1))
                  (fun j : Fin R => w (Fin.natAdd (P + 1) j)) := by
              let w' : Fin (P + 1 + R) → ZMod 3 := fun i =>
                if i.1 = P then w i - 1 else w i
              have hsupp : ∀ j : ℤ, j < k - ((P + 1 + R : ℕ) : ℤ) →
                  (mapMod3 π (dwConfig k N u₂) + Finsupp.single (0 : ℤ) (-1 : ZMod 3)) j = 0 :=
                    fun j hj => by
                rw [Finsupp.add_apply, mapMod3_apply,
                  dwConfig_apply_outside k N u₂ (by omega), map_zero,
                  Finsupp.single_eq_of_ne (by omega), add_zero]
              rw [driftFoldAt_eq_of_forall_lt hsupp, foldDrift_eq_runDrift]
              have hw_eq : (fun i : Fin (P + 1 + R) =>
                  (mapMod3 π (dwConfig k N u₂) + Finsupp.single (0 : ℤ) (-1 : ZMod 3))
                    (k - ((P + 1 + R : ℕ) : ℤ) + (i.1 : ℤ))) = w' := by
                ext i
                rw [hstart, Finsupp.add_apply, mapMod3_apply,
                  show dwConfig k N u₂ (k - (N : ℤ) + (i.1 : ℤ)) =
                    u₂ ⟨i.1, lt_of_lt_of_le i.2 hKL⟩ from
                    dwConfig_apply_idx k N u₂ ⟨i.1, lt_of_lt_of_le i.2 hKL⟩]
                by_cases hiP : i.1 = P
                · have h0 : k - (N : ℤ) + (i.1 : ℤ) = 0 := by omega
                  simp only [w', if_pos hiP, h0, Finsupp.single_eq_same, w]
                  ring
                · have hne : k - (N : ℤ) + (i.1 : ℤ) ≠ 0 := by omega
                  simp only [w', if_neg hiP, Finsupp.single_eq_of_ne hne, add_zero, w]
              rw [hw_eq, runDrift_append_split (A := P + 1) (B := R) 0 w']
              have hpre : (fun i : Fin P => w' (Fin.castAdd R i.castSucc)) =
                  (fun i : Fin P => w (Fin.castAdd R i.castSucc)) := by
                ext i
                exact if_neg (by simp; omega)
              have hmid : w' (Fin.castAdd R (Fin.last P)) =
                  w (Fin.castAdd R (Fin.last P)) - 1 := if_pos (by simp)
              have htl : (fun j : Fin R => w' (Fin.natAdd (P + 1) j)) =
                  (fun j : Fin R => w (Fin.natAdd (P + 1) j)) := by
                ext j
                exact if_neg (by simp; omega)
              simp only [runDrift, hpre, hmid, htl]
            rw [hf1, hf2]
          have hrew : ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
              ∑ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                sq₂ ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ =
              (((box N).card : ℝ) ^ (2 * N + 1)) *
                ∑ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
                  Ψ (fun i : Fin (P + 1 + R) => π (u₂ ⟨i.1, lt_of_lt_of_le i.2 hKL⟩)) := by
            simp_rw [hval]
            simp [Fintype.card_piFinset]
          rw [hrew, inv_mul_cancel_left₀ hBpow,
            box_pi_avg_eq_zmod3 π (hm N) (hcard N) (hfiber N) (2 * N + 1)
              (fun w => Ψ (fun i : Fin (P + 1 + R) => w ⟨i.1, lt_of_lt_of_le i.2 hKL⟩)),
            zmod3_prefix_avg (2 * N + 1) (P + 1 + R) hKL Ψ]
          exact hR₀ P R hRge
    rw [finsetAvg_apply, dwFolner_sum, dwFolner_card]
    have hP : (0 : ℝ) < ((box N).card : ℝ) ^ (2 * N + 1) := by
      have : 0 < (box N).card := by rw [hcard N]; exact Nat.mul_pos (by omega) (hm N)
      positivity
    have hksum : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (if k ≤ 0 then (0 : ℝ) else if k ≤ (R₀ : ℤ) then 4 else ε / 2) ≤
        4 * (R₀ : ℝ) + (2 * (N : ℝ) + 1) * (ε / 2) := by
      calc
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (if k ≤ 0 then (0 : ℝ) else if k ≤ (R₀ : ℤ) then 4 else ε / 2)
            ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                ((if 1 ≤ k ∧ k ≤ (R₀ : ℤ) then (4 : ℝ) else 0) + ε / 2) :=
              Finset.sum_le_sum fun k _ => by
                by_cases h1 : k ≤ 0
                · rw [if_pos h1, if_neg (by omega)]; linarith
                · rw [if_neg h1]
                  by_cases h2 : k ≤ (R₀ : ℤ)
                  · rw [if_pos h2, if_pos ⟨by omega, h2⟩]; linarith
                  · rw [if_neg h2, if_neg (by omega)]; linarith
        _ = (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (if 1 ≤ k ∧ k ≤ (R₀ : ℤ) then (4 : ℝ) else 0)) +
            (2 * (N : ℝ) + 1) * (ε / 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
              have hc : ((N + 1 - -(N : ℤ)).toNat : ℝ) = 2 * (N : ℝ) + 1 := by
                have : (N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
                rw [this]; push_cast; ring
              rw [hc]
        _ ≤ 4 * (R₀ : ℝ) + (2 * (N : ℝ) + 1) * (ε / 2) := by
              have hsub : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
                  fun k : ℤ => 1 ≤ k ∧ k ≤ (R₀ : ℤ)) ⊆ Finset.Icc 1 (R₀ : ℤ) := by
                intro k hk
                exact Finset.mem_Icc.2 (Finset.mem_filter.1 hk).2
              have hcl_r : (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
                  fun k : ℤ => 1 ≤ k ∧ k ≤ (R₀ : ℤ)).card : ℝ) ≤ (R₀ : ℝ) := by
                have hc1 := Finset.card_le_card hsub
                have hc2 : (Finset.Icc 1 (R₀ : ℤ)).card = R₀ := by rw [Int.card_Icc]; omega
                rw [hc2] at hc1
                exact_mod_cast hc1
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              linarith
    have htot : ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ u₁ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
          ∑ u₂ ∈ Fintype.piFinset (fun _ : Fin (2 * N + 1) => box N),
            sq₂ ⟨dwConfig k N u₁, dwConfig k N u₂, k⟩ ≤
        (((box N).card : ℝ) ^ (2 * N + 1)) * (((box N).card : ℝ) ^ (2 * N + 1)) *
          (4 * (R₀ : ℝ) + (2 * (N : ℝ) + 1) * (ε / 2)) := by
      calc
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), _
            ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                (((box N).card : ℝ) ^ (2 * N + 1)) * (((box N).card : ℝ) ^ (2 * N + 1)) *
                  (if k ≤ 0 then (0 : ℝ) else if k ≤ (R₀ : ℤ) then 4 else ε / 2) :=
              Finset.sum_le_sum fun k hk => by
                have hs := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hslice k hk) hP.le) hP.le
                rw [mul_inv_cancel_left₀ hP.ne', mul_inv_cancel_left₀ hP.ne'] at hs
                linarith
        _ = (((box N).card : ℝ) ^ (2 * N + 1)) * (((box N).card : ℝ) ^ (2 * N + 1)) *
              ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                (if k ≤ 0 then (0 : ℝ) else if k ≤ (R₀ : ℤ) then 4 else ε / 2) := by
              rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hksum (by positivity)
    have h2N : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hlt_rat : (4 * (R₀ : ℝ)) / (2 * (N : ℝ) + 1) < ε / 2 := by
      have hd := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd
    calc
      (((2 * N + 1) * (box N).card ^ (2 * N + 1) *
          (box N).card ^ (2 * N + 1) : ℕ) : ℝ)⁻¹ * _
          ≤ (((2 * N + 1) * (box N).card ^ (2 * N + 1) *
              (box N).card ^ (2 * N + 1) : ℕ) : ℝ)⁻¹ *
            ((((box N).card : ℝ) ^ (2 * N + 1)) * (((box N).card : ℝ) ^ (2 * N + 1)) *
              (4 * (R₀ : ℝ) + (2 * (N : ℝ) + 1) * (ε / 2))) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
      _ = (4 * (R₀ : ℝ)) / (2 * (N : ℝ) + 1) + ε / 2 := by
            push_cast
            field_simp [hP.ne', h2N.ne']
      _ < ε := by linarith
  have hsq2_ν₀ : ν₀ sq₂ = 0 :=
    mapClusterPt_real_eq_of_tendsto (mapClusterPt_comp hcl (WeakDual.eval_continuous sq₂)) hsq2_tend
  let ind0 := dwPullback (dwProjLamp π) (lampLevelInd 0)
  let Pface : (BoundedFunc (DoubleWreath A) →ₗ[ℝ] ℝ) → Prop :=
    fun μ => μ ind0 = 1 / 3 ∧ μ sq₂ = 0
  have hclosed : IsClosed {φ : WeakDual ℝ (BoundedFunc (DoubleWreath A)) |
      IsWeakInvariantMean φ ∧ Pface (WeakDual.toStrongDual φ).toLinearMap} :=
    isClosed_weakInvariantMeans.inter
      ((isClosed_eq (WeakDual.eval_continuous ind0) continuous_const).inter
       (isClosed_eq (WeakDual.eval_continuous sq₂) continuous_const))
  obtain ⟨ν, hν_ext, hp0_ν, hsq2_ν⟩ := exists_extremalMean_in_face Pface hclosed
    ⟨ν₀, hν₀, hp0_ν₀, hsq2_ν₀⟩
    (fun μ₁ μ₂ hμ₁ hμ₂ a b ha hb hab ⟨h1, h2⟩ => by
      have hle1 : μ₁ ind0 ≤ 1 / 3 :=
        show dwPushMean (dwProjLamp π) μ₁ (lampLevelInd 0) ≤ 1 / 3 from
          lamp_levelZero_le_third (dwPushMean_isInvariant hproj_surj hμ₁)
      have hle2 : μ₂ ind0 ≤ 1 / 3 :=
        show dwPushMean (dwProjLamp π) μ₂ (lampLevelInd 0) ≤ 1 / 3 from
          lamp_levelZero_le_third (dwPushMean_isInvariant hproj_surj hμ₂)
      have hnn1 : 0 ≤ μ₁ sq₂ := hμ₁.1 _ fun x => mul_self_nonneg (σ₂a x)
      have hnn2 : 0 ≤ μ₂ sq₂ := hμ₂.1 _ fun x => mul_self_nonneg (σ₂a x)
      change a * μ₁ ind0 + b * μ₂ ind0 = 1 / 3 at h1
      change a * μ₁ sq₂ + b * μ₂ sq₂ = 0 at h2
      exact ⟨by nlinarith, by nlinarith⟩)
  have hν : IsInvariantMean ν := hν_ext.1
  have hcob_all : ∀ R : GNSRepresentation ν,
      let _ : NormedAddCommGroup R.H := R.instNormed
      IsCoboundaryInGNS R (coarseCocycle Q hQ) ∧
      IsReducedCoboundaryInGNS R (coarseCocycle Q hQ) ∧
      ‖R.embed (coarseCocycle Q hQ (dwShift A))‖ ^ 2 = 8 / 9 := by
    intro R
    let _ : NormedAddCommGroup R.H := R.instNormed
    let _ : InnerProductSpace ℝ R.H := R.instInner
    let _ : CompleteSpace R.H := R.instComplete
    have hσ2_zero : ∀ s : DoubleWreath A, R.embed (coarseCocycle (dwQ2 π) hQ2 s) = 0 := by
      have hcoc : ∀ s t : DoubleWreath A,
          R.embed (coarseCocycle (dwQ2 π) hQ2 (s * t)) =
            R.embed (coarseCocycle (dwQ2 π) hQ2 s) +
              R.act s (R.embed (coarseCocycle (dwQ2 π) hQ2 t)) := fun s t => by
        rw [R.act_embed, ← map_add, coarseCocycle_mul]
      let K : Subgroup (DoubleWreath A) :=
        { carrier := {s | R.embed (coarseCocycle (dwQ2 π) hQ2 s) = 0}
          one_mem' := by
            have h0c : coarseCocycle (dwQ2 π) hQ2 1 = 0 := coarseCocycle_one (dwQ2 π) hQ2
            change R.embed (coarseCocycle (dwQ2 π) hQ2 1) = 0
            rw [h0c, map_zero]
          mul_mem' := fun {s t} hs ht => by
            change R.embed (coarseCocycle (dwQ2 π) hQ2 (s * t)) = 0
            rw [hcoc, hs, ht, map_zero, add_zero]
          inv_mem' := fun {s} hs => by
            have h1 := hcoc s s⁻¹
            rw [mul_inv_cancel, coarseCocycle_one (dwQ2 π) hQ2,
              map_zero, hs, zero_add] at h1
            exact (R.act s).injective (by rw [← h1, map_zero]) }
      have ha2_0 : R.embed (coarseCocycle (dwQ2 π) hQ2 (dwFlip2 oneA)) = 0 := by
        have hsq : ‖R.embed σ₂a‖ ^ 2 = 0 := by rw [gns_norm_embed_sq R, hsq2_ν]
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
      have hle : Subgroup.closure (S : Set (DoubleWreath A)) ≤ K :=
        (Subgroup.closure_le K).2 fun s hs => by
          have hs' : s ∈ dwGenSet oneA := hs
          simp only [dwGenSet, Finset.mem_insert, Finset.mem_singleton] at hs'
          rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl
          · have h0c : coarseCocycle (dwQ2 π) hQ2 (dwFlip1 oneA) = 0 := by
              ext x; change dwQ2 π x - dwQ2 π ((dwFlip1 oneA)⁻¹ * x) = 0; rw [dwFlip1_inv]
              simp [dwQ2, dw_mul_def, dwFlip1, shiftFinsupp_zero]
            change R.embed _ = 0; rw [h0c, map_zero]
          · exact K.inv_mem (by
              have h0c : coarseCocycle (dwQ2 π) hQ2 (dwFlip1 oneA) = 0 := by
                ext x; change dwQ2 π x - dwQ2 π ((dwFlip1 oneA)⁻¹ * x) = 0; rw [dwFlip1_inv]
                simp [dwQ2, dw_mul_def, dwFlip1, shiftFinsupp_zero]
              change R.embed _ = 0; rw [h0c, map_zero])
          · exact ha2_0
          · exact K.inv_mem ha2_0
          · have h0c : coarseCocycle (dwQ2 π) hQ2 (dwShift A) = 0 := by
              ext x
              have hinv : (dwShift A)⁻¹ = (dwShift A) ^ (-1 : ℤ) := (zpow_neg_one _).symm
              simp only [coarseCocycle_apply, lp.coeFn_zero, Pi.zero_apply, dwQ2, hinv,
                dwShift_zpow, dw_mul_def, zero_add, mapMod3_shift]
              rw [add_comm (-1 : ℤ) x.pos, driftFoldAt_shift, sub_self]
            change R.embed _ = 0; rw [h0c, map_zero]
          · exact K.inv_mem (by
              have h0c : coarseCocycle (dwQ2 π) hQ2 (dwShift A) = 0 := by
                ext x
                have hinv : (dwShift A)⁻¹ = (dwShift A) ^ (-1 : ℤ) := (zpow_neg_one _).symm
                simp only [coarseCocycle_apply, lp.coeFn_zero, Pi.zero_apply, dwQ2, hinv,
                  dwShift_zpow, dw_mul_def, zero_add, mapMod3_shift]
                rw [add_comm (-1 : ℤ) x.pos, driftFoldAt_shift, sub_self]
              change R.embed _ = 0; rw [h0c, map_zero])
      intro s
      exact hle (by rw [hS.2]; exact Subgroup.mem_top s)
    let μ := dwPushMean (dwProjLamp π) ν
    have hμ : IsInvariantMean μ := dwPushMean_isInvariant hproj_surj hν
    let R₀ := buildGNS hμ
    let _ : NormedAddCommGroup R₀.H := R₀.instNormed
    let _ : InnerProductSpace ℝ R₀.H := R₀.instInner
    obtain ⟨⟨ξ₀, hcob₀, _, _⟩, hnorm₀⟩ :=
      lamp_tight_phase_coboundary hμ (show μ (lampLevelInd 0) =
        1 / 3 from hp0_ν) lampQuotient_isCocycleBounded R₀
    have hpull_norm : ∀ f : BoundedFunc Lamplighter,
        ‖R.embed (dwPullback (dwProjLamp π) f)‖ = ‖R₀.embed f‖ := fun f => by
      have hsq : ‖R.embed (dwPullback (dwProjLamp π) f)‖ ^ 2 = ‖R₀.embed f‖ ^ 2 := by
        rw [gns_norm_embed_sq R, gns_norm_embed_sq R₀]
        have hpm : pointwiseMul (dwPullback (dwProjLamp π) f) (dwPullback (dwProjLamp π) f) =
            dwPullback (dwProjLamp π) (pointwiseMul f f) := by ext x; rfl
        rw [hpm]; rfl
      nlinarith [norm_nonneg (R.embed (dwPullback (dwProjLamp π) f)), norm_nonneg (R₀.embed f)]
    have happrox : ∀ n : ℕ, ∃ g : BoundedFunc Lamplighter,
        ‖ξ₀ - R₀.embed g‖ < 1 / ((n : ℝ) + 1) := fun n => by
      have hmem : ξ₀ ∈ closure (Set.range R₀.embed) := R₀.dense_embed ξ₀
      obtain ⟨y, ⟨g, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 hmem (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨g, by rwa [dist_eq_norm] at hy⟩
    choose g hg using happrox
    have hcauchy : CauchySeq (fun n : ℕ => R.embed (dwPullback (dwProjLamp π) (g n))) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      refine ⟨N, fun a ha b hb => ?_⟩
      have hsub : dwPullback (dwProjLamp π) (g a) - dwPullback (dwProjLamp π) (g b) =
          dwPullback (dwProjLamp π) (g a - g b) := rfl
      rw [dist_eq_norm, ← map_sub, hsub, hpull_norm, map_sub]
      have heq : R₀.embed (g a) - R₀.embed (g b) =
          (R₀.embed (g a) - ξ₀) + (ξ₀ - R₀.embed (g b)) := by abel
      rw [heq]
      have ha1 : 1 / ((a : ℝ) + 1) < ε / 2 := (div_lt_iff₀ (Nat.cast_add_one_pos a)).2
        (by
          have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 ha) hε.le
          have h2 : 2 < ε * (N : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).1 hN
          have h3 : ε * (a : ℝ) < ε * ((a : ℝ) + 1) := by
            rw [mul_add, mul_one]; exact lt_add_of_pos_right _ hε
          have h4 := (h2.trans_le h1).trans h3; linarith)
      have hb1 : 1 / ((b : ℝ) + 1) < ε / 2 := (div_lt_iff₀ (Nat.cast_add_one_pos b)).2
        (by
          have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hb) hε.le
          have h2 : 2 < ε * (N : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hε).1 hN
          have h3 : ε * (b : ℝ) < ε * ((b : ℝ) + 1) := by
            rw [mul_add, mul_one]; exact lt_add_of_pos_right _ hε
          have h4 := (h2.trans_le h1).trans h3; linarith)
      have hna : ‖R₀.embed (g a) - ξ₀‖ < ε / 2 := by rw [norm_sub_rev]; exact (hg a).trans ha1
      exact (norm_add_le _ _).trans_lt ((add_lt_add hna ((hg b).trans hb1)).trans_eq (add_halves ε))
    obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hσ_split : ∀ s : DoubleWreath A,
        coarseCocycle Q hQ s =
          dwPullback (dwProjLamp π)
            (coarseCocycle lampQuotient lampQuotient_isCocycleBounded (dwProjLamp π s)) +
          coarseCocycle (dwQ2 π) hQ2 s := fun s => by
      ext x
      change Q x - Q (s⁻¹ * x) =
        (lampQuotient (dwProjLamp π x) - lampQuotient ((dwProjLamp π s)⁻¹ * dwProjLamp π x)) +
        (dwQ2 π x - dwQ2 π (s⁻¹ * x))
      simp only [← map_inv, ← map_mul, ← dwQ1_eq_comp, Q, dwQuotient_eq_add]
      ring
    have hcob : ∀ s : DoubleWreath A, R.embed (coarseCocycle Q hQ s) = ξ - R.act s ξ := by
      intro s
      rw [hσ_split s, map_add, hσ2_zero s, add_zero]
      let u := dwProjLamp π s
      let σu := coarseCocycle lampQuotient lampQuotient_isCocycleBounded u
      have ht1 : Filter.Tendsto
          (fun n : ℕ => ‖R.embed (dwPullback (dwProjLamp π) σu) -
            (R.embed (dwPullback (dwProjLamp π) (g n)) -
              R.act s (R.embed (dwPullback (dwProjLamp π) (g n))))‖)
          Filter.atTop (nhds ‖R.embed (dwPullback (dwProjLamp π) σu) - (ξ - R.act s ξ)‖) :=
        (tendsto_const_nhds.sub (hξ.sub ((R.act s).continuous.continuousAt.tendsto.comp hξ))).norm
      have ht2 : Filter.Tendsto
          (fun n : ℕ => ‖R.embed (dwPullback (dwProjLamp π) σu) -
            (R.embed (dwPullback (dwProjLamp π) (g n)) -
              R.act s (R.embed (dwPullback (dwProjLamp π) (g n))))‖)
          Filter.atTop (nhds 0) := by
        refine squeeze_zero (g := fun n : ℕ => 2 * (1 / ((n : ℝ) + 1)))
          (fun _ => norm_nonneg _) (fun n => ?_) ?_
        · have hpull_shift : leftShift s (dwPullback (dwProjLamp π) (g n)) =
              dwPullback (dwProjLamp π) (leftShift u (g n)) := by
            ext x
            change g n (dwProjLamp π (s⁻¹ * x)) = g n (u⁻¹ * dwProjLamp π x)
            rw [map_mul, map_inv]
          rw [R.act_embed, hpull_shift, ← map_sub, ← map_sub]
          have hpull_lin : dwPullback (dwProjLamp π) σu -
              (dwPullback (dwProjLamp π) (g n) - dwPullback (dwProjLamp π) (leftShift u (g n))) =
              dwPullback (dwProjLamp π) (σu - (g n - leftShift u (g n))) := rfl
          rw [hpull_lin, hpull_norm, map_sub, map_sub, ← R₀.act_embed, hcob₀ u]
          have hsub : ξ₀ - R₀.act u ξ₀ - (R₀.embed (g n) - R₀.act u (R₀.embed (g n))) =
              (ξ₀ - R₀.embed (g n)) - R₀.act u (ξ₀ - R₀.embed (g n)) := by
            simp only [map_sub]; abel
          rw [hsub]
          calc
            ‖(ξ₀ - R₀.embed (g n)) - R₀.act u (ξ₀ - R₀.embed (g n))‖
                ≤ ‖ξ₀ - R₀.embed (g n)‖ + ‖R₀.act u (ξ₀ - R₀.embed (g n))‖ := norm_sub_le _ _
            _ = 2 * ‖ξ₀ - R₀.embed (g n)‖ := by rw [(R₀.act u).norm_map]; ring
            _ ≤ 2 * (1 / ((n : ℝ) + 1)) := by linarith [hg n]
        · have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
          simpa [mul_zero, one_div] using (tendsto_inv_atTop_zero.comp hnat).const_mul (2 : ℝ)
      exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique ht1 ht2))
    have hcob_prop : IsCoboundaryInGNS R (coarseCocycle Q hQ) := ⟨ξ, hcob⟩
    have hnorm_t : ‖R.embed (coarseCocycle Q hQ (dwShift A))‖ ^ 2 = 8 / 9 := by
      rw [hσ_split (dwShift A), map_add, hσ2_zero, add_zero, hpull_norm]
      have hpt : dwProjLamp π (dwShift A) = lampShift :=
        lamplighter_ext (mapMod3_zero π) rfl
      rw [hpt, hnorm₀]
    exact ⟨hcob_prop, isReducedCoboundary_of_isCoboundary R _ hcob_prop, hnorm_t⟩
  have hchar0 : ∀ s : DoubleWreath A, meanCharacter ν Q hQ s = 0 := by
    intro s
    let R := buildGNS hν
    let _ : NormedAddCommGroup R.H := R.instNormed
    obtain ⟨⟨ξ, hcob⟩, _, _⟩ := hcob_all R
    have hle : |meanCharacter ν Q hQ s| ≤ ‖R.embed (coarseCocycle Q hQ s) - (ξ - R.act s ξ)‖ :=
      abs_meanCharacter_le_coboundary_defect hν R Q hQ s ξ
    rw [hcob s, sub_self, norm_zero] at hle
    exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))
  exact ⟨hS, ⟨ν, hν⟩, hcqL, hcqR, hQsurj, hQ, hnot_bdd, hhom, ν, hν_ext, hchar0, hcob_all⟩

/-! ### Universal separation of Questions (1) and (2) on `D_∞ × D_∞` -/

private lemma infDihedral_ext {x y : InfDihedral} (h1 : x.trans = y.trans) (h2 : x.refl = y.refl) :
    x = y := by
  cases x
  cases y
  simp_all

end Helpers

/-- Canonical group structure on the infinite dihedral group `InfDihedral = D_∞`. -/
instance instGroupInfDihedral : Group InfDihedral where
  mul := InfDihedral.mul
  one := InfDihedral.one
  inv := InfDihedral.inv
  mul_assoc x y z := by
    cases x with | mk mx bx =>
    cases y with | mk my by_ =>
    cases z with | mk mz bz =>
    refine congrArg₂ InfDihedral.mk ?_ (Bool.xor_assoc bx by_ bz)
    cases bx <;> cases by_ <;>
      [change mx + my + mz = mx + (my + mz);
      change mx + my + -mz = mx + (my + -mz);
      change mx + -my + -mz = mx + -(my + mz);
      change mx + -my + mz = mx + -(my + -mz)] <;> ring
  one_mul x := by
    cases x with | mk mx bx =>
    change InfDihedral.mk (0 + mx) (xor false bx) = InfDihedral.mk mx bx
    simp
  mul_one x := by
    cases x with | mk mx bx =>
    change InfDihedral.mk (mx + if bx then -0 else 0) (xor bx false) = InfDihedral.mk mx bx
    cases bx <;> simp
  inv_mul_cancel x := by
    cases x with | mk mx bx =>
    refine congrArg₂ InfDihedral.mk ?_ (Bool.xor_self bx)
    cases bx <;>
      [exact neg_add_cancel mx; exact add_neg_cancel mx]
section Helpers

private noncomputable instance infDihedralDecEq : DecidableEq InfDihedral :=
  Classical.decEq InfDihedral

private noncomputable instance dihedralProdDecEq : DecidableEq DihedralProd :=
  Classical.decEq DihedralProd

private noncomputable def dihedralGenSet : Finset DihedralProd :=
  {(dihedralRefl0, 1), (dihedralRefl1, 1), (1, dihedralRefl0), (1, dihedralRefl1)}

private lemma dihedralRefl0_sq : dihedralRefl0 * dihedralRefl0 = (1 : InfDihedral) :=
  infDihedral_ext rfl rfl

private lemma dihedralRefl1_sq : dihedralRefl1 * dihedralRefl1 = (1 : InfDihedral) :=
  infDihedral_ext (by change (1 : ℤ) + -1 = 0; omega) rfl

private lemma dihedralGenSet_sq_one {s : DihedralProd} (hs : s ∈ dihedralGenSet) : s * s = 1 := by
  simp only [dihedralGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    exact Prod.ext (by simp [dihedralRefl0_sq, dihedralRefl1_sq])
      (by simp [dihedralRefl0_sq, dihedralRefl1_sq])

private lemma dihedralGenSet_inv_eq {s : DihedralProd} (hs : s ∈ dihedralGenSet) : s⁻¹ = s :=
  inv_eq_of_mul_eq_one_right (dihedralGenSet_sq_one hs)

private lemma infDihedral_trans_zpow (m : ℤ) :
    (dihedralRefl1 * dihedralRefl0) ^ m = (⟨m, false⟩ : InfDihedral) := by
  have ht : dihedralRefl1 * dihedralRefl0 = ⟨1, false⟩ := infDihedral_ext rfl rfl
  rw [ht]
  have hnat : ∀ n : ℕ, (⟨1, false⟩ : InfDihedral) ^ n = ⟨(n : ℤ), false⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih]
      exact infDihedral_ext rfl rfl
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat (n + 1)]
    exact infDihedral_ext rfl rfl

private lemma dihedralGenSet_isSymmGenSet : IsSymmGenSet dihedralGenSet := by
  refine ⟨fun s hs => (dihedralGenSet_inv_eq hs).symm ▸ hs, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, y⟩ _
  let H := Subgroup.closure (dihedralGenSet : Set DihedralProd)
  have hfac1 : ∀ a : InfDihedral, ((a, 1) : DihedralProd) ∈ H := fun a => by
    have hr0 : ((dihedralRefl0, 1) : DihedralProd) ∈ H :=
      Subgroup.subset_closure (by simp [dihedralGenSet])
    have hr1 : ((dihedralRefl1, 1) : DihedralProd) ∈ H :=
      Subgroup.subset_closure (by simp [dihedralGenSet])
    have htm : ((⟨a.trans, false⟩, 1) : DihedralProd) ∈ H := by
      have heq : (((dihedralRefl1, 1) * (dihedralRefl0, 1) : DihedralProd)) ^ a.trans =
          (⟨a.trans, false⟩, 1) := by
        rw [Prod.mk_mul_mk, mul_one]
        exact Prod.ext (infDihedral_trans_zpow a.trans) (one_zpow a.trans)
      rw [← heq]
      exact H.zpow_mem (H.mul_mem hr1 hr0) a.trans
    cases hb : a.refl
    · have ha : a = ⟨a.trans, false⟩ := infDihedral_ext rfl hb
      rwa [ha]
    · have heq : ((⟨a.trans, false⟩, 1) : DihedralProd) * (dihedralRefl0, 1) = (a, 1) :=
        Prod.ext (infDihedral_ext (by change a.trans + 0 = a.trans; omega) hb.symm) (mul_one 1)
      rw [← heq]
      exact H.mul_mem htm hr0
  have hfac2 : ∀ b : InfDihedral, ((1, b) : DihedralProd) ∈ H := fun b => by
    have hr0 : ((1, dihedralRefl0) : DihedralProd) ∈ H :=
      Subgroup.subset_closure (by simp [dihedralGenSet])
    have hr1 : ((1, dihedralRefl1) : DihedralProd) ∈ H :=
      Subgroup.subset_closure (by simp [dihedralGenSet])
    have htm : ((1, ⟨b.trans, false⟩) : DihedralProd) ∈ H := by
      have heq : (((1, dihedralRefl1) * (1, dihedralRefl0) : DihedralProd)) ^ b.trans =
          (1, ⟨b.trans, false⟩) := by
        rw [Prod.mk_mul_mk, mul_one]
        exact Prod.ext (one_zpow b.trans) (infDihedral_trans_zpow b.trans)
      rw [← heq]
      exact H.zpow_mem (H.mul_mem hr1 hr0) b.trans
    cases hb : b.refl
    · have ha : b = ⟨b.trans, false⟩ := infDihedral_ext rfl hb
      rwa [ha]
    · have heq : ((1, ⟨b.trans, false⟩) : DihedralProd) * (1, dihedralRefl0) = (1, b) :=
        Prod.ext (mul_one 1) (infDihedral_ext (by change b.trans + 0 = b.trans; omega) hb.symm)
      rw [← heq]
      exact H.mul_mem htm hr0
  have hxy : ((x, 1) : DihedralProd) * (1, y) = (x, y) := Prod.ext (mul_one x) (one_mul y)
  rw [← hxy]
  exact H.mul_mem (hfac1 x) (hfac2 y)

private lemma dihedralProd_separation_core :
    IsSymmGenSet dihedralGenSet ∧
    HasQuadraticGrowth dihedralGenSet ∧
    IsAmenable DihedralProd ∧
    (∃ ν : BoundedFunc DihedralProd →ₗ[ℝ] ℝ, IsExtremalMean ν) ∧
    IsCoarseQuotient (leftWordDist dihedralGenSet) dihedralQuotient ∧
    IsCoarseQuotient (rightWordDist dihedralGenSet) dihedralQuotient ∧
    ∃ (hq : IsCocycleBounded dihedralQuotient),
      ∀ ν : BoundedFunc DihedralProd →ₗ[ℝ] ℝ, IsInvariantMean ν →
        (∀ s : DihedralProd, meanCharacter ν dihedralQuotient hq s = 0) ∧
        ∀ R : GNSRepresentation ν,
          ¬ IsReducedCoboundaryInGNS R (coarseCocycle dihedralQuotient hq) := by
  have hS := dihedralGenSet_isSymmGenSet
  have habs_sub_one : ∀ m : ℤ, |(|1 - m| - |m|)| ≤ 1 := fun m => by
    rcases lt_or_ge m 0 with hm | hm
    · rw [abs_of_neg hm, abs_of_pos (by omega : 0 < 1 - m), show 1 - m - -m = 1 by ring]; norm_num
    · rcases eq_or_lt_of_le hm with rfl | hm'
      · norm_num
      · rw [abs_of_pos hm', abs_of_nonpos (by omega : 1 - m ≤ 0), show -(1 - m) - m = -1 by ring]
        norm_num
  have habs_pm_one : ∀ (m : ℤ) (b : Bool),
    |(|m + (if b then -1 else 1)| - |m|)| ≤ 1 := fun m b => by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact (abs_abs_sub_abs_le (m + 1) m).trans_eq (by rw [add_sub_cancel_left]; norm_num)
    · exact (abs_abs_sub_abs_le (m + -1) m).trans_eq (by rw [add_sub_cancel_left]; norm_num)
  have hstepR : ∀ s ∈ dihedralGenSet, ∀ x : DihedralProd,
      |dihedralQuotient (s * x) - dihedralQuotient x| ≤ 1 := by
    intro s hs x
    simp only [dihedralGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · have h1 : (((dihedralRefl0, (1 : InfDihedral)) * x).1).trans = -x.1.trans := zero_add _
      have h2 : (((dihedralRefl0, (1 : InfDihedral)) * x).2).trans = x.2.trans := zero_add _
      rw [dihedralQuotient, dihedralQuotient, h1, h2, abs_neg, sub_self, abs_zero]
      exact zero_le_one
    · have h1 : (((dihedralRefl1, (1 : InfDihedral)) * x).1).trans = 1 - x.1.trans := by
        change 1 + -x.1.trans = 1 - x.1.trans; ring
      have h2 : (((dihedralRefl1, (1 : InfDihedral)) * x).2).trans = x.2.trans := zero_add _
      simp only [dihedralQuotient, h1, h2]
      have heq : ((|1 - x.1.trans| - |x.2.trans| : ℤ) : ℝ) -
          ((|x.1.trans| - |x.2.trans| : ℤ) : ℝ) = ((|1 - x.1.trans| - |x.1.trans| : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq]; exact_mod_cast habs_sub_one x.1.trans
    · have h1 : ((((1 : InfDihedral), dihedralRefl0) * x).1).trans = x.1.trans := zero_add _
      have h2 : ((((1 : InfDihedral), dihedralRefl0) * x).2).trans = -x.2.trans := zero_add _
      rw [dihedralQuotient, dihedralQuotient, h1, h2, abs_neg, sub_self, abs_zero]
      exact zero_le_one
    · have h1 : ((((1 : InfDihedral), dihedralRefl1) * x).1).trans = x.1.trans := zero_add _
      have h2 : ((((1 : InfDihedral), dihedralRefl1) * x).2).trans = 1 - x.2.trans := by
        change 1 + -x.2.trans = 1 - x.2.trans; ring
      simp only [dihedralQuotient, h1, h2]
      have heq : ((|x.1.trans| - |1 - x.2.trans| : ℤ) : ℝ) -
          ((|x.1.trans| - |x.2.trans| : ℤ) : ℝ) = -((|1 - x.2.trans| - |x.2.trans| : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq, abs_neg]; exact_mod_cast habs_sub_one x.2.trans
  have hstepL : ∀ s ∈ dihedralGenSet, ∀ x : DihedralProd,
      |dihedralQuotient (x * s) - dihedralQuotient x| ≤ 1 := by
    intro s hs x
    simp only [dihedralGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · have : (x * (dihedralRefl0, 1)).1.trans = x.1.trans := by
        change x.1.trans + (if x.1.refl then -0 else 0) = x.1.trans; simp
      have h2 : (x * (dihedralRefl0, 1)).2.trans = x.2.trans := by
        change (x.2 * 1).trans = x.2.trans; rw [mul_one]
      rw [dihedralQuotient, dihedralQuotient, this, h2, sub_self, abs_zero]; exact zero_le_one
    · have h1 : (x * (dihedralRefl1, 1)).1.trans = x.1.trans + (if x.1.refl then -1 else 1) := rfl
      have h2 : (x * (dihedralRefl1, 1)).2.trans = x.2.trans := by
        change (x.2 * 1).trans = x.2.trans; rw [mul_one]
      simp only [dihedralQuotient, h1, h2]
      have heq : ((|x.1.trans + (if x.1.refl then -1 else 1)| - |x.2.trans| : ℤ) : ℝ) -
          ((|x.1.trans| - |x.2.trans| : ℤ) : ℝ) =
          ((|x.1.trans + (if x.1.refl then -1 else 1)| - |x.1.trans| : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq]; exact_mod_cast habs_pm_one x.1.trans x.1.refl
    · have h1 : (x * (1, dihedralRefl0)).1.trans = x.1.trans := by
        change (x.1 * 1).trans = x.1.trans; rw [mul_one]
      have h2 : (x * (1, dihedralRefl0)).2.trans = x.2.trans := by
        change x.2.trans + (if x.2.refl then -0 else 0) = x.2.trans; simp
      rw [dihedralQuotient, dihedralQuotient, h1, h2, sub_self, abs_zero]
      exact zero_le_one
    · have h1 : (x * (1, dihedralRefl1)).1.trans = x.1.trans := by
        change (x.1 * 1).trans = x.1.trans; rw [mul_one]
      have h2 : (x * (1, dihedralRefl1)).2.trans = x.2.trans + (if x.2.refl then -1 else 1) := rfl
      simp only [dihedralQuotient, h1, h2]
      have heq : ((|x.1.trans| - |x.2.trans + (if x.2.refl then -1 else 1)| : ℤ) : ℝ) -
          ((|x.1.trans| - |x.2.trans| : ℤ) : ℝ) =
          -((|x.2.trans + (if x.2.refl then -1 else 1)| - |x.2.trans| : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq, abs_neg]; exact_mod_cast habs_pm_one x.2.trans x.2.refl
  have hincR : ∀ a : InfDihedral, ∃ g : InfDihedral,
      (g = dihedralRefl1 ∨ g = dihedralRefl1 * dihedralRefl0) ∧ |(g * a).trans| = |a.trans| + 1 :=
        by
    intro a
    by_cases ha : a.trans ≤ 0
    · refine ⟨dihedralRefl1, Or.inl rfl, ?_⟩
      change |1 + -a.trans| = |a.trans| + 1
      rw [abs_of_nonpos ha, abs_of_pos (by omega)]; omega
    · refine ⟨dihedralRefl1 * dihedralRefl0, Or.inr rfl, ?_⟩
      change |1 + a.trans| = |a.trans| + 1
      rw [abs_of_pos (by omega), abs_of_pos (by omega)]; omega
  have hincL : ∀ a : InfDihedral, ∃ g : InfDihedral,
      (g = dihedralRefl1 ∨ g = dihedralRefl0 * dihedralRefl1) ∧ |(a * g).trans| = |a.trans| + 1 :=
        by
    intro a
    by_cases ha : 0 ≤ a.trans
    · cases hb : a.refl
      · refine ⟨dihedralRefl1, Or.inl rfl, ?_⟩
        change |a.trans + (if a.refl then -1 else 1)| = |a.trans| + 1
        rw [hb, if_neg Bool.false_ne_true, abs_of_nonneg ha, abs_of_pos (by omega)]
      · refine ⟨dihedralRefl0 * dihedralRefl1, Or.inr rfl, ?_⟩
        change |a.trans + (if a.refl then -(-1) else -1)| = |a.trans| + 1
        rw [hb, if_pos rfl, abs_of_nonneg ha, abs_of_pos (by omega)]; omega
    · cases hb : a.refl
      · refine ⟨dihedralRefl0 * dihedralRefl1, Or.inr rfl, ?_⟩
        change |a.trans + (if a.refl then -(-1) else -1)| = |a.trans| + 1
        rw [hb, if_neg Bool.false_ne_true, abs_of_neg (by omega), abs_of_neg (by omega)]; omega
      · refine ⟨dihedralRefl1, Or.inl rfl, ?_⟩
        change |a.trans + (if a.refl then -1 else 1)| = |a.trans| + 1
        rw [hb, if_pos rfl, abs_of_neg (by omega), abs_of_neg (by omega)]; omega
  have hcqR : IsCoarseQuotient (rightWordDist dihedralGenSet) dihedralQuotient :=
    isCoarseQuotient_of_unit_steps (rightWordDist_self _) (rightWordDist_triangle hS)
      (q := fun x : DihedralProd => |x.1.trans| - |x.2.trans|) (L := 1) (c := 2)
      zero_lt_one (by norm_num)
      (fun x y => by
        have h0 := abs_sub_le_mul_wordLength_right hS hstepR (y * x⁻¹) x
        have heq : y * x⁻¹ * x = y := by group
        rw [heq] at h0
        simpa [dihedralQuotient, rightWordDist] using h0)
      (fun x => by
        obtain ⟨g, hg, hgt⟩ := hincR x.1
        refine ⟨(g, 1) * x, ?_, by
          change |(g * x.1).trans| - |(1 * x.2).trans| = _; rw [hgt, one_mul]; ring⟩
        simp only [rightWordDist, mul_inv_cancel_right]
        rcases hg with rfl | rfl
        · exact_mod_cast (wordLength_le_one_of_mem (by simp [dihedralGenSet])).trans (by omega)
        · have heq : ((dihedralRefl1 * dihedralRefl0, (1 : InfDihedral)) : DihedralProd) =
              (dihedralRefl1, 1) * (dihedralRefl0, 1) := Prod.ext rfl (mul_one 1).symm
          rw [heq]
          exact_mod_cast (wordLength_mul_le hS _ _).trans (Nat.add_le_add
            (wordLength_le_one_of_mem (by simp [dihedralGenSet]))
            (wordLength_le_one_of_mem (by simp [dihedralGenSet]))) )
      (fun x => by
        obtain ⟨g, hg, hgt⟩ := hincR x.2
        refine ⟨(1, g) * x, ?_, by
          change |(1 * x.1).trans| - |(g * x.2).trans| = _; rw [hgt, one_mul]; ring⟩
        simp only [rightWordDist, mul_inv_cancel_right]
        rcases hg with rfl | rfl
        · exact_mod_cast (wordLength_le_one_of_mem (by simp [dihedralGenSet])).trans (by omega)
        · have heq : (((1 : InfDihedral), dihedralRefl1 * dihedralRefl0) : DihedralProd) =
              (1, dihedralRefl1) * (1, dihedralRefl0) := Prod.ext (mul_one 1).symm rfl
          rw [heq]
          exact_mod_cast (wordLength_mul_le hS _ _).trans (Nat.add_le_add
            (wordLength_le_one_of_mem (by simp [dihedralGenSet]))
            (wordLength_le_one_of_mem (by simp [dihedralGenSet]))))
  have hcqL : IsCoarseQuotient (leftWordDist dihedralGenSet) dihedralQuotient :=
    isCoarseQuotient_of_unit_steps (leftWordDist_self _) (leftWordDist_triangle hS)
      (q := fun x : DihedralProd => |x.1.trans| - |x.2.trans|) (L := 1) (c := 2)
      zero_lt_one (by norm_num)
      (fun x y => by
        have h0 := abs_sub_le_mul_wordLength_left hS hstepL (x⁻¹ * y) x
        have heq : x * (x⁻¹ * y) = y := by group
        rw [heq] at h0
        simpa [dihedralQuotient, leftWordDist] using h0)
      (fun x => by
        obtain ⟨g, hg, hgt⟩ := hincL x.1
        refine ⟨x * (g, 1), ?_, by
          change |(x.1 * g).trans| - |(x.2 * 1).trans| = _; rw [hgt, mul_one]; ring⟩
        simp only [leftWordDist, inv_mul_cancel_left]
        rcases hg with rfl | rfl
        · exact_mod_cast (wordLength_le_one_of_mem (by simp [dihedralGenSet])).trans (by omega)
        · have heq : ((dihedralRefl0 * dihedralRefl1, (1 : InfDihedral)) : DihedralProd) =
              (dihedralRefl0, 1) * (dihedralRefl1, 1) := Prod.ext rfl (mul_one 1).symm
          rw [heq]
          exact_mod_cast (wordLength_mul_le hS _ _).trans (Nat.add_le_add
            (wordLength_le_one_of_mem (by simp [dihedralGenSet]))
            (wordLength_le_one_of_mem (by simp [dihedralGenSet]))))
      (fun x => by
        obtain ⟨g, hg, hgt⟩ := hincL x.2
        refine ⟨x * (1, g), ?_, by
          change |(x.1 * 1).trans| - |(x.2 * g).trans| = _; rw [hgt, mul_one]; ring⟩
        simp only [leftWordDist, inv_mul_cancel_left]
        rcases hg with rfl | rfl
        · exact_mod_cast (wordLength_le_one_of_mem (by simp [dihedralGenSet])).trans (by omega)
        · have heq : (((1 : InfDihedral), dihedralRefl0 * dihedralRefl1) : DihedralProd) =
              (1, dihedralRefl0) * (1, dihedralRefl1) := Prod.ext (mul_one 1).symm rfl
          rw [heq]
          exact_mod_cast (wordLength_mul_le hS _ _).trans (Nat.add_le_add
            (wordLength_le_one_of_mem (by simp [dihedralGenSet]))
            (wordLength_le_one_of_mem (by simp [dihedralGenSet]))))
  have hq : IsCocycleBounded dihedralQuotient := isCocycleBounded_of_step hS hstepR
  let boxD : ℕ → Finset InfDihedral := fun N =>
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ (Finset.univ : Finset Bool)).image fun p => ⟨p.1, p.2⟩
  let folD : ℕ → Finset DihedralProd := fun N => boxD N ×ˢ boxD N
  have hmem_boxD : ∀ (N : ℕ) (a : InfDihedral),
    a ∈ boxD N ↔ -(N : ℤ) ≤ a.trans ∧ a.trans ≤ (N : ℤ) := by
    intro N a
    simp only [boxD, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      and_true]
    exact ⟨fun ⟨⟨m, b⟩, hm, he⟩ => by cases he; exact hm,
      fun hm => ⟨(a.trans, a.refl), hm, infDihedral_ext rfl rfl⟩⟩
  have hcard_boxD : ∀ N : ℕ, (boxD N).card = 2 * (2 * N + 1) := fun N => by
    simp only [boxD]
    rw [Finset.card_image_of_injective _ (fun p q h =>
      Prod.ext (congrArg InfDihedral.trans h) (congrArg InfDihedral.refl h)),
      Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_bool]
    omega
  have hquad : HasQuadraticGrowth dihedralGenSet := by
    refine ⟨16, by norm_num, fun r B hB => ?_⟩
    have hcoord : ∀ g : DihedralProd, wordLength dihedralGenSet g ≤ r → g ∈ folD r := by
      intro g hgr
      obtain ⟨l, hl, hlen, hp⟩ := exists_word_wordLength hS g
      rw [← hp]
      have hlr : l.length ≤ r := hlen ▸ hgr
      clear hp hlen hgr g
      have hbd : ∀ L : List DihedralProd, (∀ s ∈ L, s ∈ dihedralGenSet) →
          |L.prod.1.trans| ≤ (L.length : ℤ) ∧ |L.prod.2.trans| ≤ (L.length : ℤ) := by
        intro L hL
        induction L with
        | nil => exact ⟨by change |(0 : ℤ)| ≤ 0; norm_num, by change |(0 : ℤ)| ≤ 0; norm_num⟩
        | cons s ss ih =>
          obtain ⟨ih1, ih2⟩ := ih (fun t ht => hL t (List.mem_cons_of_mem s ht))
          have hs := hL s (by simp)
          simp only [dihedralGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
          simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rcases hs with rfl | rfl | rfl | rfl
          · exact ⟨by change |0 + -ss.prod.1.trans| ≤ _; rw [zero_add, abs_neg]; omega, by
              change |(1 * ss.prod.2).trans| ≤ _; rw [one_mul]; omega⟩
          · refine ⟨?_, by change |(1 * ss.prod.2).trans| ≤ _; rw [one_mul]; omega⟩
            change |1 + -ss.prod.1.trans| ≤ _
            rw [abs_le] at ih1 ⊢; omega
          · exact ⟨by change |(1 * ss.prod.1).trans| ≤ _; rw [one_mul]; omega, by
              change |0 + -ss.prod.2.trans| ≤ _; rw [zero_add, abs_neg]; omega⟩
          · refine ⟨by change |(1 * ss.prod.1).trans| ≤ _; rw [one_mul]; omega, ?_⟩
            change |1 + -ss.prod.2.trans| ≤ _
            rw [abs_le] at ih2 ⊢; omega
      have hr1 := abs_le.1 (hbd l hl).1
      have hr2 := abs_le.1 (hbd l hl).2
      exact Finset.mem_product.2 ⟨(hmem_boxD r _).2 ⟨by omega, by omega⟩,
        (hmem_boxD r _).2 ⟨by omega, by omega⟩⟩
    have hcle : (B.card : ℝ) ≤ ((folD r).card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card fun g hg => hcoord g (hB g hg))
    have hfcard : ((folD r).card : ℝ) = 4 * (2 * (r : ℝ) + 1) ^ 2 := by
      simp only [folD, Finset.card_product, hcard_boxD]
      push_cast; ring
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hamen : IsAmenable DihedralProd := by
    have hne : ∀ N : ℕ, (folD N).Nonempty := fun N =>
      ⟨1, Finset.mem_product.2 ⟨(hmem_boxD N 1).2 ⟨by change -(N : ℤ) ≤ 0; omega,
        by change (0 : ℤ) ≤ N; omega⟩, (hmem_boxD N 1).2 ⟨by change -(N : ℤ) ≤ 0; omega,
        by change (0 : ℤ) ≤ N; omega⟩⟩⟩
    have hfol : ∀ s ∈ dihedralGenSet, Filter.Tendsto
        (fun N : ℕ => (((folD N).filter fun x => s⁻¹ * x ∉ folD N).card : ℝ) /
          ((folD N).card : ℝ))
        Filter.atTop (nhds 0) := by
      intro s hs
      rw [dihedralGenSet_inv_eq hs]
      refine squeeze_zero (fun _ => by positivity) (fun N => ?_) (dw_inv_ratio_tendsto_zero 1)
      have hfcard : (folD N).card = (2 * (2 * N + 1)) * (2 * (2 * N + 1)) := by
        simp [folD, Finset.card_product, hcard_boxD]
      have hbad1 : ((boxD N).filter fun a => dihedralRefl1 * a ∉ boxD N).card ≤ 2 := by
        have hsub : ((boxD N).filter fun a => dihedralRefl1 * a ∉ boxD N) ⊆
            {⟨-(N : ℤ), false⟩, ⟨-(N : ℤ), true⟩} := by
          intro a ha
          obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
          rw [hmem_boxD] at ha1 ha2
          change ¬ (-(N : ℤ) ≤ 1 + -a.trans ∧ 1 + -a.trans ≤ (N : ℤ)) at ha2
          have haN : a.trans = -(N : ℤ) := by omega
          simp only [Finset.mem_insert, Finset.mem_singleton]
          cases hb : a.refl
          · exact Or.inl (infDihedral_ext haN hb)
          · exact Or.inr (infDihedral_ext haN hb)
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have hle_num : ((folD N).filter fun x => s * x ∉ folD N).card ≤ 2 * (2 * (2 * N + 1)) := by
        simp only [dihedralGenSet, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · have hempty : ((folD N).filter fun x => (dihedralRefl0,
          (1 : InfDihedral)) * x ∉ folD N) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            rintro ⟨a, b⟩ hab
            obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
            rw [hmem_boxD N] at ha hb
            dsimp only at ha hb
            refine not_not.2 (Finset.mem_product.2 ⟨(hmem_boxD N _).2 ?_, (hmem_boxD N _).2 ?_⟩)
            · change -(N : ℤ) ≤ 0 + -a.trans ∧ 0 + -a.trans ≤ N; omega
            · change -(N : ℤ) ≤ 0 + b.trans ∧ 0 + b.trans ≤ N; omega
          rw [hempty, Finset.card_empty]; omega
        · have hsub : ((folD N).filter fun x => (dihedralRefl1, (1 : InfDihedral)) * x ∉ folD N) ⊆
              ((boxD N).filter fun a => dihedralRefl1 * a ∉ boxD N) ×ˢ boxD N := by
            rintro ⟨a, b⟩ hab
            rw [Finset.mem_filter, Finset.mem_product] at hab
            refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hab.1.1, fun h => hab.2 ?_⟩, hab.1.2⟩
            exact Finset.mem_product.2 ⟨h, by change 1 * b ∈ boxD N; rw [one_mul]; exact hab.1.2⟩
          exact (Finset.card_le_card hsub).trans
            (by rw [Finset.card_product, hcard_boxD]; exact Nat.mul_le_mul_right _ hbad1)
        · have hempty : ((folD N).filter fun x => ((1 : InfDihedral),
          dihedralRefl0) * x ∉ folD N) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            rintro ⟨a, b⟩ hab
            obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
            rw [hmem_boxD N] at ha hb
            dsimp only at ha hb
            refine not_not.2 (Finset.mem_product.2 ⟨(hmem_boxD N _).2 ?_, (hmem_boxD N _).2 ?_⟩)
            · change -(N : ℤ) ≤ 0 + a.trans ∧ 0 + a.trans ≤ N; omega
            · change -(N : ℤ) ≤ 0 + -b.trans ∧ 0 + -b.trans ≤ N; omega
          rw [hempty, Finset.card_empty]; omega
        · have hsub : ((folD N).filter fun x => ((1 : InfDihedral), dihedralRefl1) * x ∉ folD N) ⊆
              boxD N ×ˢ ((boxD N).filter fun b => dihedralRefl1 * b ∉ boxD N) := by
            rintro ⟨a, b⟩ hab
            rw [Finset.mem_filter, Finset.mem_product] at hab
            refine Finset.mem_product.2 ⟨hab.1.1, Finset.mem_filter.2 ⟨hab.1.2, fun h => hab.2 ?_⟩⟩
            exact Finset.mem_product.2 ⟨by change 1 * a ∈ boxD N; rw [one_mul]; exact hab.1.1, h⟩
          exact (Finset.card_le_card hsub).trans
            (by rw [Finset.card_product, hcard_boxD, Nat.mul_comm]
                exact Nat.mul_le_mul_right _ hbad1)
      have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
      calc
        (((folD N).filter fun x => s * x ∉ folD N).card : ℝ) / ((folD N).card : ℝ)
            ≤ ((2 * (2 * (2 * N + 1)) : ℕ) : ℝ) /
                (((2 * (2 * N + 1)) * (2 * (2 * N + 1)) : ℕ) : ℝ) := by
              rw [← hfcard]
              exact div_le_div_of_nonneg_right (Nat.cast_le.2 hle_num) (Nat.cast_nonneg _)
        _ = 1 / (2 * (N : ℝ) + 1) := by push_cast; field_simp [hpos.ne']
    obtain ⟨φ, hφ, _⟩ := exists_folner_cluster_mean hS folD hne hfol
    exact ⟨(WeakDual.toStrongDual φ).toLinearMap, hφ⟩
  have hext_exists : ∃ ν : BoundedFunc DihedralProd →ₗ[ℝ] ℝ, IsExtremalMean ν := by
    obtain ⟨ν₀, hν₀⟩ := hamen
    obtain ⟨ν, hν, _⟩ := exists_extremalMean_in_face (G := DihedralProd) (fun _ => True)
      (by simpa using (isClosed_weakInvariantMeans (G := DihedralProd))) ⟨ν₀, hν₀, trivial⟩
      (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    exact ⟨ν, hν⟩
  refine ⟨hS, hquad, hamen, hext_exists, hcqL, hcqR, hq, fun ν hν => ⟨?_, ?_⟩⟩
  · have h1 : meanCharacter ν dihedralQuotient hq 1 = 0 := by
      have := meanCharacter_add hν dihedralQuotient hq 1 1
      rw [mul_one] at this; linarith
    let K : Subgroup DihedralProd :=
      { carrier := {g | meanCharacter ν dihedralQuotient hq g = 0}
        one_mem' := h1
        mul_mem' := fun {a b} ha hb => by
          change meanCharacter ν dihedralQuotient hq (a * b) = 0
          rw [meanCharacter_add hν, ha, hb, add_zero]
        inv_mem' := fun {a} ha => by
          have := meanCharacter_add hν dihedralQuotient hq a⁻¹ a
          rw [inv_mul_cancel, h1] at this
          change meanCharacter ν dihedralQuotient hq a = 0 at ha
          change meanCharacter ν dihedralQuotient hq a⁻¹ = 0; linarith }
    have hle : Subgroup.closure (dihedralGenSet : Set DihedralProd) ≤ K :=
      (Subgroup.closure_le K).2 fun s hs => by
        have := meanCharacter_add hν dihedralQuotient hq s s
        rw [dihedralGenSet_sq_one hs, h1] at this
        change meanCharacter ν dihedralQuotient hq s = 0; linarith
    exact fun g => hle (by rw [hS.2]; exact Subgroup.mem_top g)
  · intro R hred
    let _ : NormedAddCommGroup R.H := R.instNormed
    let _ : InnerProductSpace ℝ R.H := R.instInner
    let g₁ : DihedralProd := ((⟨1, false⟩ : InfDihedral), 1)
    let e : BoundedFunc DihedralProd := coarseCocycle dihedralQuotient hq g₁
    have he_val : ∀ x : DihedralProd, e x = if 1 ≤ x.1.trans then 1 else -1 := fun x => by
      have hg1i : (g₁⁻¹ * x).1.trans = x.1.trans - 1 := by
        change (-1 : ℤ) + x.1.trans = x.1.trans - 1; omega
      have hg2i : (g₁⁻¹ * x).2.trans = x.2.trans := by
        change (1⁻¹ * x.2).trans = x.2.trans; simp
      simp only [e, coarseCocycle_apply, dihedralQuotient, hg1i, hg2i]
      have hsub : ((|x.1.trans| - |x.2.trans| : ℤ) : ℝ) -
          ((|x.1.trans - 1| - |x.2.trans| : ℤ) : ℝ) =
          ((|x.1.trans| - |x.1.trans - 1| : ℤ) : ℝ) := by push_cast; ring
      rw [hsub]
      by_cases h1 : 1 ≤ x.1.trans
      · rw [if_pos h1, abs_of_pos (by omega), abs_of_nonneg (by omega)]
        push_cast; ring
      · rw [if_neg h1, abs_of_nonpos (by omega), abs_of_neg (by omega)]
        push_cast; ring
    have he_norm_sq : ‖R.embed e‖ ^ 2 = 1 := by
      rw [gns_norm_embed_sq R]
      have hsq : pointwiseMul e e = constOne DihedralProd := by
        ext x; simp only [pointwiseMul_apply, constOne_apply, he_val]; split_ifs <;> norm_num
      rw [hsq, hν.2.1]
    have he_norm : ‖R.embed e‖ = 1 := by nlinarith [norm_nonneg (R.embed e)]
    let ind0 : BoundedFunc DihedralProd := mkBounded
      (fun x => if x.1.trans = 0 then (1 : ℝ) else 0) 1
      (fun x => by split_ifs <;> norm_num)
    have hind0 : ν ind0 = 0 := by
      have hnn : 0 ≤ ν ind0 := hν.1 _ fun x => by simp [ind0, mkBounded]; split_ifs <;> norm_num
      have hg1_pow : ∀ k : ℕ, (g₁ ^ k)⁻¹ = ((⟨-(k : ℤ), false⟩ : InfDihedral), 1) := by
        intro k
        have hpk : g₁ ^ k = ((⟨(k : ℤ), false⟩ : InfDihedral), 1) := by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ, ih]
            exact Prod.ext (infDihedral_ext (by change (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ); push_cast
                                                rfl) rfl)
              (mul_one 1)
        rw [hpk]; rfl
      have hK : ∀ K : ℕ, ((K + 1 : ℕ) : ℝ) * ν ind0 ≤ 1 := fun K => by
        have hsum : ((K + 1 : ℕ) : ℝ) * ν ind0 =
            ν (∑ k ∈ Finset.range (K + 1), leftShift (g₁ ^ k) ind0) := by
          rw [map_sum]
          simp [hν.2.2]
        rw [hsum, ← hν.2.1]
        refine mean_mono hν fun x => ?_
        have hpt : (∑ k ∈ Finset.range (K + 1), leftShift (g₁ ^ k) ind0) x =
            ∑ k ∈ Finset.range (K + 1),
              (if x.1.trans = (k : ℤ) then (1 : ℝ) else 0) := by
          have happ : ∀ (s : Finset ℕ) (F : ℕ → BoundedFunc DihedralProd),
              (∑ k ∈ s, F k) x = ∑ k ∈ s, F k x := fun s F => by
            induction s using Finset.cons_induction with
            | empty => rfl
            | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply,
              ih]
          rw [happ]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [leftShift_apply, ind0, mkBounded, hg1_pow]
          have htr : (((⟨-(k : ℤ), false⟩ : InfDihedral), (1 : InfDihedral)) * x).1.trans =
              -(k : ℤ) + x.1.trans := rfl
          rw [htr]
          split_ifs <;> first | rfl | omega
        rw [hpt, constOne_apply]
        by_cases hx : 0 ≤ x.1.trans ∧ x.1.trans < ((K + 1 : ℕ) : ℤ)
        · let k₀ : ℕ := x.1.trans.toNat
          rw [Finset.sum_eq_single k₀
            (fun k _ hk => if_neg (by intro he; apply hk; simp [k₀, he]))
            (fun h => (h (Finset.mem_range.2 (by simp [k₀]; omega))).elim)]
          split_ifs <;> norm_num
        · rw [Finset.sum_eq_zero fun k hk =>
            if_neg (by rw [Finset.mem_range] at hk; omega)]
          norm_num
      by_contra hne
      have hpos : 0 < ν ind0 := lt_of_le_of_ne hnn (Ne.symm hne)
      obtain ⟨K, hKgt⟩ := exists_nat_gt (1 / ν ind0)
      have h1 : 1 < (K : ℝ) * ν ind0 := (div_lt_iff₀ hpos).1 hKgt
      have h2 := hK K
      push_cast at h2
      linarith
    have he_fix : R.act g₁ (R.embed e) = R.embed e := by
      have hdiff : leftShift g₁⁻¹ e - e = (2 : ℝ) • ind0 := by
        ext x
        have htr : (g₁ * x).1.trans = 1 + x.1.trans := rfl
        simp only [lp.coeFn_sub, Pi.sub_apply, leftShift_apply, inv_inv, he_val, htr,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ind0, mkBounded]
        split_ifs <;> first | (exfalso; omega) | norm_num
      have hsq : ‖R.embed (leftShift g₁⁻¹ e - e)‖ ^ 2 = 0 := by
        rw [hdiff, map_smul, norm_smul, mul_pow, gns_norm_embed_sq R]
        have hind_sq : pointwiseMul ind0 ind0 = ind0 := by
          ext x; simp only [pointwiseMul_apply, ind0, mkBounded]; split_ifs <;> norm_num
        rw [hind_sq, hind0, mul_zero]
      have hinv_fix : R.act g₁⁻¹ (R.embed e) = R.embed e := by
        rw [R.act_embed]
        exact sub_eq_zero.1 (by rw [← map_sub]; exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
      have := congrArg (R.act g₁) hinv_fix
      rw [← R.act_mul, mul_inv_cancel, R.act_one] at this
      exact this.symm
    obtain ⟨ξ, hξ⟩ := hred {g₁} (1 / 2) (by norm_num)
    have hlt : ‖R.embed e - (ξ - R.act g₁ ξ)‖ < 1 / 2 := hξ g₁ (Finset.mem_singleton_self g₁)
    have horth : @inner ℝ R.H _ (ξ - R.act g₁ ξ) (R.embed e) = 0 := by
      rw [inner_sub_left]
      have hiso : @inner ℝ R.H _ (R.act g₁ ξ) (R.embed e) = @inner ℝ R.H _ ξ (R.embed e) := by
        conv_lhs => rw [← he_fix]
        have hp1 := real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
          ((R.act g₁) ξ) ((R.act g₁) (R.embed e))
        have hp2 := real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
          ξ (R.embed e)
        rw [← map_add, (R.act g₁).norm_map, (R.act g₁).norm_map, (R.act g₁).norm_map] at hp1
        rw [hp1, hp2]
      rw [hiso, sub_self]
    have hin : @inner ℝ R.H _ (R.embed e - (ξ - R.act g₁ ξ)) (R.embed e) = 1 := by
      rw [inner_sub_left, horth, sub_zero, real_inner_self_eq_norm_sq, he_norm_sq]
    have hcs := abs_real_inner_le_norm (R.embed e - (ξ - R.act g₁ ξ)) (R.embed e)
    rw [hin, he_norm, mul_one, show |(1 : ℝ)| = 1 by norm_num] at hcs
    linarith

/-! ### Positive converse I: quadratic growth forbids unreduced `L^2(ν)` coboundaries -/

private def wordBall {G : Type u} [Group G] [DecidableEq G] (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | r + 1 => wordBall S r ∪ (S ×ˢ wordBall S r).image fun p => p.1 * p.2

private lemma mem_wordBall_iff {G : Type u} [Group G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmGenSet S) (r : ℕ) (g : G) :
    g ∈ wordBall S r ↔ wordLength S g ≤ r := by
  induction r generalizing g with
  | zero =>
    simp only [wordBall, Finset.mem_singleton, Nat.le_zero]
    refine ⟨fun h => h ▸ wordLength_one S, fun h => ?_⟩
    obtain ⟨l, _, hlen, rfl⟩ := exists_word_wordLength hS g
    rw [h] at hlen
    rw [List.eq_nil_of_length_eq_zero hlen, List.prod_nil]
  | succ r ih =>
    simp only [wordBall, Finset.mem_union, Finset.mem_image, Finset.mem_product, ih]
    constructor
    · rintro (h | ⟨⟨s, h⟩, ⟨hs, hh⟩, rfl⟩)
      · exact Nat.le_succ_of_le h
      · exact (wordLength_mul_le hS s h).trans
          ((Nat.add_le_add (wordLength_le_one_of_mem hs) hh).trans_eq (Nat.add_comm 1 r))
    · intro hle
      obtain ⟨l, hl, hlen, rfl⟩ := exists_word_wordLength hS g
      cases l with
      | nil => left; rw [List.prod_nil, wordLength_one]; exact Nat.zero_le r
      | cons s ss =>
        right
        refine ⟨(s, ss.prod), ⟨hl s (by simp), ?_⟩, List.prod_cons.symm⟩
        refine (wordLength_le_of_list S fun t ht => hl t (List.mem_cons_of_mem s ht)).trans ?_
        simp only [List.length_cons] at hlen
        omega

private lemma harmonic_tail_unbounded (A : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ A < ∑ M ∈ Finset.Icc 1 N, (M : ℝ) / ((M : ℝ) + 1) ^ 2 := by
  let K : ℕ := ⌊4 * max A 0⌋₊ + 1
  have hKpos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  let block : ℕ → Finset ℕ := fun k => Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)
  have hblock_lb : ∀ k : ℕ, (1 / 4 : ℝ) ≤
      ∑ M ∈ block k, (M : ℝ) / ((M : ℝ) + 1) ^ 2 := fun k => by
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hcard : (block k).card = 2 ^ k := by
      simp only [block, Nat.card_Icc]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      omega
    have hterm : ∀ M ∈ block k, ((2 : ℝ) ^ k) / (2 * (2 : ℝ) ^ k) ^ 2 ≤
        (M : ℝ) / ((M : ℝ) + 1) ^ 2 := fun M hM => by
      rw [Finset.mem_Icc] at hM
      have h1 : (2 : ℝ) ^ k ≤ (M : ℝ) := by exact_mod_cast hM.1
      have h2 : (M : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ k := by
        have hnat : M + 1 ≤ 2 * 2 ^ k := by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
          omega
        exact_mod_cast hnat
      have hd1 : (0 : ℝ) < ((M : ℝ) + 1) ^ 2 := by positivity
      have hd2 : (0 : ℝ) < (2 * (2 : ℝ) ^ k) ^ 2 := by positivity
      calc
        ((2 : ℝ) ^ k) / (2 * (2 : ℝ) ^ k) ^ 2
            ≤ (M : ℝ) / (2 * (2 : ℝ) ^ k) ^ 2 := div_le_div_of_nonneg_right h1 hd2.le
        _ ≤ (M : ℝ) / ((M : ℝ) + 1) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) hd1
                (pow_le_pow_left₀ (by positivity) h2 2)
    have h2kne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    calc
      (1 / 4 : ℝ) = ((2 : ℝ) ^ k) * (((2 : ℝ) ^ k) / (2 * (2 : ℝ) ^ k) ^ 2) := by
            field_simp [h2kne]; ring
      _ = ∑ _M ∈ block k, ((2 : ℝ) ^ k) / (2 * (2 : ℝ) ^ k) ^ 2 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ M ∈ block k, (M : ℝ) / ((M : ℝ) + 1) ^ 2 := Finset.sum_le_sum hterm
  let U : Finset ℕ := (Finset.Icc 1 K).biUnion block
  have hsub : U ⊆ Finset.Icc 1 (2 ^ (K + 1)) := by
    intro M hM
    obtain ⟨k, hk, hMk⟩ := Finset.mem_biUnion.1 hM
    rw [Finset.mem_Icc] at hk hMk ⊢
    have h1 : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hk.1)
    have h2 : 2 ^ (k + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) block := by
    intro a _ b _ hne
    change Disjoint (block a) (block b)
    rw [Finset.disjoint_left]
    intro M hMa hMb
    rw [Finset.mem_Icc] at hMa hMb
    rcases lt_or_gt_of_ne hne with hab | hab
    · have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt hab)
      have h2 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ 2 (by omega)
      omega
    · have h1 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (Nat.succ_le_of_lt hab)
      have h2 : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ 2 (by omega)
      omega
  have hU_lb : (K : ℝ) * (1 / 4) ≤ ∑ M ∈ U, (M : ℝ) / ((M : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_biUnion hdisj]
    have hcardK : (Finset.Icc 1 K).card = K := by rw [Nat.card_Icc]; omega
    calc
      (K : ℝ) * (1 / 4) = ∑ _k ∈ Finset.Icc 1 K, (1 / 4 : ℝ) := by
            rw [Finset.sum_const, hcardK, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ M ∈ block k, (M : ℝ) / ((M : ℝ) + 1) ^ 2 :=
            Finset.sum_le_sum fun k _ => hblock_lb k
  refine ⟨2 ^ (K + 1), Nat.one_le_pow _ 2 (by omega), ?_⟩
  have hgt : 4 * max A 0 < (K : ℝ) := by
    simp only [K]; push_cast; exact Nat.lt_floor_add_one (4 * max A 0)
  have hA : A ≤ max A 0 := le_max_left A 0
  have htot : ∑ M ∈ U, (M : ℝ) / ((M : ℝ) + 1) ^ 2 ≤
      ∑ M ∈ Finset.Icc (1 : ℕ) (2 ^ (K + 1)), (M : ℝ) / ((M : ℝ) + 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun M _ _ =>
      div_nonneg (Nat.cast_nonneg M) (sq_nonneg _)
  linarith

private lemma quadraticGrowth_not_coboundary {G : Type u} [Group G] {S : Finset G}
    (hS : IsSymmGenSet S) (hgrowth : HasQuadraticGrowth S)
    {q : G → ℝ} (hq_cq : IsCoarseQuotient (rightWordDist S) q) (hq : IsCocycleBounded q)
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) (R : GNSRepresentation ν) :
    ¬ IsCoboundaryInGNS R (coarseCocycle q hq) := by
  let _ : DecidableEq G := Classical.decEq G
  let _ : NormedAddCommGroup R.H := R.instNormed
  let _ : InnerProductSpace ℝ R.H := R.instInner
  rintro ⟨ξ, hξ⟩
  obtain ⟨C, hC, hCball⟩ := hgrowth
  obtain ⟨K, hK, hcq⟩ := hq_cq
  obtain ⟨T, hT, hTspec⟩ := hcq (K + 1) (by linarith)
  let t₀ : ℕ := ⌊T⌋₊ + 1
  have ht0_ge : T ≤ (t₀ : ℝ) := le_of_lt (by simp only [t₀]; push_cast
                                             exact Nat.lt_floor_add_one T)
  have hstep_one : ∀ x : G, ∃ s ∈ wordBall S t₀, 1 ≤ coarseCocycle q hq s x := by
    intro x
    obtain ⟨y, hdy, hqy⟩ := (hTspec x).2 (q x - (K + 1)) (by
      rw [show q x - (K + 1) - q x = -(K + 1) by ring, abs_neg, abs_of_pos (by linarith)])
    refine ⟨x * y⁻¹, (mem_wordBall_iff hS t₀ _).2 ?_, ?_⟩
    · have hinv : (x * y⁻¹)⁻¹ = y * x⁻¹ := by group
      rw [← wordLength_inv hS, hinv]
      exact Nat.cast_le.1 (hdy.trans ht0_ge)
    · have hmul : (x * y⁻¹)⁻¹ * x = y := by group
      rw [coarseCocycle_apply, hmul]
      linarith [(abs_le.1 hqy).1]
  let C₁ : ℝ := 2 * C * (5 * (t₀ : ℝ) + 1) ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  have hball_bd : ∀ M : ℕ, 1 ≤ M →
      ((wordBall S ((4 * M + 1) * t₀)).card : ℝ) ≤ (C₁ / 2) * ((M : ℝ) + 1) ^ 2 := by
    intro M hM
    have h1 := hCball ((4 * M + 1) * t₀) (wordBall S ((4 * M + 1) * t₀))
      (fun g hg => (mem_wordBall_iff hS _ g).1 hg)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlin : ((((4 * M + 1) * t₀ : ℕ) : ℝ) + 1) ≤ (5 * (t₀ : ℝ) + 1) * ((M : ℝ) + 1) := by
      push_cast
      nlinarith [show (0 : ℝ) ≤ (t₀ : ℝ) by positivity]
    calc
      ((wordBall S ((4 * M + 1) * t₀)).card : ℝ)
          ≤ C * ((((4 * M + 1) * t₀ : ℕ) : ℝ) + 1) ^ 2 := h1
      _ ≤ C * ((5 * (t₀ : ℝ) + 1) * ((M : ℝ) + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlin 2) hC.le
      _ = (C₁ / 2) * ((M : ℝ) + 1) ^ 2 := by simp only [C₁]; ring
  let Bbound : ℝ := 2 * (‖ξ‖ ^ 2 + 1)
  obtain ⟨N, hN1, hNgt⟩ := harmonic_tail_unbounded (C₁ * Bbound)
  let η : ℝ := 1 / (C₁ * ((N : ℝ) + 1) ^ 2)
  have hη_pos : 0 < η := by positivity
  let B₀ := wordBall S t₀
  let δ : ℝ := min 1 (1 / (4 * ((B₀.card : ℝ) + 1) * (1 / η + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_sq : 16 * (B₀.card : ℝ) * δ ^ 2 ≤ η := by
    have hd_le : δ ≤ 1 / (4 * ((B₀.card : ℝ) + 1) * (1 / η + 1)) := min_le_right _ _
    have hprod : 4 * ((B₀.card : ℝ) + 1) * δ ≤ 1 / (1 / η + 1) := by
      have hpos : (0 : ℝ) < 4 * ((B₀.card : ℝ) + 1) := by positivity
      have hpos2 : (0 : ℝ) < 1 / η + 1 := by positivity
      calc
        4 * ((B₀.card : ℝ) + 1) * δ
            ≤ 4 * ((B₀.card : ℝ) + 1) * (1 / (4 * ((B₀.card : ℝ) + 1) * (1 / η + 1))) :=
              mul_le_mul_of_nonneg_left hd_le hpos.le
        _ = 1 / (1 / η + 1) := by field_simp [hpos.ne', hpos2.ne']
    have hle_eta : 1 / (1 / η + 1) ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      have : η * (1 / η) = 1 := mul_one_div_cancel hη_pos.ne'
      linarith
    have hle_one : 1 / (1 / η + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show (0 : ℝ) ≤ 1 / η by positivity]
    have hp1 : 4 * ((B₀.card : ℝ) + 1) * δ ≤ η := hprod.trans hle_eta
    have hp2 : 4 * δ ≤ 1 := by
      have hbc : (0 : ℝ) ≤ (B₀.card : ℝ) := Nat.cast_nonneg B₀.card
      have : 4 * δ ≤ 4 * ((B₀.card : ℝ) + 1) * δ := by nlinarith
      exact this.trans (hprod.trans hle_one)
    calc
      16 * (B₀.card : ℝ) * δ ^ 2
          ≤ (4 * ((B₀.card : ℝ) + 1) * δ) * (4 * δ) := by
            nlinarith [sq_nonneg δ]
      _ ≤ η * 1 := mul_le_mul hp1 hp2 (by positivity) hη_pos.le
      _ = η := mul_one η
  obtain ⟨y, ⟨f, rfl⟩, hfy⟩ := Metric.mem_closure_iff.1 (R.dense_embed ξ) δ hδ_pos
  rw [dist_eq_norm] at hfy
  have hf_sq : ν (pointwiseMul f f) ≤ Bbound := by
    rw [← gns_norm_embed_sq R]
    have hnf : ‖R.embed f‖ ≤ ‖ξ‖ + 1 := by
      have h1 : ‖R.embed f‖ ≤ ‖ξ‖ + ‖R.embed f - ξ‖ := by
        simpa using norm_add_le ξ (R.embed f - ξ)
      rw [norm_sub_rev] at h1
      linarith
    have hsq1 : ‖R.embed f‖ ^ 2 ≤ (‖ξ‖ + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnf 2
    nlinarith [sq_nonneg (‖ξ‖ - 1)]
  let err : G → BoundedFunc G := fun s => coarseCocycle q hq s - (f - leftShift s f)
  have herr_sq : ∀ s : G, ν (pointwiseMul (err s) (err s)) ≤ 4 * δ ^ 2 := fun s => by
    rw [← gns_norm_embed_sq R]
    have hemb : R.embed (err s) = (ξ - R.embed f) - R.act s (ξ - R.embed f) := by
      simp only [err, map_sub, R.act_embed, hξ s]
      abel
    have hn : ‖R.embed (err s)‖ ≤ 2 * δ := by
      rw [hemb]
      calc
        ‖(ξ - R.embed f) - R.act s (ξ - R.embed f)‖
            ≤ ‖ξ - R.embed f‖ + ‖R.act s (ξ - R.embed f)‖ := norm_sub_le _ _
        _ = 2 * ‖ξ - R.embed f‖ := by rw [(R.act s).norm_map]; ring
        _ ≤ 2 * δ := by linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by ring)
  let bad : G → Prop := fun x => ∃ s ∈ B₀, (1 / 2 : ℝ) ≤ |err s x|
  let _ : DecidablePred bad := Classical.decPred bad
  let wInd : BoundedFunc G := mkBounded (fun x => if bad x then 1 else 0) 1
    (fun x => by split_ifs <;> norm_num)
  have hw_le : ν wInd ≤ η := by
    have hpt : ∀ x : G, wInd x ≤
        ((4 : ℝ) • ∑ s ∈ B₀, pointwiseMul (err s) (err s)) x := fun x => by
      simp only [wInd, mkBounded, mk_boundedFunc_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, finset_sum_boundedFunc_apply, pointwiseMul_apply]
      by_cases hx : bad x
      · rw [if_pos hx]
        obtain ⟨s₀, hs₀, hge⟩ := hx
        have hterm : (1 / 4 : ℝ) ≤ err s₀ x * err s₀ x := by
          have : (1 / 2 : ℝ) ^ 2 ≤ |err s₀ x| ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
          rw [sq_abs, sq] at this
          linarith
        have hsum : err s₀ x * err s₀ x ≤ ∑ s ∈ B₀, err s x * err s x :=
          Finset.single_le_sum (fun s _ => mul_self_nonneg (err s x)) hs₀
        linarith
      · rw [if_neg hx]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => mul_self_nonneg _)
    calc
      ν wInd ≤ ν ((4 : ℝ) • ∑ s ∈ B₀, pointwiseMul (err s) (err s)) := mean_mono hν hpt
      _ = 4 * ∑ s ∈ B₀, ν (pointwiseMul (err s) (err s)) := by
            rw [map_smul, smul_eq_mul, map_sum]
      _ ≤ 4 * ∑ _s ∈ B₀, 4 * δ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => herr_sq s) (by norm_num)
      _ = 16 * (B₀.card : ℝ) * δ ^ 2 := by simp; ring
      _ ≤ η := hδ_sq
  let uInd : ℕ → BoundedFunc G := fun M =>
    mkBounded (fun x => if (M : ℝ) < |f x| then 1 else 0) 1
      (fun x => by split_ifs <;> norm_num)
  have hu_lb : ∀ M ∈ Finset.Icc 1 N,
      1 / (C₁ * ((M : ℝ) + 1) ^ 2) ≤ ν (uInd M) := by
    intro M hM
    rw [Finset.mem_Icc] at hM
    have hescape : ∀ (k : ℕ) (x : G),
        (∃ j ≤ k, ∃ g ∈ wordBall S (j * t₀), (M : ℝ) < |f (g⁻¹ * x)| ∨ bad (g⁻¹ * x)) ∨
        (∃ g ∈ wordBall S (k * t₀), f (g⁻¹ * x) ≤ f x - (k : ℝ) / 2) := by
      intro k
      induction k with
      | zero =>
        intro x
        right
        exact ⟨1, (mem_wordBall_iff hS (0 * t₀) 1).2 (by rw [wordLength_one]; omega), by simp⟩
      | succ k ih =>
        intro x
        rcases ih x with ⟨j, hj, g, hg, hhit⟩ | ⟨g, hg, hdrop⟩
        · exact Or.inl ⟨j, Nat.le_succ_of_le hj, g, hg, hhit⟩
        · by_cases hhit : (M : ℝ) < |f (g⁻¹ * x)| ∨ bad (g⁻¹ * x)
          · exact Or.inl ⟨k, Nat.le_succ k, g, hg, hhit⟩
          · right
            have hnbad : ¬ bad (g⁻¹ * x) := fun hb => hhit (Or.inr hb)
            obtain ⟨s, hs, hs1⟩ := hstep_one (g⁻¹ * x)
            have herr_lt : |err s (g⁻¹ * x)| < 1 / 2 :=
              lt_of_not_ge fun hge => hnbad ⟨s, hs, hge⟩
            have hdiff : 1 / 2 ≤ f (g⁻¹ * x) - f (s⁻¹ * (g⁻¹ * x)) := by
              have h1 := (abs_le.1 herr_lt.le).2
              change coarseCocycle q hq s (g⁻¹ * x) -
                (f (g⁻¹ * x) - f (s⁻¹ * (g⁻¹ * x))) ≤ 1 / 2 at h1
              linarith
            refine ⟨g * s, (mem_wordBall_iff hS ((k + 1) * t₀) (g * s)).2 ?_, ?_⟩
            · have hg' := (mem_wordBall_iff hS (k * t₀) g).1 hg
              have hs' := (mem_wordBall_iff hS t₀ s).1 hs
              calc
                wordLength S (g * s) ≤ wordLength S g + wordLength S s :=
                  wordLength_mul_le hS g s
                _ ≤ k * t₀ + t₀ := Nat.add_le_add hg' hs'
                _ = (k + 1) * t₀ := by ring
            · have hmul : (g * s)⁻¹ * x = s⁻¹ * (g⁻¹ * x) := by group
              rw [hmul, Nat.cast_add, Nat.cast_one]
              linarith
    let Br := wordBall S ((4 * M + 1) * t₀)
    have hcov : ∀ x : G, 1 ≤ (∑ g ∈ Br, leftShift g (uInd M + wInd)) x := fun x => by
      have hhit : ∃ g ∈ Br, (M : ℝ) < |f (g⁻¹ * x)| ∨ bad (g⁻¹ * x) := by
        rcases hescape (4 * M + 1) x with ⟨j, hj, g, hg, hh⟩ | ⟨g, hg, hdrop⟩
        · refine ⟨g, (mem_wordBall_iff hS _ g).2
            (((mem_wordBall_iff hS _ g).1 hg).trans (Nat.mul_le_mul_right t₀ hj)), hh⟩
        · by_cases hx : (M : ℝ) < |f x|
          · exact ⟨1, (mem_wordBall_iff hS _ 1).2 (by rw [wordLength_one]; omega),
              Or.inl (by simpa using hx)⟩
          · by_cases hy : (M : ℝ) < |f (g⁻¹ * x)|
            · exact ⟨g, hg, Or.inl hy⟩
            · exfalso
              have hx1 := (abs_le.1 (le_of_not_gt hx)).2
              have hy1 := (abs_le.1 (le_of_not_gt hy)).1
              push_cast at hdrop
              linarith
      obtain ⟨g₀, hg₀, hcond⟩ := hhit
      rw [finset_sum_boundedFunc_apply]
      have hnn : ∀ g : G, 0 ≤ leftShift g (uInd M + wInd) x := fun g => by
        simp only [leftShift_apply, lp.coeFn_add, Pi.add_apply, uInd, wInd, mkBounded]
        split_ifs <;> norm_num
      have h1 : 1 ≤ leftShift g₀ (uInd M + wInd) x := by
        simp only [leftShift_apply, lp.coeFn_add, Pi.add_apply, uInd, wInd, mkBounded]
        rcases hcond with hc | hc
        · rw [if_pos hc]; split_ifs <;> norm_num
        · rw [if_pos hc]; split_ifs <;> norm_num
      exact h1.trans (Finset.single_le_sum (fun g _ => hnn g) hg₀)
    have h1le : (1 : ℝ) ≤ (Br.card : ℝ) * (ν (uInd M) + ν wInd) := by
      have hm := mean_mono hν (f := constOne G) hcov
      rw [hν.2.1, map_sum] at hm
      simp only [hν.2.2, map_add, Finset.sum_const, nsmul_eq_mul] at hm
      exact hm
    have hsum_nn : 0 ≤ ν (uInd M) + ν wInd :=
      add_nonneg (hν.1 _ fun x => by simp [uInd, mkBounded]; split_ifs <;> norm_num)
        (hν.1 _ fun x => by simp [wInd, mkBounded]; split_ifs <;> norm_num)
    have h1le' : (1 : ℝ) ≤ ((C₁ / 2) * ((M : ℝ) + 1) ^ 2) * (ν (uInd M) + η) :=
      h1le.trans ((mul_le_mul_of_nonneg_right (hball_bd M hM.1) hsum_nn).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    have hdenom : (0 : ℝ) < C₁ * ((M : ℝ) + 1) ^ 2 := by positivity
    have h2div : 2 / (C₁ * ((M : ℝ) + 1) ^ 2) ≤ ν (uInd M) + η := by
      rw [div_le_iff₀ hdenom]
      linarith
    have heta_le : η ≤ 1 / (C₁ * ((M : ℝ) + 1) ^ 2) := by
      refine one_div_le_one_div_of_le hdenom (mul_le_mul_of_nonneg_left ?_ hC₁_pos.le)
      have hMNr : (M : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hM.2 1
      exact pow_le_pow_left₀ (by positivity) hMNr 2
    have hsplit_2 : 2 / (C₁ * ((M : ℝ) + 1) ^ 2) =
        1 / (C₁ * ((M : ℝ) + 1) ^ 2) + 1 / (C₁ * ((M : ℝ) + 1) ^ 2) := by ring
    linarith
  have hsum_nat_sq : ∀ k : ℕ, ∑ M ∈ Finset.Icc 1 k, M ≤ k ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      nlinarith
  have hpt_f2 : ∀ x : G, (∑ M ∈ Finset.Icc 1 N, (M : ℝ) • uInd M) x ≤
      pointwiseMul f f x := fun x => by
    rw [finset_sum_boundedFunc_apply, pointwiseMul_apply]
    let k : ℕ := ⌊|f x|⌋₊
    have hsub_sum : ∑ M ∈ Finset.Icc 1 N, ((M : ℝ) • uInd M) x ≤
        ∑ M ∈ Finset.Icc 1 k, (M : ℝ) := by
      have hrew : ∑ M ∈ Finset.Icc 1 N, ((M : ℝ) • uInd M) x =
          ∑ M ∈ (Finset.Icc 1 N).filter (fun M : ℕ => (M : ℝ) < |f x|), (M : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun M _ => ?_
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, uInd, mkBounded]
        split_ifs <;> ring
      rw [hrew]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
      intro M hM
      rw [Finset.mem_filter, Finset.mem_Icc] at hM
      exact Finset.mem_Icc.2 ⟨hM.1.1, Nat.le_floor hM.2.le⟩
    have hkle : (k : ℝ) ≤ |f x| := Nat.floor_le (abs_nonneg (f x))
    calc
      ∑ M ∈ Finset.Icc 1 N, ((M : ℝ) • uInd M) x
          ≤ ∑ M ∈ Finset.Icc 1 k, (M : ℝ) := hsub_sum
      _ ≤ (k : ℝ) ^ 2 := by
            have hcast : ((∑ M ∈ Finset.Icc 1 k, M : ℕ) : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) :=
              Nat.cast_le.2 (hsum_nat_sq k)
            simpa using hcast
      _ ≤ |f x| ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkle 2
      _ = f x * f x := by rw [sq_abs, sq]
  have hchain : (1 / C₁) * ∑ M ∈ Finset.Icc 1 N, (M : ℝ) / ((M : ℝ) + 1) ^ 2 ≤ Bbound := by
    calc
      (1 / C₁) * ∑ M ∈ Finset.Icc 1 N, (M : ℝ) / ((M : ℝ) + 1) ^ 2
          = ∑ M ∈ Finset.Icc 1 N, (M : ℝ) * (1 / (C₁ * ((M : ℝ) + 1) ^ 2)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun M _ => by
              have hd : ((M : ℝ) + 1) ^ 2 ≠ 0 := by positivity
              field_simp [hC₁_pos.ne', hd]
      _ ≤ ∑ M ∈ Finset.Icc 1 N, (M : ℝ) * ν (uInd M) :=
            Finset.sum_le_sum fun M hM =>
              mul_le_mul_of_nonneg_left (hu_lb M hM) (Nat.cast_nonneg M)
      _ = ν (∑ M ∈ Finset.Icc 1 N, (M : ℝ) • uInd M) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun M _ => by rw [map_smul, smul_eq_mul]
      _ ≤ ν (pointwiseMul f f) := mean_mono hν hpt_f2
      _ ≤ Bbound := hf_sq
  have hmul := mul_le_mul_of_nonneg_left hchain hC₁_pos.le
  rw [← mul_assoc, mul_one_div_cancel hC₁_pos.ne', one_mul] at hmul
  linarith

/-! ### Positive converse II: finitely generated commutative groups and `ℤ` -/

private def IsPartialMean {G : Type u} [Group G] (T : Finset G)
    (μ : BoundedFunc G →ₗ[ℝ] ℝ) : Prop :=
  (∀ f : BoundedFunc G, (∀ x : G, 0 ≤ f x) → 0 ≤ μ f) ∧
  μ (constOne G) = 1 ∧
  ∀ t ∈ T, ∀ f : BoundedFunc G, μ (leftShift t f) = μ f

private lemma partialMean_abs_le_norm {G : Type u} [Group G] {T : Finset G}
    {μ : BoundedFunc G →ₗ[ℝ] ℝ} (hμ : IsPartialMean T μ) (f : BoundedFunc G) :
    |μ f| ≤ ‖f‖ := by
  have hub : μ f ≤ ‖f‖ := by
    have h1 : 0 ≤ μ (‖f‖ • constOne G - f) := hμ.1 _ fun x => by
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        constOne_apply, mul_one]
      exact sub_nonneg.2 (le_trans (le_abs_self _) (boundedFunc_abs_le_norm f x))
    rw [map_sub, map_smul, smul_eq_mul, hμ.2.1, mul_one] at h1
    linarith
  have hlb : -‖f‖ ≤ μ f := by
    have h1 : 0 ≤ μ (f + ‖f‖ • constOne G) := hμ.1 _ fun x => by
      simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        constOne_apply, mul_one]
      linarith [(abs_le.1 (boundedFunc_abs_le_norm f x)).1]
    rw [map_add, map_smul, smul_eq_mul, hμ.2.1, mul_one] at h1
    linarith
  exact abs_le.2 ⟨hlb, hub⟩

private lemma partialMean_extend_comm {G : Type u} [CommGroup G] [DecidableEq G]
    {T : Finset G} {μ : BoundedFunc G →ₗ[ℝ] ℝ} (hμ : IsPartialMean T μ)
    (t : G) {q : G → ℝ} (hq : IsCocycleBounded q) {s : G} (hs : s ∈ T) :
    ∃ ν : BoundedFunc G →ₗ[ℝ] ℝ,
      IsPartialMean (insert t T) ν ∧
      ν (coarseCocycle q hq s) = μ (coarseCocycle q hq s) := by
  let ψ : ℕ → WeakDual ℝ (BoundedFunc G) := fun n =>
    LinearMap.mkContinuous
      { toFun := fun f => (((n + 1 : ℕ) : ℝ)⁻¹) *
          ∑ k ∈ Finset.range (n + 1), μ (leftShift (t ^ k) f)
        map_add' := fun f g => by
          simp only [leftShift_add, map_add, Finset.sum_add_distrib, mul_add]
        map_smul' := fun c f => by
          change (((n + 1 : ℕ) : ℝ)⁻¹) *
            ∑ k ∈ Finset.range (n + 1), μ (leftShift (t ^ k) (c • f)) =
            c * ((((n + 1 : ℕ) : ℝ)⁻¹) *
              ∑ k ∈ Finset.range (n + 1), μ (leftShift (t ^ k) f))
          simp only [leftShift_smul, map_smul, smul_eq_mul, ← Finset.mul_sum]
          ring }
      1 fun f => by
        rw [one_mul, Real.norm_eq_abs]
        change |(((n + 1 : ℕ) : ℝ)⁻¹) *
          ∑ k ∈ Finset.range (n + 1), μ (leftShift (t ^ k) f)| ≤ ‖f‖
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
        rw [abs_mul, abs_of_pos (inv_pos.2 hpos)]
        have hsum : |∑ k ∈ Finset.range (n + 1), μ (leftShift (t ^ k) f)| ≤
            ((n + 1 : ℕ) : ℝ) * ‖f‖ := by
          calc
            |∑ k ∈ Finset.range (n + 1), μ (leftShift (t ^ k) f)|
                ≤ ∑ k ∈ Finset.range (n + 1), |μ (leftShift (t ^ k) f)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (n + 1), ‖f‖ :=
                  Finset.sum_le_sum fun k _ => (partialMean_abs_le_norm hμ _).trans
                    (boundedFunc_norm_le _ (norm_nonneg f) fun x =>
                      boundedFunc_abs_le_norm f _)
            _ = ((n + 1 : ℕ) : ℝ) * ‖f‖ := by simp
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpos.le)).trans_eq
          (inv_mul_cancel_left₀ hpos.ne' ‖f‖)
  have hpolar : ∀ n : ℕ, ψ n ∈ WeakDual.polar ℝ (Metric.closedBall (0 : BoundedFunc G) 1) := by
    intro n f hf
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    have h1 : ‖(ψ n) f‖ ≤ 1 * ‖f‖ := (ContinuousLinearMap.le_opNorm (ψ n) f).trans
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f))
    exact h1.trans (by linarith)
  have hK : IsCompact (WeakDual.polar ℝ (Metric.closedBall (0 : BoundedFunc G) 1)) :=
    WeakDual.isCompact_polar ℝ (Metric.closedBall_mem_nhds (0 : BoundedFunc G) zero_lt_one)
  obtain ⟨φ, _, hcl⟩ := hK.exists_mapClusterPt (f := (Filter.atTop : Filter ℕ))
    (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall hpolar)))
  refine ⟨(WeakDual.toStrongDual φ).toLinearMap, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro f hf
    refine mapClusterPt_ge_of_forall (mapClusterPt_comp hcl (WeakDual.eval_continuous f)) fun n =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hμ.1 _ fun x => hf _)
  · refine mapClusterPt_real_eq_of_tendsto
      (mapClusterPt_comp hcl (WeakDual.eval_continuous (constOne G))) ?_
    have heq : (fun n : ℕ => ψ n (constOne G)) = fun _ => (1 : ℝ) := by
      ext n
      have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      change (((n + 1 : ℕ) : ℝ)⁻¹) *
        ∑ k ∈ Finset.range (n + 1), μ (leftShift (t ^ k) (constOne G)) = 1
      simp only [leftShift_constOne, hμ.2.1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      exact inv_mul_cancel₀ (by exact_mod_cast hpos)
    rw [heq]; exact tendsto_const_nhds
  · intro u hu f
    rw [Finset.mem_insert] at hu
    have hsub_c : Continuous fun w : WeakDual ℝ (BoundedFunc G) => w (leftShift u f) - w f :=
      (WeakDual.eval_continuous (leftShift u f)).sub (WeakDual.eval_continuous f)
    have hcl_d := mapClusterPt_comp hcl hsub_c
    rcases hu with rfl | huT
    · have ht0 : Filter.Tendsto (fun n : ℕ => ψ n (leftShift u f) - ψ n f)
          Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (a := fun n : ℕ => (2 * ‖f‖) * (((n + 1 : ℕ) : ℝ)⁻¹))
          (fun n => ?_) ?_
        · rw [Real.norm_eq_abs]
          have htel : ψ n (leftShift u f) - ψ n f =
              (((n + 1 : ℕ) : ℝ)⁻¹) * (μ (leftShift (u ^ (n + 1)) f) - μ f) := by
            change (((n + 1 : ℕ) : ℝ)⁻¹) *
                (∑ k ∈ Finset.range (n + 1), μ (leftShift (u ^ k) (leftShift u f))) -
              (((n + 1 : ℕ) : ℝ)⁻¹) *
                (∑ k ∈ Finset.range (n + 1), μ (leftShift (u ^ k) f)) = _
            have hrew : ∀ k : ℕ, leftShift (u ^ k) (leftShift u f) = leftShift (u ^ (k + 1)) f :=
              fun k => by rw [pow_succ, leftShift_mul]
            simp_rw [hrew]
            have htel_sum : (∑ k ∈ Finset.range (n + 1), μ (leftShift (u ^ (k + 1)) f)) -
                (∑ k ∈ Finset.range (n + 1), μ (leftShift (u ^ k) f)) =
                μ (leftShift (u ^ (n + 1)) f) - μ (leftShift (u ^ 0) f) :=
              by
                have hsr := Finset.sum_range_sub (fun k => μ (leftShift (u ^ k) f)) (n + 1)
                simpa [Finset.sum_sub_distrib] using hsr
            rw [← mul_sub, htel_sum, pow_zero, leftShift_one]
          rw [htel, abs_mul, abs_of_pos (by positivity)]
          have h1 : |μ (leftShift (u ^ (n + 1)) f)| ≤ ‖f‖ :=
            (partialMean_abs_le_norm hμ _).trans
              (boundedFunc_norm_le _ (norm_nonneg f) fun x => boundedFunc_abs_le_norm f _)
          have h2 : |μ f| ≤ ‖f‖ := partialMean_abs_le_norm hμ f
          have h3 : |μ (leftShift (u ^ (n + 1)) f) - μ f| ≤ 2 * ‖f‖ := by
            linarith [abs_sub (μ (leftShift (u ^ (n + 1)) f)) (μ f)]
          calc
            (((n + 1 : ℕ) : ℝ)⁻¹) * |μ (leftShift (u ^ (n + 1)) f) - μ f|
                ≤ (((n + 1 : ℕ) : ℝ)⁻¹) * (2 * ‖f‖) :=
                  mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = (2 * ‖f‖) * (((n + 1 : ℕ) : ℝ)⁻¹) := mul_comm _ _
        · simpa [mul_zero] using
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul
              (2 * ‖f‖)
      exact sub_eq_zero.1 (mapClusterPt_real_eq_of_tendsto hcl_d ht0)
    · have heq : (fun n : ℕ => ψ n (leftShift u f) - ψ n f) = fun _ => (0 : ℝ) := by
        ext n
        change (((n + 1 : ℕ) : ℝ)⁻¹) *
            (∑ k ∈ Finset.range (n + 1), μ (leftShift (t ^ k) (leftShift u f))) -
          (((n + 1 : ℕ) : ℝ)⁻¹) *
            (∑ k ∈ Finset.range (n + 1), μ (leftShift (t ^ k) f)) = 0
        have hcomm : ∀ k : ℕ, μ (leftShift (t ^ k) (leftShift u f)) =
            μ (leftShift (t ^ k) f) := fun k => by
          rw [← leftShift_mul, mul_comm, leftShift_mul, hμ.2.2 u huT]
        simp_rw [hcomm, sub_self]
      rw [heq] at hcl_d
      exact sub_eq_zero.1 (mapClusterPt_real_eq_of_tendsto hcl_d tendsto_const_nhds)
  · have hpres : ∀ k : ℕ, μ (leftShift (t ^ k) (coarseCocycle q hq s)) =
        μ (coarseCocycle q hq s) := fun k => by
      have hid : leftShift (t ^ k) (coarseCocycle q hq s) - coarseCocycle q hq s =
          leftShift s (coarseCocycle q hq (t ^ k)) - coarseCocycle q hq (t ^ k) := by
        ext x
        simp only [lp.coeFn_sub, Pi.sub_apply, leftShift_apply, coarseCocycle_apply]
        have hc : s⁻¹ * ((t ^ k)⁻¹ * x) = (t ^ k)⁻¹ * (s⁻¹ * x) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm s⁻¹]
        rw [hc]
        ring
      have hm := congrArg μ hid
      rw [map_sub, map_sub, hμ.2.2 s hs, sub_self] at hm
      exact sub_eq_zero.1 hm
    refine mapClusterPt_real_eq_of_tendsto
      (mapClusterPt_comp hcl (WeakDual.eval_continuous (coarseCocycle q hq s))) ?_
    have heq : (fun n : ℕ => ψ n (coarseCocycle q hq s)) =
        fun _ => μ (coarseCocycle q hq s) := by
      ext n
      have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      change (((n + 1 : ℕ) : ℝ)⁻¹) *
        ∑ k ∈ Finset.range (n + 1), μ (leftShift (t ^ k) (coarseCocycle q hq s)) = _
      simp only [hpres, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (by exact_mod_cast hpos) _
    rw [heq]; exact tendsto_const_nhds

private lemma abelian_mean_from_drift {G : Type u} [CommGroup G] {S : Finset G}
    (hS : IsSymmGenSet S) {q : G → ℝ} (hq : IsCocycleBounded q)
    {s : G} (hs : s ∈ S) {ε : ℝ} (hε : 0 < ε)
    (hdrift : ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 1 ≤ n ∧
      ∃ x : G, ε * (n : ℝ) ≤ |q x - q ((s⁻¹) ^ n * x)|) :
    ∃ ν : BoundedFunc G →ₗ[ℝ] ℝ, IsInvariantMean ν ∧ ε ≤ |meanCharacter ν q hq s| := by
  let _ : DecidableEq G := Classical.decEq G
  have hseq : ∀ k : ℕ, ∃ p : ℕ × G, k + 1 ≤ p.1 ∧
      ε * (p.1 : ℝ) ≤ |q p.2 - q ((s⁻¹) ^ p.1 * p.2)| := fun k => by
    obtain ⟨n, hn, _, x, hx⟩ := hdrift (k + 1)
    exact ⟨(n, x), hn, hx⟩
  choose p hp using hseq
  let ψ : ℕ → WeakDual ℝ (BoundedFunc G) := fun k =>
    LinearMap.mkContinuous
      { toFun := fun f => ((p k).1 : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (p k).1, f ((s⁻¹) ^ j * (p k).2)
        map_add' := fun f g => by
          simp only [lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib, mul_add]
        map_smul' := fun c f => by
          change ((p k).1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (p k).1, c * f ((s⁻¹) ^ j * (p k).2) =
            c * (((p k).1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (p k).1, f ((s⁻¹) ^ j * (p k).2))
          rw [← Finset.mul_sum]; ring }
      1 fun f => by
        rw [one_mul, Real.norm_eq_abs]
        change |((p k).1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (p k).1, f ((s⁻¹) ^ j * (p k).2)| ≤ ‖f‖
        have hpos : (0 : ℝ) < ((p k).1 : ℝ) := Nat.cast_pos.2 (by linarith [(hp k).1])
        rw [abs_mul, abs_of_pos (inv_pos.2 hpos)]
        have hsum : |∑ j ∈ Finset.range (p k).1, f ((s⁻¹) ^ j * (p k).2)| ≤
            ((p k).1 : ℝ) * ‖f‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun j _ =>
              boundedFunc_abs_le_norm f ((s⁻¹) ^ j * (p k).2)).trans_eq (by simp))
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hpos.le)).trans_eq
          (inv_mul_cancel_left₀ hpos.ne' ‖f‖)
  have hpolar : ∀ k : ℕ, ψ k ∈ WeakDual.polar ℝ (Metric.closedBall (0 : BoundedFunc G) 1) := by
    intro k f hf
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    have h1 : ‖(ψ k) f‖ ≤ 1 * ‖f‖ := (ContinuousLinearMap.le_opNorm (ψ k) f).trans
      (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f))
    exact h1.trans (by linarith)
  have hK : IsCompact (WeakDual.polar ℝ (Metric.closedBall (0 : BoundedFunc G) 1)) :=
    WeakDual.isCompact_polar ℝ (Metric.closedBall_mem_nhds (0 : BoundedFunc G) zero_lt_one)
  obtain ⟨φ₀, _, hcl⟩ := hK.exists_mapClusterPt (f := (Filter.atTop : Filter ℕ))
    (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall hpolar)))
  let μ₀ : BoundedFunc G →ₗ[ℝ] ℝ := (WeakDual.toStrongDual φ₀).toLinearMap
  have hμ₀ : IsPartialMean {s} μ₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      exact mapClusterPt_ge_of_forall (mapClusterPt_comp hcl (WeakDual.eval_continuous f))
        fun k => mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hf _)
    · refine mapClusterPt_real_eq_of_tendsto
        (mapClusterPt_comp hcl (WeakDual.eval_continuous (constOne G))) ?_
      have heq : (fun k : ℕ => ψ k (constOne G)) = fun _ => (1 : ℝ) := by
        ext k
        have hpos : ((p k).1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (hp k).1; omega)
        change ((p k).1 : ℝ)⁻¹ * ∑ _j ∈ Finset.range (p k).1, (1 : ℝ) = 1
        simp [inv_mul_cancel₀ hpos]
      rw [heq]; exact tendsto_const_nhds
    · intro u hu f
      rw [Finset.mem_singleton.1 hu]
      have hcl_d := mapClusterPt_comp hcl
        ((WeakDual.eval_continuous (leftShift s f)).sub (WeakDual.eval_continuous f))
      have ht0 : Filter.Tendsto (fun k : ℕ => ψ k (leftShift s f) - ψ k f)
          Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (a := fun k : ℕ => (2 * ‖f‖) * (((k + 1 : ℕ) : ℝ)⁻¹))
          (fun k => ?_) ?_
        · rw [Real.norm_eq_abs]
          have htel : ψ k (leftShift s f) - ψ k f =
              ((p k).1 : ℝ)⁻¹ * (f ((s⁻¹) ^ (p k).1 * (p k).2) - f (p k).2) := by
            change ((p k).1 : ℝ)⁻¹ *
                (∑ j ∈ Finset.range (p k).1, f (s⁻¹ * ((s⁻¹) ^ j * (p k).2))) -
              ((p k).1 : ℝ)⁻¹ *
                (∑ j ∈ Finset.range (p k).1, f ((s⁻¹) ^ j * (p k).2)) = _
            have hrew : ∀ j : ℕ, s⁻¹ * ((s⁻¹) ^ j * (p k).2) =
                (s⁻¹) ^ (j + 1) * (p k).2 := fun j => by rw [pow_succ', mul_assoc]
            simp_rw [hrew, ← mul_sub]
            have hts := Finset.sum_range_sub (fun j : ℕ => (f : G → ℝ) ((s⁻¹) ^ j * (p k).2))
              (p k).1
            rw [Finset.sum_sub_distrib, pow_zero, one_mul] at hts
            exact congrArg (((p k).1 : ℝ)⁻¹ * ·) hts
          have hpos : (0 : ℝ) < ((p k).1 : ℝ) :=
            Nat.cast_pos.2 (by have := (hp k).1; omega)
          rw [htel, abs_mul, abs_of_pos (inv_pos.2 hpos)]
          have hd : |f ((s⁻¹) ^ (p k).1 * (p k).2) - f (p k).2| ≤ 2 * ‖f‖ := by
            linarith [abs_sub (f ((s⁻¹) ^ (p k).1 * (p k).2)) (f (p k).2),
              boundedFunc_abs_le_norm f ((s⁻¹) ^ (p k).1 * (p k).2),
              boundedFunc_abs_le_norm f (p k).2]
          have hinv : ((p k).1 : ℝ)⁻¹ ≤ (((k + 1 : ℕ) : ℝ)⁻¹) :=
            inv_anti₀ (by positivity) (Nat.cast_le.2 (hp k).1)
          calc
            ((p k).1 : ℝ)⁻¹ * |f ((s⁻¹) ^ (p k).1 * (p k).2) - f (p k).2|
                ≤ (((k + 1 : ℕ) : ℝ)⁻¹) * (2 * ‖f‖) :=
                  mul_le_mul hinv hd (abs_nonneg _) (by positivity)
            _ = (2 * ‖f‖) * (((k + 1 : ℕ) : ℝ)⁻¹) := mul_comm _ _
        · simpa [mul_zero] using
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul
              (2 * ‖f‖)
      exact sub_eq_zero.1 (mapClusterPt_real_eq_of_tendsto hcl_d ht0)
  have hμ₀_ge : ε ≤ |μ₀ (coarseCocycle q hq s)| := by
    have hcont : Continuous fun w : WeakDual ℝ (BoundedFunc G) => |w (coarseCocycle q hq s)| :=
      continuous_abs.comp (WeakDual.eval_continuous (coarseCocycle q hq s))
    refine mapClusterPt_ge_of_forall (mapClusterPt_comp hcl hcont) fun k => ?_
    have htel : ψ k (coarseCocycle q hq s) =
        ((p k).1 : ℝ)⁻¹ * (q (p k).2 - q ((s⁻¹) ^ (p k).1 * (p k).2)) := by
      change ((p k).1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (p k).1,
        (q ((s⁻¹) ^ j * (p k).2) - q (s⁻¹ * ((s⁻¹) ^ j * (p k).2))) = _
      have hrew : ∀ j : ℕ, s⁻¹ * ((s⁻¹) ^ j * (p k).2) = (s⁻¹) ^ (j + 1) * (p k).2 :=
        fun j => by rw [pow_succ', mul_assoc]
      simp_rw [hrew]
      rw [Finset.sum_range_sub' (fun j => q ((s⁻¹) ^ j * (p k).2)) (p k).1, pow_zero, one_mul]
    have hpos : (0 : ℝ) < ((p k).1 : ℝ) := Nat.cast_pos.2 (by have := (hp k).1; omega)
    change ε ≤ |ψ k (coarseCocycle q hq s)|
    rw [htel, abs_mul, abs_of_pos (inv_pos.2 hpos)]
    calc
      ε = ((p k).1 : ℝ)⁻¹ * (ε * ((p k).1 : ℝ)) := by field_simp [hpos.ne']
      _ ≤ ((p k).1 : ℝ)⁻¹ * |q (p k).2 - q ((s⁻¹) ^ (p k).1 * (p k).2)| :=
            mul_le_mul_of_nonneg_left (hp k).2 (inv_nonneg.2 hpos.le)
  have hextend : ∀ (U : Finset G),
      ∃ ν : BoundedFunc G →ₗ[ℝ] ℝ,
        IsPartialMean (U ∪ {s}) ν ∧
        ν (coarseCocycle q hq s) = μ₀ (coarseCocycle q hq s) := by
    intro U
    induction U using Finset.cons_induction with
    | empty => exact ⟨μ₀, by simpa using hμ₀, rfl⟩
    | cons t U ht ih =>
      obtain ⟨ν₁, hν₁, heq₁⟩ := ih
      obtain ⟨ν₂, hν₂, heq₂⟩ :=
        partialMean_extend_comm hν₁ t hq (Finset.mem_union_right U (Finset.mem_singleton_self s))
      have hunion : insert t (U ∪ {s}) = Finset.cons t U ht ∪ {s} := by
        ext x; simp
      rw [hunion] at hν₂
      exact ⟨ν₂, hν₂, heq₂.trans heq₁⟩
  obtain ⟨ν, hν_part, hν_eq⟩ := hextend S
  have hSunion : S ∪ {s} = S := Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hs)
  rw [hSunion] at hν_part
  refine ⟨ν, isInvariantMean_of_gen hS hν_part.1 hν_part.2.1 hν_part.2.2, ?_⟩
  change ε ≤ |ν (coarseCocycle q hq s)|
  rwa [hν_eq]

private lemma comm_leftWordDist_eq_right {G : Type u} [CommGroup G] (S : Finset G) :
    leftWordDist S = rightWordDist S := by
  ext x y
  simp [leftWordDist, rightWordDist, mul_comm]

private lemma abelian_exists_extremal_nonzero_core {G : Type u} [CommGroup G] {S : Finset G}
    (hS : IsSymmGenSet S) {q : G → ℝ} (hq_cq : IsCoarseQuotient (leftWordDist S) q) :
    IsAmenable G ∧
    ∃ (hq : IsCocycleBounded q) (ν : BoundedFunc G →ₗ[ℝ] ℝ),
      IsExtremalMean ν ∧
      (∃ s ∈ S, meanCharacter ν q hq s ≠ 0) ∧
      ∀ R : GNSRepresentation ν, ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq) := by
  let _ : DecidableEq G := Classical.decEq G
  have hq_right : IsCoarseQuotient (rightWordDist S) q := by
    rwa [← comm_leftWordDist_eq_right S]
  have hq : IsCocycleBounded q := isCocycleBounded_of_rightCoarseQuotient hq_right
  obtain ⟨K, hK, hcq⟩ := hq_right
  obtain ⟨T, hT, hTspec⟩ := hcq (K + 1) (by linarith)
  let t₀ : ℕ := ⌊T⌋₊ + 1
  have ht0_pos : 0 < t₀ := Nat.succ_pos _
  have ht0_ge : T ≤ (t₀ : ℝ) := le_of_lt (by simp only [t₀]; push_cast
                                             exact Nat.lt_floor_add_one T)
  have hchain : ∀ m : ℕ, ∃ g : G, wordLength S g ≤ m * t₀ ∧ q 1 + (m : ℝ) ≤ q g := by
    intro m
    induction m with
    | zero => exact ⟨1, by simp [wordLength_one], by simp⟩
    | succ m ih =>
      obtain ⟨g, hgl, hgq⟩ := ih
      obtain ⟨y, hdy, hqy⟩ := (hTspec g).2 (q g + (K + 1))
        (by rw [add_sub_cancel_left, abs_of_pos (by linarith)])
      refine ⟨y, ?_, ?_⟩
      · have hy_eq : y = (y * g⁻¹) * g := by group
        have hstep : wordLength S (y * g⁻¹) ≤ t₀ := Nat.cast_le.1 (hdy.trans ht0_ge)
        calc
          wordLength S y ≤ wordLength S (y * g⁻¹) + wordLength S g := by
            conv_lhs => rw [hy_eq]
            exact wordLength_mul_le hS _ _
          _ ≤ t₀ + m * t₀ := Nat.add_le_add hstep hgl
          _ = (m + 1) * t₀ := by ring
      · have h1 := (abs_le.1 hqy).2
        push_cast
        linarith
  let η : ℝ := 1 / (2 * (t₀ : ℝ))
  have hη_pos : 0 < η := by positivity
  have hex_drift : ∃ s ∈ S, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ 1 ≤ n ∧
      ∃ x : G, η * (n : ℝ) ≤ |q x - q ((s⁻¹) ^ n * x)| := by
    by_contra hall
    have hsmall : ∀ s ∈ S, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 1 ≤ n →
        ∀ x : G, |q x - q ((s⁻¹) ^ n * x)| < η * (n : ℝ) := by
      intro s hs
      by_contra hns
      refine hall ⟨s, hs, fun N₀ => ?_⟩
      by_contra hN
      refine hns ⟨N₀, fun n hn1 hn2 x => lt_of_not_ge fun hge => hN ⟨n, hn1, hn2, x, hge⟩⟩
    choose Nfn hNfn using fun s : S => hsmall s.1 s.2
    let Nmax : ℕ := (S.attach.sup Nfn) + 1
    have hpow_bd : ∀ s ∈ S, ∀ (k : ℕ) (x : G),
        |q ((s ^ k) * x) - q x| ≤ η * (k : ℝ) + (Nmax : ℝ) * ‖coarseCocycle q hq s‖ := by
      intro s hs k x
      by_cases hk : Nmax ≤ k
      · have hNle : Nfn ⟨s, hs⟩ ≤ k :=
          le_trans (Finset.le_sup (f := Nfn) (Finset.mem_attach S ⟨s, hs⟩)) (by omega)
        have hk1 : 1 ≤ k := by omega
        have hlt := hNfn ⟨s, hs⟩ k hNle hk1 (s ^ k * x)
        have hcancel : (s⁻¹) ^ k * (s ^ k * x) = x := by
          rw [inv_pow, inv_mul_cancel_left]
        change |q (s ^ k * x) - q ((s⁻¹) ^ k * (s ^ k * x))| < η * (k : ℝ) at hlt
        rw [hcancel] at hlt
        linarith [show (0 : ℝ) ≤ (Nmax : ℝ) * ‖coarseCocycle q hq s‖ by positivity]
      · have hstep_k : ∀ (j : ℕ) (y : G),
            |q (s ^ j * y) - q y| ≤ (j : ℝ) * ‖coarseCocycle q hq s‖ := by
          intro j
          induction j with
          | zero => intro y; simp
          | succ j ih =>
            intro y
            have h1 : |q (s * (s ^ j * y)) - q (s ^ j * y)| ≤ ‖coarseCocycle q hq s‖ := by
              simpa [coarseCocycle_apply] using
                boundedFunc_abs_le_norm (coarseCocycle q hq s) (s * (s ^ j * y))
            have h2 := ih y
            have h3 : |q (s ^ (j + 1) * y) - q y| ≤
                |q (s * (s ^ j * y)) - q (s ^ j * y)| + |q (s ^ j * y) - q y| := by
              rw [pow_succ', mul_assoc]; exact abs_sub_le _ _ _
            push_cast
            linarith
        have hkj : (k : ℝ) ≤ (Nmax : ℝ) := Nat.cast_le.2 (by omega)
        calc
          |q (s ^ k * x) - q x| ≤ (k : ℝ) * ‖coarseCocycle q hq s‖ := hstep_k k x
          _ ≤ (Nmax : ℝ) * ‖coarseCocycle q hq s‖ :=
                mul_le_mul_of_nonneg_right hkj (norm_nonneg _)
          _ ≤ η * (k : ℝ) + (Nmax : ℝ) * ‖coarseCocycle q hq s‖ :=
            le_add_of_nonneg_left (by positivity)
    let C₀ : ℝ := ∑ s ∈ S, (Nmax : ℝ) * ‖coarseCocycle q hq s‖
    have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun s _ => by positivity
    have hprod_bd : ∀ (U : Finset G), U ⊆ S → ∀ (e : G → ℕ) (x : G),
        |q ((∏ s ∈ U, s ^ e s) * x) - q x| ≤
          η * (∑ s ∈ U, (e s : ℝ)) + ∑ s ∈ U, (Nmax : ℝ) * ‖coarseCocycle q hq s‖ := by
      intro U
      induction U using Finset.cons_induction with
      | empty => intro _ _ x; simp
      | cons a U ha ih =>
        intro hUS e x
        have haS : a ∈ S := hUS (Finset.mem_cons_self a U)
        have hU' : U ⊆ S := fun u hu => hUS (Finset.mem_cons_of_mem hu)
        rw [Finset.prod_cons, Finset.sum_cons, Finset.sum_cons, mul_assoc]
        have h1 := hpow_bd a haS (e a) ((∏ s ∈ U, s ^ e s) * x)
        have h2 := ih hU' e x
        have h3 := abs_sub_le (q (a ^ e a * ((∏ s ∈ U, s ^ e s) * x)))
          (q ((∏ s ∈ U, s ^ e s) * x)) (q x)
        linarith
    have hlist_count : ∀ l : List G, (∀ s ∈ l, s ∈ S) →
        l.prod = ∏ s ∈ S, s ^ l.count s ∧ ∑ s ∈ S, l.count s = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a ss ih =>
        intro hl
        have haS : a ∈ S := hl a (by simp)
        obtain ⟨hp, hc⟩ := ih fun t ht => hl t (List.mem_cons_of_mem a ht)
        refine ⟨?_, ?_⟩
        · rw [List.prod_cons, hp, ← Finset.mul_prod_erase S _ haS,
            ← Finset.mul_prod_erase S (fun s => s ^ (a :: ss).count s) haS]
          have hca : (a :: ss).count a = ss.count a + 1 := List.count_cons_self
          have hco : ∀ s ∈ S.erase a, (a :: ss).count s = ss.count s := fun s hs =>
            List.count_cons_of_ne (Finset.ne_of_mem_erase hs).symm
          have hpr : ∏ s ∈ S.erase a, s ^ (a :: ss).count s = ∏ s ∈ S.erase a, s ^ ss.count s :=
            Finset.prod_congr rfl fun s hs => by rw [hco s hs]
          rw [hca, pow_succ', hpr, mul_assoc]
        · rw [← Finset.add_sum_erase S _ haS, List.count_cons_self,
            Finset.sum_congr rfl fun s hs =>
              List.count_cons_of_ne (Finset.ne_of_mem_erase hs).symm]
          have h1 := Finset.add_sum_erase S (fun s => ss.count s) haS
          simp only [List.length_cons]
          omega
    let m : ℕ := 2 * (⌊C₀⌋₊ + 1)
    obtain ⟨g, hgl, hgq⟩ := hchain m
    obtain ⟨l, hl, hlen, rfl⟩ := exists_word_wordLength hS g
    obtain ⟨hprod_eq, hcnt_eq⟩ := hlist_count l hl
    have hbd := hprod_bd S (Finset.Subset.refl S) (fun s => l.count s) 1
    rw [← hprod_eq, mul_one] at hbd
    have hsum_le : ∑ s ∈ S, (l.count s : ℝ) ≤ (m : ℝ) * (t₀ : ℝ) := by
      have : ∑ s ∈ S, l.count s ≤ m * t₀ := by rw [hcnt_eq, hlen]; exact hgl
      exact_mod_cast this
    have hη_mul : η * ((m : ℝ) * (t₀ : ℝ)) = (m : ℝ) / 2 := by
      have ht0_ne : (t₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ht0_pos.ne'
      simp only [η]; field_simp [ht0_ne]
    have h1 : (m : ℝ) ≤ |q l.prod - q 1| :=
      (show (m : ℝ) ≤ q l.prod - q 1 by linarith).trans (le_abs_self _)
    have h2 : |q l.prod - q 1| ≤ (m : ℝ) / 2 + C₀ :=
      hbd.trans (by linarith [mul_le_mul_of_nonneg_left hsum_le hη_pos.le])
    have h3 : C₀ < (m : ℝ) / 2 := by
      have := Nat.lt_floor_add_one C₀
      simp only [m]; push_cast; linarith
    linarith
  obtain ⟨s, hs, hdrift⟩ := hex_drift
  obtain ⟨ν₀, hν₀, hν₀_ge⟩ := abelian_mean_from_drift hS hq hs hη_pos hdrift
  have hν₀_ne : meanCharacter ν₀ q hq s ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hν₀_ge; linarith
  let σs := coarseCocycle q hq s
  let Mset : Set (WeakDual ℝ (BoundedFunc G)) := {φ | IsWeakInvariantMean φ}
  have hMcomp : IsCompact Mset := isCompact_weakInvariantMeans
  have hMnemp : Mset.Nonempty := ⟨meanToWeak hν₀, hν₀⟩
  let evalS : WeakDual ℝ (BoundedFunc G) → ℝ := fun φ => φ σs
  have hImg_comp : IsCompact (evalS '' Mset) :=
    hMcomp.image (WeakDual.eval_continuous σs)
  have hImg_nemp : (evalS '' Mset).Nonempty := hMnemp.image evalS
  have hex_ext : ∃ ν : BoundedFunc G →ₗ[ℝ] ℝ, IsExtremalMean ν ∧ meanCharacter ν q hq s ≠ 0 := by
    rcases lt_or_gt_of_ne hν₀_ne with hneg | hpos
    · let c : ℝ := sInf (evalS '' Mset)
      have hc_mem : c ∈ evalS '' Mset := hImg_comp.sInf_mem hImg_nemp
      have hc_le : ∀ μ : BoundedFunc G →ₗ[ℝ] ℝ, IsInvariantMean μ → c ≤ μ σs := fun μ hμ =>
        csInf_le hImg_comp.bddBelow ⟨meanToWeak hμ, hμ, rfl⟩
      have hc_neg : c < 0 := lt_of_le_of_lt (hc_le ν₀ hν₀) hneg
      obtain ⟨φ₁, hφ₁, hφ₁_eq⟩ := hc_mem
      obtain ⟨ν, hν_ext, hν_eq⟩ := exists_extremalMean_in_face (fun μ => μ σs = c)
        (isClosed_weakInvariantMeans.inter
          (isClosed_eq (WeakDual.eval_continuous σs) continuous_const))
        ⟨(WeakDual.toStrongDual φ₁).toLinearMap, hφ₁, hφ₁_eq⟩
        (fun μ₁ μ₂ hμ₁ hμ₂ a b ha hb hab hcomb => by
          change a * μ₁ σs + b * μ₂ σs = c at hcomb
          nlinarith [hc_le μ₁ hμ₁, hc_le μ₂ hμ₂])
      exact ⟨ν, hν_ext, by change ν σs ≠ 0; rw [hν_eq]; exact hc_neg.ne⟩
    · let c : ℝ := sSup (evalS '' Mset)
      have hc_mem : c ∈ evalS '' Mset := hImg_comp.sSup_mem hImg_nemp
      have hc_ge : ∀ μ : BoundedFunc G →ₗ[ℝ] ℝ, IsInvariantMean μ → μ σs ≤ c := fun μ hμ =>
        le_csSup hImg_comp.bddAbove ⟨meanToWeak hμ, hμ, rfl⟩
      have hc_pos : 0 < c := lt_of_lt_of_le hpos (hc_ge ν₀ hν₀)
      obtain ⟨φ₁, hφ₁, hφ₁_eq⟩ := hc_mem
      obtain ⟨ν, hν_ext, hν_eq⟩ := exists_extremalMean_in_face (fun μ => μ σs = c)
        (isClosed_weakInvariantMeans.inter
          (isClosed_eq (WeakDual.eval_continuous σs) continuous_const))
        ⟨(WeakDual.toStrongDual φ₁).toLinearMap, hφ₁, hφ₁_eq⟩
        (fun μ₁ μ₂ hμ₁ hμ₂ a b ha hb hab hcomb => by
          change a * μ₁ σs + b * μ₂ σs = c at hcomb
          nlinarith [hc_ge μ₁ hμ₁, hc_ge μ₂ hμ₂])
      exact ⟨ν, hν_ext, by change ν σs ≠ 0; rw [hν_eq]; exact hc_pos.ne'⟩
  obtain ⟨ν, hν_ext, hν_ne⟩ := hex_ext
  refine ⟨⟨ν₀, hν₀⟩, hq, ν, hν_ext, ⟨s, hs, hν_ne⟩, fun R hred => ?_⟩
  let _ : NormedAddCommGroup R.H := R.instNormed
  have hpos : 0 < |meanCharacter ν q hq s| := abs_pos.2 hν_ne
  obtain ⟨ξ, hξ⟩ := hred {s} |meanCharacter ν q hq s| hpos
  exact not_lt_of_ge (abs_meanCharacter_le_coboundary_defect hν_ext.1 R q hq s ξ)
    (hξ s (Finset.mem_singleton_self s))

private lemma discrete_crossing_ge {d : ℕ} (hd : 1 ≤ d) {u : ℕ → ℤ}
    (hstep : ∀ k : ℕ, |u (k + 1) - u k| ≤ (d : ℤ)) {a : ℤ} {m : ℕ}
    (h0 : u 0 ≤ a) (hm : a ≤ u m) :
    ∃ j ≤ m, |u j - a| ≤ (d : ℤ) := by
  induction m with
  | zero => exact ⟨0, le_rfl, by rw [show u 0 = a by omega]; simp⟩
  | succ m ih =>
    by_cases hm' : a ≤ u m
    · obtain ⟨j, hj, hja⟩ := ih hm'
      exact ⟨j, Nat.le_succ_of_le hj, hja⟩
    · refine ⟨m + 1, le_rfl, ?_⟩
      have hs := abs_le.1 (hstep m)
      exact abs_le.2 ⟨by omega, by omega⟩

private lemma int_quasimonotone_step {f : ℤ → ℝ} {L : ℝ} {d : ℕ}
    (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hlip : ∀ a b : ℤ, |f b - f a| ≤ L * |(b - a : ℤ)|)
    (hup : ∀ a : ℤ, ∃ v : ℤ, |v - a| ≤ (d : ℤ) ∧ f a + 1 ≤ f v)
    (hdn : ∀ a : ℤ, ∃ v : ℤ, |v - a| ≤ (d : ℤ) ∧ f v ≤ f a - 1) :
    ∃ N : ℕ, 1 ≤ N ∧
      ((∀ n : ℤ, 1 ≤ f n - f (n - (N : ℤ))) ∨
       (∀ n : ℤ, f n - f (n - (N : ℤ)) ≤ -1)) := by
  have hpos_branch : ∀ g : ℤ → ℝ,
      (∀ a b : ℤ, |g b - g a| ≤ L * |(b - a : ℤ)|) →
      (∀ a : ℤ, ∃ v : ℤ, |v - a| ≤ (d : ℤ) ∧ g a + 1 ≤ g v) →
      (∀ a : ℤ, ∃ v : ℤ, |v - a| ≤ (d : ℤ) ∧ g v ≤ g a - 1) →
      (∃ u₀ : ℕ → ℤ, u₀ 0 = 0 ∧ (∀ k : ℕ, |u₀ (k + 1) - u₀ k| ≤ (d : ℤ)) ∧
        (∀ k : ℕ, g 0 + (k : ℝ) ≤ g (u₀ k)) ∧
        0 < u₀ (⌊L * (d : ℝ)⌋₊ + 1)) →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ a : ℤ, 1 ≤ g (a + (N : ℤ)) - g a := by
    intro g hglip hgup hgdn ⟨u₀, hu0_0, hu0_step, hu0_val, hu0_pos⟩
    let M : ℕ := ⌊L * (d : ℝ)⌋₊ + 1
    have hMgt : L * (d : ℝ) < (M : ℝ) := by
      simp only [M]; push_cast; exact Nat.lt_floor_add_one (L * (d : ℝ))
    have hnear : ∀ x y : ℤ, |x - y| ≤ (d : ℤ) → |g x - g y| ≤ L * (d : ℝ) := fun x y hxy =>
      (hglip y x).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) (by linarith))
    have hu0_gt0 : ∀ k : ℕ, M ≤ k → 0 < u₀ k := by
      intro k hk
      by_contra hle
      obtain ⟨j, _, hj⟩ := discrete_crossing_ge hd
        (u := fun i => -u₀ (M + i))
        (fun i => by
          have hs := hu0_step (M + i)
          rw [← Nat.add_assoc, show -u₀ (M + i + 1) - -u₀ (M + i) =
            -(u₀ (M + i + 1) - u₀ (M + i)) by ring, abs_neg]
          exact hs)
        (a := 0) (m := k - M)
        (by show -u₀ (M + 0) ≤ 0; rw [Nat.add_zero]; linarith [hu0_pos])
        (by simp [show M + (k - M) = k by omega]; omega)
      have hj' : |u₀ (M + j) - 0| ≤ (d : ℤ) := by
        simpa [abs_neg] using hj
      have h1 := (abs_le.1 (hnear (u₀ (M + j)) 0 hj')).2
      have h2 := hu0_val (M + j)
      have h3 : (M : ℝ) ≤ ((M + j : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_add_right M j)
      linarith
    have hu0_unb : ∀ (B : ℤ) (M₀ : ℕ), M ≤ M₀ → ∃ k : ℕ, B ≤ u₀ (M₀ + k) := by
      intro B M₀ hM₀
      let K : ℕ := ⌊L * (max (B : ℝ) 0 + 1)⌋₊ + 1
      refine ⟨K, ?_⟩
      have hpos_u : 0 < u₀ (M₀ + K) := hu0_gt0 (M₀ + K) (by omega)
      have h1 : ((M₀ + K : ℕ) : ℝ) ≤ L * (u₀ (M₀ + K) : ℝ) := by
        have hval := hu0_val (M₀ + K)
        have hlp := (hglip 0 (u₀ (M₀ + K))).trans_eq (by
          rw [sub_zero, Int.cast_abs, abs_of_pos (Int.cast_pos.2 hpos_u)])
        linarith [le_abs_self (g (u₀ (M₀ + K)) - g 0)]
      have hKgt : L * (max (B : ℝ) 0 + 1) < ((M₀ + K : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one (L * (max (B : ℝ) 0 + 1))
        simp only [K]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) M₀]
      have hlt : max (B : ℝ) 0 + 1 < (u₀ (M₀ + K) : ℝ) :=
        lt_of_mul_lt_mul_left (hKgt.trans_le h1) (by linarith)
      have hBle : (B : ℝ) < (u₀ (M₀ + K) : ℝ) := by linarith [le_max_left (B : ℝ) 0]
      exact le_of_lt (Int.cast_lt.1 hBle)
    choose dnStep hdnStep using hgdn
    have hmono : ∀ a b : ℤ, a ≤ b → g a - L * (d : ℝ) ≤ g b := by
      intro a b hab
      by_contra hlt
      let dn : ℕ → ℤ := fun k => dnStep^[k] b
      have hdn0 : dn 0 = b := rfl
      have hdn_s : ∀ k : ℕ, |dn (k + 1) - dn k| ≤ (d : ℤ) := fun k => by
        simpa [dn, Function.iterate_succ_apply'] using (hdnStep (dn k)).1
      have hdn_v : ∀ k : ℕ, g (dn k) ≤ g b - (k : ℝ) := by
        intro k
        induction k with
        | zero => simp [dn]
        | succ k ih =>
          have h := (hdnStep (dn k)).2
          simp only [dn, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one] at h ⊢
          linarith
      have hdn_gt : ∀ k : ℕ, a < dn k := by
        intro k
        by_contra hle
        obtain ⟨j, _, hj⟩ := discrete_crossing_ge hd
          (u := fun i => -dn i)
          (fun i => by
            rw [show -dn (i + 1) - -dn i = -(dn (i + 1) - dn i) by ring, abs_neg]
            exact hdn_s i)
          (a := -a) (m := k) (by simp [hdn0, hab]) (by simp; omega)
        have hj' : |dn j - a| ≤ (d : ℤ) := by
          have : -dn j - -a = -(dn j - a) := by ring
          rwa [this, abs_neg] at hj
        have h1 := (abs_le.1 (hnear (dn j) a hj')).1
        have h2 := hdn_v j
        linarith [Nat.cast_nonneg (α := ℝ) j]
      let M₀ : ℕ := max M (⌊g b - g 0 + L * (d : ℝ)⌋₊ + 1)
      have hM₀_ge : M ≤ M₀ := le_max_left _ _
      have hM₀_val : g b + L * (d : ℝ) < g 0 + (M₀ : ℝ) := by
        have h1 : g b - g 0 + L * (d : ℝ) < ((⌊g b - g 0 + L * (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one _
        have h2 : ((⌊g b - g 0 + L * (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (M₀ : ℝ) :=
          Nat.cast_le.2 (le_max_right _ _)
        linarith
      by_cases hbu : b ≤ u₀ M₀
      · let Rmax : ℝ := max ((u₀ M₀ - b : ℤ) : ℝ) ((b - a : ℤ) : ℝ)
        let Kd : ℕ := ⌊L * (Rmax + 1)⌋₊ + 1
        have hdn_ge : u₀ M₀ ≤ dn Kd := by
          have h1 : (Kd : ℝ) ≤ L * |(dn Kd - b : ℤ)| := by
            have hv := hdn_v Kd
            have hl := hglip b (dn Kd)
            linarith [(abs_le.1 hl).1]
          have h2 : L * (Rmax + 1) < (Kd : ℝ) := by
            simp only [Kd]; push_cast; exact Nat.lt_floor_add_one _
          have hrmax_lt : Rmax < |(dn Kd - b : ℤ)| := by
            have := lt_of_mul_lt_mul_left (h2.trans_le h1) (by linarith)
            linarith
          by_cases hdb : b ≤ dn Kd
          · have h3 : ((u₀ M₀ - b : ℤ) : ℝ) < |(dn Kd - b : ℤ)| :=
              (le_max_left _ _).trans_lt hrmax_lt
            rw [Int.cast_abs, abs_of_nonneg (Int.cast_nonneg_iff.2 (by omega)),
              Int.cast_sub, Int.cast_sub] at h3
            have h4 : (u₀ M₀ : ℝ) < (dn Kd : ℝ) := by linarith
            exact le_of_lt (Int.cast_lt.1 h4)
          · exfalso
            have hgt_a : (a : ℝ) < (dn Kd : ℝ) := Int.cast_lt.2 (hdn_gt Kd)
            have h3 : ((b - a : ℤ) : ℝ) < |(dn Kd - b : ℤ)| :=
              (le_max_right _ _).trans_lt hrmax_lt
            rw [Int.cast_abs, abs_of_nonpos (Int.cast_nonpos.2 (by omega)),
              Int.cast_sub, Int.cast_sub] at h3
            linarith
        obtain ⟨j, _, hj⟩ := discrete_crossing_ge hd hdn_s (a := u₀ M₀) (m := Kd) hbu hdn_ge
        have h1 := (abs_le.1 (hnear (dn j) (u₀ M₀) hj)).1
        linarith [hdn_v j, hu0_val M₀, Nat.cast_nonneg (α := ℝ) j]
      · obtain ⟨k, hk⟩ := hu0_unb b M₀ hM₀_ge
        obtain ⟨j, _, hj⟩ := discrete_crossing_ge hd
          (u := fun i => u₀ (M₀ + i)) (fun i => hu0_step (M₀ + i))
          (a := b) (m := k) (by simp; omega) hk
        have h1 := (abs_le.1 (hnear (u₀ (M₀ + j)) b hj)).2
        have h2 := hu0_val (M₀ + j)
        have h3 : (M₀ : ℝ) ≤ ((M₀ + j : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_add_right M₀ j)
        linarith
    choose upStep hupStep using hgup
    let K : ℕ := ⌊2 * L * (d : ℝ)⌋₊ + 2
    have hKval : 2 * L * (d : ℝ) + 1 ≤ (K : ℝ) := by
      have := Nat.lt_floor_add_one (2 * L * (d : ℝ))
      simp only [K]; push_cast; linarith
    refine ⟨K * d, Nat.mul_pos (by omega) (by omega), fun a => ?_⟩
    let up : ℕ → ℤ := fun i => upStep^[i] a
    have hup_bd : ∀ i : ℕ, |up i - a| ≤ (i : ℤ) * (d : ℤ) ∧ g a + (i : ℝ) ≤ g (up i) := by
      intro i
      induction i with
      | zero => simp [up]
      | succ i ih =>
        obtain ⟨hs, hv⟩ := hupStep (up i)
        simp only [up, Function.iterate_succ_apply'] at hs hv ⊢
        refine ⟨?_, by push_cast; linarith [ih.2]⟩
        have ht := abs_sub_le (upStep (upStep^[i] a)) (upStep^[i] a) a
        push_cast; linarith [ih.1]
    obtain ⟨hdist, hval⟩ := hup_bd K
    have hgt_a : a < up K := by
      by_contra hle
      have hm := hmono (up K) a (by omega)
      linarith [show (0 : ℝ) ≤ L * (d : ℝ) by positivity]
    have hle_aN : up K ≤ a + ((K * d : ℕ) : ℤ) := by
      have h1 : up K - a ≤ ((K * d : ℕ) : ℤ) := by simpa using (abs_le.1 hdist).2
      omega
    have hm := hmono (up K) (a + ((K * d : ℕ) : ℤ)) hle_aN
    linarith [show (0 : ℝ) ≤ L * (d : ℝ) by positivity]
  choose upStep hupStep using hup
  let u₀ : ℕ → ℤ := fun k => upStep^[k] 0
  have hu0_0 : u₀ 0 = 0 := rfl
  have hu0_s : ∀ k : ℕ, |u₀ (k + 1) - u₀ k| ≤ (d : ℤ) := fun k => by
    simpa [u₀, Function.iterate_succ_apply'] using (hupStep (u₀ k)).1
  have hu0_v : ∀ k : ℕ, f 0 + (k : ℝ) ≤ f (u₀ k) := by
    intro k
    induction k with
    | zero => simp [u₀]
    | succ k ih =>
      have h := (hupStep (u₀ k)).2
      simp only [u₀, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one] at h ⊢
      linarith
  let M : ℕ := ⌊L * (d : ℝ)⌋₊ + 1
  have hu0_ne : u₀ M ≠ 0 := by
    intro h0
    have hv := hu0_v M
    rw [h0] at hv
    have : L * (d : ℝ) < (M : ℝ) := by simp only [M]; push_cast; exact Nat.lt_floor_add_one _
    have : (0 : ℝ) < L * (d : ℝ) := by positivity
    linarith
  rcases lt_or_gt_of_ne hu0_ne with hneg | hpos
  · obtain ⟨N, hN, hstepN⟩ := hpos_branch (fun n => f (-n))
      (fun a b => by
        refine (hlip (-a) (-b)).trans_eq ?_
        congr 1
        rw [show -b - -a = -(b - a) by ring, abs_neg])
      (fun a => ⟨-(upStep (-a)),
        by
          rw [show -(upStep (-a)) - a = -(upStep (-a) - -a) by ring, abs_neg]
          exact (hupStep (-a)).1,
        by simpa using (hupStep (-a)).2⟩)
      (fun a => by
        obtain ⟨v, hv1, hv2⟩ := hdn (-a)
        exact ⟨-v, by rw [show -v - a = -(v - -a) by ring, abs_neg]; exact hv1, by simpa using hv2⟩)
      ⟨fun k => -u₀ k, by simp [hu0_0],
       fun k => by
         rw [show -u₀ (k + 1) - -u₀ k = -(u₀ (k + 1) - u₀ k) by ring, abs_neg]; exact hu0_s k,
       fun k => by simpa using hu0_v k, show 0 < -u₀ M by omega⟩
    refine ⟨N, hN, Or.inr fun n => ?_⟩
    have h := hstepN (-n)
    rw [show -(-n + (N : ℤ)) = n - (N : ℤ) by ring, neg_neg] at h
    linarith
  · obtain ⟨N, hN, hstepN⟩ := hpos_branch f hlip (fun a => ⟨upStep a, hupStep a⟩) hdn ⟨u₀, hu0_0,
    hu0_s, hu0_v, hpos⟩
    refine ⟨N, hN, Or.inl fun n => ?_⟩
    have h := hstepN (n - (N : ℤ))
    rw [sub_add_cancel] at h
    exact h

private lemma int_forall_mean_nonzero_core
    {q : Multiplicative ℤ → ℝ}
    (hq_cq : IsCoarseQuotient
      (leftWordDist ({Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} :
        Finset (Multiplicative ℤ))) q) :
    let S : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}
    IsSymmGenSet S ∧
    ∃ hq : IsCocycleBounded q,
      ∀ ν : BoundedFunc (Multiplicative ℤ) →ₗ[ℝ] ℝ, IsInvariantMean ν →
        meanCharacter ν q hq (Multiplicative.ofAdd 1) ≠ 0 ∧
        ∀ R : GNSRepresentation ν, ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq) := by
  intro S
  have hS : IsSymmGenSet S := by
    refine ⟨fun s hs => ?_, ?_⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (by change Multiplicative.ofAdd (-(-1 : ℤ)) = _; norm_num)
    · rw [eq_top_iff]
      intro x _
      have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (S : Set (Multiplicative ℤ)) :=
        Subgroup.subset_closure (by simp [S])
      have hx : (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd x) = x := by
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
      rw [← hx]
      exact (Subgroup.closure (S : Set (Multiplicative ℤ))).zpow_mem h1 _
  have hwl : ∀ m : ℤ, wordLength S (Multiplicative.ofAdd m) = m.natAbs := by
    intro m
    refine le_antisymm ?_ ?_
    · by_cases hm : 0 ≤ m
      · have hrep : (List.replicate m.natAbs (Multiplicative.ofAdd (1 : ℤ))).prod =
            Multiplicative.ofAdd m := by
          rw [List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
          congr 1; omega
        rw [← hrep]
        exact (wordLength_le_of_list S fun s hs => by
          rw [List.eq_of_mem_replicate hs]; simp [S]).trans_eq (List.length_replicate)
      · have hrep : (List.replicate m.natAbs (Multiplicative.ofAdd (-1 : ℤ))).prod =
            Multiplicative.ofAdd m := by
          rw [List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul]
          congr 1; omega
        rw [← hrep]
        exact (wordLength_le_of_list S fun s hs => by
          rw [List.eq_of_mem_replicate hs]; simp [S]).trans_eq (List.length_replicate)
    · obtain ⟨l, hl, hlen, hp⟩ := exists_word_wordLength hS (Multiplicative.ofAdd m)
      have hbd : ∀ l' : List (Multiplicative ℤ), (∀ s ∈ l', s ∈ S) →
          (Multiplicative.toAdd l'.prod).natAbs ≤ l'.length := by
        intro l' hl'
        induction l' with
        | nil => simp
        | cons s ss ih =>
          have ih' : (Multiplicative.toAdd ss.prod).natAbs ≤ ss.length :=
            ih fun t ht => hl' t (List.mem_cons_of_mem s ht)
          have hs := hl' s List.mem_cons_self
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
          simp only [List.prod_cons, toAdd_mul, List.length_cons]
          rcases hs with rfl | rfl <;> simp only [toAdd_ofAdd] <;> omega
      have hbd0 := hbd l hl
      rw [hlen, hp, toAdd_ofAdd] at hbd0
      exact hbd0
  have hdist : ∀ a b : ℤ,
      leftWordDist S (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) = |(b - a : ℤ)| := by
    intro a b
    have hmul : (Multiplicative.ofAdd a)⁻¹ * Multiplicative.ofAdd b =
        Multiplicative.ofAdd (b - a) := by
      change Multiplicative.ofAdd (-a + b) = Multiplicative.ofAdd (b - a)
      congr 1; ring
    rw [leftWordDist, hmul, hwl, Nat.cast_natAbs, Int.cast_abs]
  have hq_right : IsCoarseQuotient (rightWordDist S) q := by
    rwa [← comm_leftWordDist_eq_right S]
  have hq : IsCocycleBounded q := isCocycleBounded_of_rightCoarseQuotient hq_right
  let f : ℤ → ℝ := fun n => q (Multiplicative.ofAdd n)
  obtain ⟨K, hK, hcq⟩ := hq_cq
  obtain ⟨T₁, hT₁, hT₁s⟩ := hcq 1 zero_lt_one
  let L : ℝ := max 1 T₁
  have hstep1 : ∀ n : ℤ, |f (n + 1) - f n| ≤ L := fun n =>
    ((hT₁s (Multiplicative.ofAdd n)).1 (Multiplicative.ofAdd (n + 1))
      (by rw [hdist]; norm_num)).trans (le_max_right 1 T₁)
  have hlip : ∀ a b : ℤ, |f b - f a| ≤ L * |(b - a : ℤ)| := by
    have hnat : ∀ (k : ℕ) (a : ℤ), |f (a + (k : ℤ)) - f a| ≤ L * (k : ℝ) := by
      intro k
      induction k with
      | zero => intro a; simp
      | succ k ih =>
        intro a
        have h1 := hstep1 (a + (k : ℤ))
        have h2 := ih a
        have h3 : |f (a + ((k + 1 : ℕ) : ℤ)) - f a| ≤
            |f (a + (k : ℤ) + 1) - f (a + (k : ℤ))| + |f (a + (k : ℤ)) - f a| := by
          rw [show a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 by push_cast; ring]
          exact abs_sub_le _ _ _
        have h4 : L * (((k + 1 : ℕ) : ℝ)) = L * (k : ℝ) + L := by push_cast; ring
        linarith
    intro a b
    by_cases hab : a ≤ b
    · have hb : b = a + ((b - a).toNat : ℤ) := by omega
      have hca : (((b - a).toNat : ℕ) : ℝ) = |(b - a : ℤ)| := by
        rw [Int.cast_abs, abs_of_nonneg (Int.cast_nonneg_iff.2 (by omega))]
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      conv_lhs => rw [hb]
      exact (hnat (b - a).toNat a).trans_eq (by rw [hca])
    · have ha : a = b + ((a - b).toNat : ℤ) := by omega
      have hca : (((a - b).toNat : ℕ) : ℝ) = |(b - a : ℤ)| := by
        rw [Int.cast_abs, abs_of_nonpos (Int.cast_nonpos.2 (by omega)), ← Int.cast_neg,
          show -(b - a) = a - b by ring]
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [abs_sub_comm]
      conv_lhs => rw [ha]
      exact (hnat (a - b).toNat b).trans_eq (by rw [hca])
  obtain ⟨T₂, _, hT₂s⟩ := hcq (K + 1) (by linarith)
  let d : ℕ := ⌊T₂⌋₊ + 1
  have hd_ge : T₂ ≤ (d : ℝ) := le_of_lt (by simp only [d]; push_cast; exact Nat.lt_floor_add_one T₂)
  have hup : ∀ a : ℤ, ∃ v : ℤ, |v - a| ≤ (d : ℤ) ∧ f a + 1 ≤ f v := fun a => by
    obtain ⟨y, hdy, hqy⟩ := (hT₂s (Multiplicative.ofAdd a)).2 (f a + (K + 1))
      (by simp [f, abs_of_pos (show (0 : ℝ) < K + 1 by linarith)])
    refine ⟨Multiplicative.toAdd y, ?_, ?_⟩
    · have hd' : |(Multiplicative.toAdd y - a : ℤ)| ≤ ((d : ℤ) : ℝ) := by
        have := hdy.trans hd_ge
        rw [← ofAdd_toAdd y, hdist] at this
        exact_mod_cast this
      exact Int.cast_le.1 hd'
    · have h1 := (abs_le.1 hqy).2
      rw [← ofAdd_toAdd y] at h1
      linarith
  have hdn : ∀ a : ℤ, ∃ v : ℤ, |v - a| ≤ (d : ℤ) ∧ f v ≤ f a - 1 := fun a => by
    obtain ⟨y, hdy, hqy⟩ := (hT₂s (Multiplicative.ofAdd a)).2 (f a - (K + 1))
      (by rw [show f a - (K + 1) - q (Multiplicative.ofAdd a) = -(K + 1) by simp [f],
            abs_neg, abs_of_pos (by linarith)])
    refine ⟨Multiplicative.toAdd y, ?_, ?_⟩
    · have hd' : |(Multiplicative.toAdd y - a : ℤ)| ≤ ((d : ℤ) : ℝ) := by
        have := hdy.trans hd_ge
        rw [← ofAdd_toAdd y, hdist] at this
        exact_mod_cast this
      exact Int.cast_le.1 hd'
    · have h1 := (abs_le.1 hqy).1
      rw [← ofAdd_toAdd y] at h1
      linarith
  obtain ⟨N, hN, hdir⟩ := int_quasimonotone_step (le_max_left 1 T₁) (Nat.succ_pos _) hlip hup hdn
  refine ⟨hS, hq, fun ν hν => ?_⟩
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
  have htel_pt : ∀ x : Multiplicative ℤ,
      (∑ j ∈ Finset.range N, leftShift (g₁ ^ j) (coarseCocycle q hq g₁)) x =
        f (Multiplicative.toAdd x) - f (Multiplicative.toAdd x - (N : ℤ)) := fun x => by
    rw [finset_sum_boundedFunc_apply]
    let n : ℤ := Multiplicative.toAdd x
    have hrew : ∀ j : ℕ, leftShift (g₁ ^ j) (coarseCocycle q hq g₁) x =
        f (n - (j : ℤ)) - f (n - ((j + 1 : ℕ) : ℤ)) := fun j => by
      simp only [leftShift_apply, coarseCocycle_apply]
      have h1 : (g₁ ^ j)⁻¹ * x = Multiplicative.ofAdd (n - (j : ℤ)) := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
        change Multiplicative.ofAdd (-(j : ℤ) + n) = Multiplicative.ofAdd (n - (j : ℤ))
        congr 1; ring
      have h2 : g₁⁻¹ * ((g₁ ^ j)⁻¹ * x) = Multiplicative.ofAdd (n - ((j + 1 : ℕ) : ℤ)) := by
        rw [h1]
        change Multiplicative.ofAdd (-1 + (n - (j : ℤ))) = _
        congr 1; push_cast; ring
      rw [h2, h1]
    simp_rw [hrew]
    simpa using Finset.sum_range_sub' (fun j : ℕ => f (n - (j : ℤ))) N
  have hsum_ν : ν (∑ j ∈ Finset.range N, leftShift (g₁ ^ j) (coarseCocycle q hq g₁)) =
      (N : ℝ) * meanCharacter ν q hq g₁ := by
    rw [map_sum]
    simp [hν.2.2, meanCharacter]
  have hne : meanCharacter ν q hq g₁ ≠ 0 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
    rcases hdir with hpos_d | hneg_d
    · have h1 : (1 : ℝ) ≤ (N : ℝ) * meanCharacter ν q hq g₁ := by
        rw [← hν.2.1, ← hsum_ν]
        exact mean_mono hν fun x => by rw [htel_pt, constOne_apply]; exact hpos_d _
      intro h0; rw [h0, mul_zero] at h1; linarith
    · have h1 : (N : ℝ) * meanCharacter ν q hq g₁ ≤ -1 := by
        have hm := mean_mono hν (g := -(constOne (Multiplicative ℤ))) fun x => by
          rw [htel_pt, lp.coeFn_neg, Pi.neg_apply, constOne_apply]; exact hneg_d _
        rw [hsum_ν, map_neg, hν.2.1] at hm
        exact hm
      intro h0; rw [h0, mul_zero] at h1; linarith
  refine ⟨hne, fun R hred => ?_⟩
  let _ : NormedAddCommGroup R.H := R.instNormed
  obtain ⟨ξ, hξ⟩ := hred {g₁} |meanCharacter ν q hq g₁| (abs_pos.2 hne)
  exact not_lt_of_ge (abs_meanCharacter_le_coboundary_defect hν R q hq g₁ ξ)
    (hξ g₁ (Finset.mem_singleton_self g₁))

end Helpers

/-! ### Exported main theorems -/

/-- Existence, `G`-equivariant linear isometric uniqueness, and cohomological invariance of the
complete real Hilbert space GNS representation `L^2(ν)` of any left-invariant mean `ν` on
`ℓ^∞(G)`. -/
theorem gnsRepresentation_nonempty_and_unique {G : Type u} [Group G]
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) :
    Nonempty (GNSRepresentation ν) ∧
    (∀ R₁ R₂ : GNSRepresentation ν,
      let _ : NormedAddCommGroup R₁.H := R₁.instNormed
      let _ : InnerProductSpace ℝ R₁.H := R₁.instInner
      let _ : NormedAddCommGroup R₂.H := R₂.instNormed
      let _ : InnerProductSpace ℝ R₂.H := R₂.instInner
      (∃ U : R₁.H ≃ₗᵢ[ℝ] R₂.H,
        (∀ f : BoundedFunc G, U (R₁.embed f) = R₂.embed f) ∧
        (∀ (s : G) (ξ : R₁.H), U (R₁.act s ξ) = R₂.act s (U ξ))) ∧
      (∀ σ : G → BoundedFunc G,
        (IsCoboundaryInGNS R₁ σ ↔ IsCoboundaryInGNS R₂ σ) ∧
        (IsReducedCoboundaryInGNS R₁ σ ↔ IsReducedCoboundaryInGNS R₂ σ))) :=
  ⟨⟨buildGNS hν⟩, fun R₁ R₂ =>
    ⟨⟨gnsEquiv R₁ R₂, gnsEquiv_embed R₁ R₂, gnsEquiv_act R₁ R₂⟩,
     fun σ => ⟨isCoboundary_congr R₁ R₂ σ, isReducedCoboundary_congr R₁ R₂ σ⟩⟩⟩

/-- Nonvanishing of the additive character `ν ∘ σ : G → ℝ` implies nonvanishing of `[σ]` in the
reduced cohomology `H̄^1(G, L^2(ν))`, via the quantitative projection inequality
`|(ν ∘ σ)(s)| ≤ ‖σ(s) - (ξ - s · ξ)‖` and additivity `(ν ∘ σ)(s t) = (ν ∘ σ)(s) + (ν ∘ σ)(t)`. -/
theorem character_nonzero_implies_reduced_nonzero {G : Type u} [Group G]
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) (R : GNSRepresentation ν)
    (q : G → ℝ) (hq : IsCocycleBounded q) :
    (∀ s t : G, meanCharacter ν q hq (s * t) = meanCharacter ν q hq s + meanCharacter ν q hq t) ∧
    (∀ (s : G) (ξ : R.H),
      let _ : NormedAddCommGroup R.H := R.instNormed
      |meanCharacter ν q hq s| ≤ ‖R.embed (coarseCocycle q hq s) - (ξ - R.act s ξ)‖) ∧
    ((∃ s : G, meanCharacter ν q hq s ≠ 0) →
      ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq)) := by
  refine ⟨meanCharacter_add hν q hq, abs_meanCharacter_le_coboundary_defect hν R q hq, ?_⟩
  rintro ⟨s, hs⟩ hred
  let _ : NormedAddCommGroup R.H := R.instNormed
  obtain ⟨ξ, hξ⟩ := hred {s} |meanCharacter ν q hq s| (abs_pos.2 hs)
  exact not_lt_of_ge (abs_meanCharacter_le_coboundary_defect hν R q hq s ξ)
    (hξ s (Finset.mem_singleton_self s))

/-- Disproof of both Questions (1) and (2) of MathOverflow 474505 on the `2`-generated metabelian
amenable lamplighter group `Lamplighter = (ℤ/3ℤ) ≀ ℤ`: `lampQuotient` is a coarse quotient map onto
`ℤ` for the right-invariant word metric (so `σ` is automatically bounded), is nontrivial in
`H^1(G, ℓ^∞(G))`, and admits an extremal left-invariant mean `ν` on which `σ` is a nonzero exact
`1`-coboundary in `L^2(ν)` (with unique zero-mean primitive of norm `2` and `‖σ(t)‖^2 = 8/9`),
hence vanishes in both `H^1(G, L^2(ν))` and `H̄^1(G, L^2(ν))`, and satisfies `ν ∘ σ = 0` even
though `G` admits a nonzero homomorphism to `ℝ`. -/
theorem mathoverflow_474505 :
    ∃ (S : Finset Lamplighter),
      IsSymmGenSet S ∧
      IsAmenable Lamplighter ∧
      IsCoarseQuotient (rightWordDist S) lampQuotient ∧
      Function.Surjective lampQuotientInt ∧
      (∀ hq : IsCocycleBounded lampQuotient,
        ¬ ∃ u : BoundedFunc Lamplighter,
          ∀ s : Lamplighter, coarseCocycle lampQuotient hq s = u - leftShift s u) ∧
      (∃ χ : Lamplighter →* Multiplicative ℝ, ∃ g : Lamplighter,
        Multiplicative.toAdd (χ g) ≠ 0) ∧
      ∃ (hq : IsCocycleBounded lampQuotient) (ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ),
        IsExtremalMean ν ∧
        (∀ s : Lamplighter, meanCharacter ν lampQuotient hq s = 0) ∧
        ∀ R : GNSRepresentation ν,
          let _ : NormedAddCommGroup R.H := R.instNormed
          (∃ ξ : R.H,
            (∀ s : Lamplighter, R.embed (coarseCocycle lampQuotient hq s) = ξ - R.act s ξ) ∧
            @inner ℝ R.H R.instInner.toInner ξ (R.embed (constOne Lamplighter)) = 0 ∧
            ‖ξ‖ = 2) ∧
          IsCoboundaryInGNS R (coarseCocycle lampQuotient hq) ∧
          IsReducedCoboundaryInGNS R (coarseCocycle lampQuotient hq) ∧
          ‖R.embed (coarseCocycle lampQuotient hq lampShift)‖ ^ 2 = 8 / 9 := by
  obtain ⟨ν, hν_ext, hp0⟩ := lamp_exists_extremal_tight
  have hν : IsInvariantMean ν := hν_ext.1
  have hq : IsCocycleBounded lampQuotient := lampQuotient_isCocycleBounded
  have hchar0 : ∀ s : Lamplighter, meanCharacter ν lampQuotient hq s = 0 := by
    intro s
    let R := buildGNS hν
    let _ : NormedAddCommGroup R.H := R.instNormed
    obtain ⟨⟨ξ, hcob, _, _⟩, _⟩ := lamp_tight_phase_coboundary hν hp0 hq R
    have hle : |meanCharacter ν lampQuotient hq s| ≤
        ‖R.embed (coarseCocycle lampQuotient hq s) - (ξ - R.act s ξ)‖ :=
      abs_meanCharacter_le_coboundary_defect hν R lampQuotient hq s ξ
    rw [hcob s, sub_self, norm_zero] at hle
    exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))
  refine ⟨lampGenSet, lampGenSet_isSymmGenSet, ⟨ν, hν⟩, lampQuotient_isCoarseQuotient,
    lampQuotientInt_surjective, lampQuotient_not_bounded_coboundary,
    ⟨{ toFun := fun x => Multiplicative.ofAdd (x.pos : ℝ)
       map_one' := by change Multiplicative.ofAdd ((0 : ℤ) : ℝ) = 1; simp
       map_mul' := fun x y => by
         change Multiplicative.ofAdd ((x.pos + y.pos : ℤ) : ℝ) = _
         rw [Int.cast_add, ofAdd_add] },
     lampShift, by change ((1 : ℤ) : ℝ) ≠ 0; norm_num⟩,
    hq, ν, hν_ext, hchar0, fun R => ?_⟩
  obtain ⟨⟨ξ, hcob, hm0, hnx⟩, hnt⟩ := lamp_tight_phase_coboundary hν hp0 hq R
  exact ⟨⟨ξ, hcob, hm0, hnx⟩, ⟨ξ, hcob⟩,
    isReducedCoboundary_of_isCoboundary R _ ⟨ξ, hcob⟩, hnt⟩

/-- Simultaneous left-invariant and right-invariant word-metric counterexample on the `3`-generated
metabelian amenable wreath product `DoubleLamplighter = (ℤ/3ℤ × ℤ/3ℤ) ≀ ℤ`, disproving both (1)
(in unreduced `H^1` and reduced `H̄^1`, with `‖σ(t)‖^2 = 8/9` and nontrivial `H^1(G, ℓ^∞(G))`) and
(2) (`ν ∘ σ = 0` with `Hom(G, ℝ) ≠ 0`) under both word-metric conventions simultaneously. -/
theorem mathoverflow_474505_simultaneous_left_right :
    ∃ (S : Finset DoubleLamplighter),
      IsSymmGenSet S ∧
      IsAmenable DoubleLamplighter ∧
      IsCoarseQuotient (leftWordDist S) doubleLampQuotient ∧
      IsCoarseQuotient (rightWordDist S) doubleLampQuotient ∧
      (∀ z : ℤ, ∃ x : DoubleLamplighter, doubleLampQuotient x = (z : ℝ)) ∧
      ∃ (hq : IsCocycleBounded doubleLampQuotient),
        (¬ ∃ u : BoundedFunc DoubleLamplighter,
          ∀ s : DoubleLamplighter,
            coarseCocycle doubleLampQuotient hq s = u - leftShift s u) ∧
        (∃ χ : DoubleLamplighter →* Multiplicative ℝ, ∃ g : DoubleLamplighter,
          Multiplicative.toAdd (χ g) ≠ 0) ∧
        ∃ ν : BoundedFunc DoubleLamplighter →ₗ[ℝ] ℝ,
          IsExtremalMean ν ∧
          (∀ s : DoubleLamplighter, meanCharacter ν doubleLampQuotient hq s = 0) ∧
          ∀ R : GNSRepresentation ν,
            let _ : NormedAddCommGroup R.H := R.instNormed
            IsCoboundaryInGNS R (coarseCocycle doubleLampQuotient hq) ∧
            IsReducedCoboundaryInGNS R (coarseCocycle doubleLampQuotient hq) ∧
            ‖R.embed (coarseCocycle doubleLampQuotient hq (dwShift (ZMod 3)))‖ ^ 2 = 8 / 9 := by
  have hgen : ∀ a : ZMod 3, ∃ z : ℤ, z • (1 : ZMod 3) = a := fun a =>
    ⟨(a.val : ℤ), by simp⟩
  have h := dw_simultaneous_counterexample (A := ZMod 3) (oneA := 1)
    (π := AddMonoidHom.id (ZMod 3)) (box := fun _ => Finset.univ) (m := fun _ => 1)
    hgen rfl (fun _ => Finset.mem_univ 0) (fun _ => zero_lt_one)
    (fun _ => by simp [ZMod.card])
    (fun _ b => by
      have : (Finset.univ.filter fun a : ZMod 3 => a = b) = {b} := by ext a; simp
      change (Finset.univ.filter fun a : ZMod 3 => a = b).card = 1
      rw [this, Finset.card_singleton])
    (by simp) (by simp)
  exact ⟨dwGenSet (1 : ZMod 3), h⟩

/-- Torsion-free simultaneous left/right word-metric counterexample on the `3`-generated metabelian
amenable wreath product `TorsionFreeDoubleWreath = (ℤ × ℤ) ≀ ℤ`, disproving both (1) and (2) with
zero nontrivial torsion elements. -/
theorem mathoverflow_474505_torsionFree :
    (∀ (g : TorsionFreeDoubleWreath) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) ∧
    ∃ (S : Finset TorsionFreeDoubleWreath),
      IsSymmGenSet S ∧
      IsAmenable TorsionFreeDoubleWreath ∧
      IsCoarseQuotient (leftWordDist S) torsionFreeQuotient ∧
      IsCoarseQuotient (rightWordDist S) torsionFreeQuotient ∧
      (∀ z : ℤ, ∃ x : TorsionFreeDoubleWreath, torsionFreeQuotient x = (z : ℝ)) ∧
      ∃ (hq : IsCocycleBounded torsionFreeQuotient),
        (¬ ∃ u : BoundedFunc TorsionFreeDoubleWreath,
          ∀ s : TorsionFreeDoubleWreath,
            coarseCocycle torsionFreeQuotient hq s = u - leftShift s u) ∧
        (∃ χ : TorsionFreeDoubleWreath →* Multiplicative ℝ, ∃ g : TorsionFreeDoubleWreath,
          Multiplicative.toAdd (χ g) ≠ 0) ∧
        ∃ ν : BoundedFunc TorsionFreeDoubleWreath →ₗ[ℝ] ℝ,
          IsExtremalMean ν ∧
          (∀ s : TorsionFreeDoubleWreath, meanCharacter ν torsionFreeQuotient hq s = 0) ∧
          ∀ R : GNSRepresentation ν,
            let _ : NormedAddCommGroup R.H := R.instNormed
            IsCoboundaryInGNS R (coarseCocycle torsionFreeQuotient hq) ∧
            IsReducedCoboundaryInGNS R (coarseCocycle torsionFreeQuotient hq) ∧
            ‖R.embed (coarseCocycle torsionFreeQuotient hq (dwShift ℤ))‖ ^ 2 = 8 / 9 := by
  refine ⟨torsionFreeDoubleWreath_torsionFree, dwGenSet (1 : ℤ), ?_⟩
  let box : ℕ → Finset ℤ := fun N => Finset.Ico 0 (3 * ((N : ℤ) + 1))
  have hcard : ∀ N : ℕ, (box N).card = 3 * (N + 1) := fun N => by
    simp only [box, Int.card_Ico]; omega
  have hfiber : ∀ (N : ℕ) (b : ZMod 3),
      ((box N).filter fun a : ℤ => (Int.castAddHom (ZMod 3)) a = b).card = N + 1 := by
    intro N b
    let r : ℤ := (b.val : ℤ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg b.val
    have hr3 : r < 3 := by have hv : b.val < 3 := ZMod.val_lt b; omega
    have hrb : ((r : ℤ) : ZMod 3) = b := by simp [r]
    have himg : ((box N).filter fun a : ℤ => (a : ZMod 3) = b) =
        (Finset.range (N + 1)).image fun j : ℕ => 3 * (j : ℤ) + r := by
      ext a
      simp only [box, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨ha0, ha1⟩, hab⟩
        have hmod : a % 3 = r := by
          have hcast : ((a % 3 : ℤ) : ZMod 3) = (r : ZMod 3) := by
            have hdiv : a = 3 * (a / 3) + a % 3 := (Int.mul_ediv_add_emod a 3).symm
            conv_lhs => rw [show a % 3 = a - 3 * (a / 3) by omega]
            rw [Int.cast_sub, Int.cast_mul, show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_mul,
              sub_zero, hab, hrb]
          have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by omega)
          have h3 : a % 3 < 3 := Int.emod_lt_of_pos a (by omega)
          have hnat : ((a % 3).toNat : ZMod 3) = (b.val : ZMod 3) := by
            have hc1 : ((a % 3).toNat : ZMod 3) = ((a % 3 : ℤ) : ZMod 3) := by
              rw [← Int.cast_natCast]; congr 1; omega
            rw [hc1, hcast, hrb, ZMod.natCast_zmod_val]
          have hveq := congrArg ZMod.val hnat
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (ZMod.val_lt b)] at hveq
          omega
        let q0 : ℤ := a / 3
        have hdiv : 3 * q0 + r = a := by rw [← hmod]; exact Int.mul_ediv_add_emod a 3
        refine ⟨q0.toNat, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Int.cast_add, Int.cast_mul, show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_mul,
          zero_add, hrb]
    change ((box N).filter fun a : ℤ => (a : ZMod 3) = b).card = N + 1
    rw [himg, Finset.card_image_of_injective _ (fun i j h => by omega), Finset.card_range]
  have hbd_tend : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((3 * (N + 1) : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun N => by
        rw [one_div]
        refine inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1) (by push_cast; linarith))
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hbdry_sub : Filter.Tendsto
      (fun N : ℕ => (((box N).filter fun a : ℤ => a - 1 ∉ box N).card : ℝ) / ((box N).card : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun N => ?_) hbd_tend
    have heq : ((box N).filter fun a : ℤ => a - 1 ∉ box N) = {0} := by
      ext a; simp only [box, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [heq, Finset.card_singleton, hcard, Nat.cast_one]
  have hbdry_add : Filter.Tendsto
      (fun N : ℕ => (((box N).filter fun a : ℤ => a + 1 ∉ box N).card : ℝ) / ((box N).card : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun N => ?_) hbd_tend
    have heq : ((box N).filter fun a : ℤ => a + 1 ∉ box N) = {3 * ((N : ℤ) + 1) - 1} := by
      ext a; simp only [box, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [heq, Finset.card_singleton, hcard, Nat.cast_one]
  exact dw_simultaneous_counterexample (A := ℤ) (oneA := 1) (π := Int.castAddHom (ZMod 3))
    (box := box) (m := fun N => N + 1)
    (fun a => ⟨a, by simp⟩) rfl
    (fun N => Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    (fun N => Nat.succ_pos N) hcard hfiber hbdry_sub hbdry_add

/-- Negative answer to MathOverflow 474505 under both the left-invariant word metric and the
right-invariant word metric: it is false that every coarse quotient map `q : G → ℝ` on a finitely
generated amenable group with bounded `1`-cocycle `σ` induces a nonzero reduced cohomology class in
`H̄^1(G, L^2(ν))` for every extremal left-invariant mean `ν`. -/
theorem not_mathoverflow_474505 :
    (¬ ∀ (G : Type) [Group G] (S : Finset G), IsSymmGenSet S → IsAmenable G →
      ∀ (q : G → ℝ), IsCoarseQuotient (leftWordDist S) q →
        ∀ (hq : IsCocycleBounded q) (ν : BoundedFunc G →ₗ[ℝ] ℝ), IsExtremalMean ν →
          ∀ (R : GNSRepresentation ν), ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq)) ∧
    (¬ ∀ (G : Type) [Group G] (S : Finset G), IsSymmGenSet S → IsAmenable G →
      ∀ (q : G → ℝ), IsCoarseQuotient (rightWordDist S) q →
        ∀ (hq : IsCocycleBounded q) (ν : BoundedFunc G →ₗ[ℝ] ℝ), IsExtremalMean ν →
          ∀ (R : GNSRepresentation ν), ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq)) := by
  obtain ⟨S, hS, hamen, hcqL, hcqR, _, hq, _, _, ν, hν_ext, _, hcob⟩ :=
    mathoverflow_474505_simultaneous_left_right
  let R := buildGNS hν_ext.1
  have hred : IsReducedCoboundaryInGNS R (coarseCocycle doubleLampQuotient hq) := (hcob R).2.1
  exact ⟨fun H => H DoubleLamplighter S hS hamen doubleLampQuotient hcqL hq ν hν_ext R hred,
    fun H => H DoubleLamplighter S hS hamen doubleLampQuotient hcqR hq ν hν_ext R hred⟩

/-- Exact stationary fiber law, three-component mass balance, explicit character formula, and
complete three-phase trichotomy of all extremal left-invariant means on `((ℤ/3ℤ) ≀ ℤ, q)`, with
all three extremal phases nonempty. -/
theorem lamplighter_invariantMean_law_and_trichotomy (hq : IsCocycleBounded lampQuotient) :
    (∀ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ, IsInvariantMean ν →
      (∀ m : ℤ, ν (lampLevelInd m) = (1 / 2 : ℝ) ^ m.natAbs * ν (lampLevelInd 0)) ∧
      (∀ M : ℕ, ν (lampUpperTail M) = upperEscape ν + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0)) ∧
      (∀ M : ℕ, ν (lampLowerTail M) = lowerEscape ν + (1 / 2 : ℝ) ^ M * ν (lampLevelInd 0)) ∧
      0 ≤ upperEscape ν ∧ 0 ≤ lowerEscape ν ∧
      3 * ν (lampLevelInd 0) + upperEscape ν + lowerEscape ν = 1 ∧
      meanCharacter ν lampQuotient hq lampFlip = 0 ∧
      meanCharacter ν lampQuotient hq lampShift = (upperEscape ν - lowerEscape ν) / 3) ∧
    (∀ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ, IsExtremalMean ν →
      (ν (lampLevelInd 0) = 1 / 3 ∧ upperEscape ν = 0 ∧ lowerEscape ν = 0 ∧
        meanCharacter ν lampQuotient hq lampShift = 0 ∧
        ∀ R : GNSRepresentation ν, IsCoboundaryInGNS R (coarseCocycle lampQuotient hq)) ∨
      (ν (lampLevelInd 0) = 0 ∧ upperEscape ν = 1 ∧ lowerEscape ν = 0 ∧
        meanCharacter ν lampQuotient hq lampShift = 1 / 3 ∧
        ∀ R : GNSRepresentation ν, ¬ IsReducedCoboundaryInGNS R (coarseCocycle lampQuotient hq)) ∨
      (ν (lampLevelInd 0) = 0 ∧ upperEscape ν = 0 ∧ lowerEscape ν = 1 ∧
        meanCharacter ν lampQuotient hq lampShift = -(1 / 3) ∧
        ∀ R : GNSRepresentation ν, ¬ IsReducedCoboundaryInGNS R (coarseCocycle lampQuotient hq))) ∧
    (∃ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ, IsExtremalMean ν ∧ ν (lampLevelInd 0) = 1 / 3) ∧
    (∃ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ, IsExtremalMean ν ∧ upperEscape ν = 1) ∧
    (∃ ν : BoundedFunc Lamplighter →ₗ[ℝ] ℝ, IsExtremalMean ν ∧ lowerEscape ν = 1) := by
  refine ⟨fun ν hν => ⟨lamp_stationary_law hν, lamp_mass_balance_and_character hν hq⟩,
    fun ν hν_ext => ?_, lamp_exists_extremal_tight, ?_, ?_⟩
  · have hν : IsInvariantMean ν := hν_ext.1
    have hch := (lamp_mass_balance_and_character hν hq).2.2.2.2.2.2
    rcases lamp_extremal_trichotomy hν_ext with ⟨hp, hu, hl⟩ | ⟨hp, hu, hl⟩ | ⟨hp, hu, hl⟩
    · refine Or.inl ⟨hp, hu, hl, by rw [hch, hu, hl]; norm_num, fun R => ?_⟩
      obtain ⟨⟨ξ, hcob, _, _⟩, _⟩ := lamp_tight_phase_coboundary hν hp hq R
      exact ⟨ξ, hcob⟩
    · have hct : meanCharacter ν lampQuotient hq lampShift = 1 / 3 := by
        rw [hch, hu, hl]; norm_num
      refine Or.inr (Or.inl ⟨hp, hu, hl, hct, fun R =>
        (character_nonzero_implies_reduced_nonzero hν R lampQuotient hq).2.2
          ⟨lampShift, by rw [hct]; norm_num⟩⟩)
    · have hct : meanCharacter ν lampQuotient hq lampShift = -(1 / 3) := by
        rw [hch, hu, hl]; norm_num
      refine Or.inr (Or.inr ⟨hp, hu, hl, hct, fun R =>
        (character_nonzero_implies_reduced_nonzero hν R lampQuotient hq).2.2
          ⟨lampShift, by rw [hct]; norm_num⟩⟩)
  · obtain ⟨ν, hν, hu⟩ := lamp_exists_extremal_escape true
    exact ⟨ν, hν, by simpa using hu⟩
  · obtain ⟨ν, hν, hl⟩ := lamp_exists_extremal_escape false
    exact ⟨ν, hν, by simpa using hl⟩

/-- Universal separation of Questions (1) and (2) on the virtually abelian quadratic-growth group
`DihedralProd = D_∞ × D_∞`: `dihedralQuotient` is simultaneously a coarse quotient map for both the
left-invariant and right-invariant word metrics, and for every left-invariant mean `ν` (including
every extremal one) the additive character `ν ∘ σ` vanishes identically while `[σ] ≠ 0` in the
reduced cohomology `H̄^1(G, L^2(ν))`. -/
theorem dihedralProd_universal_separation :
    ∃ (S : Finset DihedralProd),
      IsSymmGenSet S ∧
      HasQuadraticGrowth S ∧
      IsAmenable DihedralProd ∧
      (∃ ν : BoundedFunc DihedralProd →ₗ[ℝ] ℝ, IsExtremalMean ν) ∧
      IsCoarseQuotient (leftWordDist S) dihedralQuotient ∧
      IsCoarseQuotient (rightWordDist S) dihedralQuotient ∧
      ∃ hq : IsCocycleBounded dihedralQuotient,
        ∀ ν : BoundedFunc DihedralProd →ₗ[ℝ] ℝ, IsInvariantMean ν →
          (∀ s : DihedralProd, meanCharacter ν dihedralQuotient hq s = 0) ∧
          ∀ R : GNSRepresentation ν,
            ¬ IsReducedCoboundaryInGNS R (coarseCocycle dihedralQuotient hq) :=
  ⟨dihedralGenSet, dihedralProd_separation_core⟩

/-- Positive converse I (quadratic growth): for every finitely generated group `G` of at most
quadratic word-ball growth, every coarse quotient map `q : G → ℝ` for the right-invariant word
metric, and every left-invariant mean `ν` on `ℓ^∞(G)`, the `1`-cocycle `σ` is never an exact
`1`-coboundary in `L^2(ν)`. -/
theorem quadraticGrowth_unreduced_cohomology_nonzero {G : Type u} [Group G]
    {S : Finset G} (hS : IsSymmGenSet S) (hgrowth : HasQuadraticGrowth S)
    {q : G → ℝ} (hq_cq : IsCoarseQuotient (rightWordDist S) q) (hq : IsCocycleBounded q)
    {ν : BoundedFunc G →ₗ[ℝ] ℝ} (hν : IsInvariantMean ν) (R : GNSRepresentation ν) :
    ¬ IsCoboundaryInGNS R (coarseCocycle q hq) :=
  quadraticGrowth_not_coboundary hS hgrowth hq_cq hq hν R

/-- Positive converse II (commutative groups): for every finitely generated commutative group `G`
and every coarse quotient map `q : G → ℝ`, `G` is amenable, `σ` is bounded, and there exists an
extremal invariant mean `ν` on `ℓ^∞(G)` for which `ν ∘ σ ≠ 0` and hence `[σ] ≠ 0` in the reduced
cohomology `H̄^1(G, L^2(ν))`. -/
theorem abelian_exists_extremal_character_nonzero {G : Type u} [CommGroup G]
    {S : Finset G} (hS : IsSymmGenSet S)
    {q : G → ℝ} (hq_cq : IsCoarseQuotient (leftWordDist S) q) :
    IsAmenable G ∧
    ∃ (hq : IsCocycleBounded q) (ν : BoundedFunc G →ₗ[ℝ] ℝ),
      IsExtremalMean ν ∧
      (∃ s ∈ S, meanCharacter ν q hq s ≠ 0) ∧
      ∀ R : GNSRepresentation ν, ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq) :=
  abelian_exists_extremal_nonzero_core hS hq_cq

/-- Positive converse III (infinite cyclic group `ℤ`): for every coarse quotient map `q : ℤ → ℝ`
and every invariant mean `ν` on `ℓ^∞(ℤ)` (not merely extremal ones), the additive character
`(ν ∘ σ)(1)` is nonzero and `[σ] ≠ 0` in `H̄^1(ℤ, L^2(ν))`. -/
theorem int_forall_mean_character_nonzero
    {q : Multiplicative ℤ → ℝ}
    (hq_cq : IsCoarseQuotient
      (leftWordDist ({Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} :
        Finset (Multiplicative ℤ))) q) :
    IsSymmGenSet ({Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} :
      Finset (Multiplicative ℤ)) ∧
    ∃ hq : IsCocycleBounded q,
      ∀ ν : BoundedFunc (Multiplicative ℤ) →ₗ[ℝ] ℝ, IsInvariantMean ν →
        meanCharacter ν q hq (Multiplicative.ofAdd 1) ≠ 0 ∧
        ∀ R : GNSRepresentation ν, ¬ IsReducedCoboundaryInGNS R (coarseCocycle q hq) :=
  int_forall_mean_nonzero_core hq_cq

end Mathoverflow474505

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474505.main) := fun H =>
  Mathoverflow474505.not_mathoverflow_474505.1 fun G _ S hS hamen q hcq hq ν hν R =>
    H G S hS hamen q hcq hq ν hν
      { H := R.H
        instNormed := R.instNormed
        instInner := R.instInner
        instComplete := R.instComplete
        embed := R.embed
        dense_embed := R.dense_embed
        inner_embed := R.inner_embed
        act := R.act
        act_one := R.act_one
        act_mul := R.act_mul
        act_embed := R.act_embed }

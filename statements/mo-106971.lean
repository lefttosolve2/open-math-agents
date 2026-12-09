import Mathlib

/-!
# Homotopy type of TOP(4)/PL(4)

Source: https://mathoverflow.net/questions/106971 (Ricardo Andrade, 11 September 2012; CC BY-SA 3.0).

> It is known (e.g. the Kirby-Siebenmann book) that `TOP(n)/PL(n) ≃ K(ℤ/2, 3)` for `n > 4`.
> I believe it is also known that `TOP(4)/PL(4) → K(ℤ/2, 3)` is 5-connected. Is it known
> whether `TOP(4)/PL(4)` is not equivalent to `K(ℤ/2, 3)`?

`main` states the proposition the question asks about: `TOP(4)/PL(4)` is not equivalent to
`K(ℤ/2, 3)`. The question gives no answer, so the claim "not equivalent" is stated, to be
proved or refuted. Equivalence is read as weak homotopy equivalence, i.e. agreement of all
homotopy groups with those of `K(ℤ/2, 3)` (`HasHomotopyTypeKZ23`): a model-independent
reading, since both spaces have the homotopy type of CW complexes, and then weak
equivalence and homotopy equivalence agree by Whitehead's theorem.

Conventions and definitions, following the source's own list:

* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` and the standard `k`-simplex `Δᵏ` is
  `stdSimplex ℝ (Fin (k + 1))`, the set of barycentric coordinates.
* `TOP n` is the group of self-homeomorphisms of `ℝⁿ` with the compact-open topology,
  i.e. the subspace topology from the embedding into `C(ℝⁿ, ℝⁿ)` (`ContinuousMap.compactOpen`).
* `PL n` is `|PL_S(n)|`, the geometric realization (`SSet.toTop`) of the simplicial group
  `PL_S(n)` whose `k`-simplices are the homeomorphisms `Δᵏ × ℝⁿ → Δᵏ × ℝⁿ` commuting with
  the projection onto `Δᵏ`, whose second coordinate is piecewise affine (`PLSimplex`).
  A PL simplex is displayed through its adjoint `σ : Δᵏ → TOP n`, `σ t v = (F (t, v)).2`,
  as in the source's fourth bullet (where `TOP_S(n)` is the singular complex of `TOP n`);
  the inclusion of simplicial sets `PL_S(n) ↪ TOP_S(n)` is `PLtoSingular n`.
* Piecewise affine means affine on the members of a finite cover by polyhedra: a polyhedron
  is a finite intersection of closed half-spaces (`IsPolyhedron`), and a map is piecewise
  affine on a set when it is affine on the trace on that set of each member of a finite
  polyhedral cover of it (`IsPiecewiseAffineOn`). For a homeomorphism of a polyhedron this
  is the usual piecewise linear condition, allowing any finite polyhedral subdivision.
* `PL n → TOP n` (`canonicalMap n`) is the map of the source's third bullet (a continuous
  map of topological groups), obtained from the inclusion of simplicial sets by the
  adjunction `sSetTopAdj : SSet.toTop ⊣ TopCat.toSSet`.
* `TOP(n)/PL(n)` is defined in the source as the homotopy fibre of `BPL(n) → BTOP(n)` (it is
  not a group quotient). For a continuous homomorphism `G → H` of topological groups, the
  homotopy fibre of `BG → BH` is weakly equivalent to the homotopy fibre of `G → H` (fibre
  sequence `H/G → BG → BH`); so `TOPoverPL n` is the homotopy fibre of `canonicalMap n` at
  the identity homeomorphism, in the path-space model `HomotopyFiber`.

Not stated here: the first part of the question, `TOP(n)/PL(n) ≃ K(ℤ/2, 3)` for `n > 4`,
and the 5-connectedness of `TOP(4)/PL(4) → K(ℤ/2, 3)`; only the final question is `main`.
-/

namespace OMA.S_mo_106971

open CategoryTheory

/-- ℝⁿ. -/
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The standard topological `k`-simplex `Δᵏ`. -/
abbrev Simplex (k : ℕ) := stdSimplex ℝ (Fin (k + 1))

/-- `TOP(n)`, the group of self-homeomorphisms of `ℝⁿ`. -/
abbrev TOP (n : ℕ) := Euclidean n ≃ₜ Euclidean n

/-- The compact-open topology on `TOP(n)`, induced from `C(ℝⁿ, ℝⁿ)`. -/
noncomputable instance TOP.instTopologicalSpace (n : ℕ) : TopologicalSpace (TOP n) :=
  TopologicalSpace.induced (fun f : TOP n => (⟨f, f.continuous⟩ : C(Euclidean n, Euclidean n)))
    ContinuousMap.compactOpen

/-- A polyhedron: a finite intersection of closed half-spaces. -/
def IsPolyhedron {E : Type} [AddCommGroup E] [Module ℝ E] (P : Set E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (φ : ι → E →ᵃ[ℝ] ℝ) (c : ι → ℝ), P = {x | ∀ i, φ i x ≤ c i}

/-- `f` is piecewise affine on `s`: affine on the trace on `s` of each member of a finite
polyhedral cover of `s`. -/
def IsPiecewiseAffineOn {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (s : Set E) (f : s → F) : Prop :=
  ∃ pieces : Finset (Set E),
    (∀ x ∈ s, ∃ P ∈ pieces, (x : E) ∈ P) ∧
    (∀ P ∈ pieces, IsPolyhedron P) ∧
    ∀ P ∈ pieces, ∃ A : E →ᵃ[ℝ] F, ∀ x (hx : x ∈ P) (hxs : x ∈ s), f ⟨x, hxs⟩ = A x

/-- The ambient space `ℝ^{k+1} × ℝⁿ` of `Δᵏ × ℝⁿ`. -/
abbrev Ambient (n k : ℕ) := (Fin (k + 1) → ℝ) × Euclidean n

/-- `Δᵏ × ℝⁿ` inside `ℝ^{k+1} × ℝⁿ`. -/
abbrev simplexProd (n k : ℕ) : Set (Ambient n k) := {p | p.1 ∈ Simplex k}

/-- The affine map `(x, v) ↦ (map φ x, v)` of ambient spaces underlying `Δᵐ → Δᵏ`, for a
monotone `φ : Fin (m + 1) → Fin (k + 1)`. -/
noncomputable def simplexAffine {n m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) :
    Ambient n m →ᵃ[ℝ] Ambient n k :=
  { toFun := fun p => ((FunOnFinite.linearMap ℝ ℝ φ) p.1, p.2)
    linear := ((FunOnFinite.linearMap ℝ ℝ φ).comp (LinearMap.fst ℝ _ _)).prod
      (LinearMap.snd ℝ _ _)
    map_vadd' := fun p q => Prod.ext (by simp [map_add]) (by simp) }

/-- The `k`-simplices of `PL_S(n)`: homeomorphisms of `Δᵏ × ℝⁿ` over `Δᵏ` whose second
coordinate is piecewise affine, displayed by the adjoint continuous map `Δᵏ → TOP(n)`
(`σ t v = (F (t, v)).2`). -/
noncomputable def PLSimplex (n k : ℕ) : Type :=
  { σ : C(Simplex k, TOP n) // IsPiecewiseAffineOn (simplexProd n k) (fun p => σ.1 ⟨p.1.1, p.2⟩ p.1.2) }

/-- The pullback of a PL simplex along a monotone map `φ : [m] → [k]`: the simplicial map of
`PL_S(n)` given by `(t, v) ↦ (t, (F (φ t, v)).2)`, whose adjoint is `σ ∘ φ`. -/
noncomputable def PLSimplex.pull {n m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    (σ : PLSimplex n k) : PLSimplex n m :=
  ⟨⟨fun t => σ.1 (stdSimplex.map φ t), σ.1.continuous.comp (stdSimplex.continuous_map φ)⟩, by
    classical
    obtain ⟨pieces, hcover, hpoly, haff⟩ := σ.2
    let B : Ambient n m →ᵃ[ℝ] Ambient n k := simplexAffine (n := n) φ
    have hB : ∀ (p : Ambient n m) (hp : p.1 ∈ Simplex m),
        (B p).1 = stdSimplex.map φ ⟨p.1, hp⟩ :=
      fun p hp => (stdSimplex.map_coe φ ⟨p.1, hp⟩).symm
    refine ⟨pieces.image (fun Q => B ⁻¹' Q), ?_, ?_, ?_⟩
    · intro x hx
      have hBs : B x ∈ simplexProd n k := by
        show (B x).1 ∈ Simplex k
        rw [hB x hx]
        exact (stdSimplex.map φ ⟨x.1, hx⟩).2
      obtain ⟨Q, hQ, hxQ⟩ := hcover (B x) hBs
      exact ⟨B ⁻¹' Q, Finset.mem_image.mpr ⟨Q, hQ, rfl⟩, hxQ⟩
    · intro P hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨ι, hι, ψ, c, hQeq⟩ := hpoly Q hQ
      exact ⟨ι, hι, fun i => (ψ i).comp B, c, by ext x; simp [hQeq]⟩
    · intro P hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨A, hA⟩ := haff Q hQ
      exact ⟨A.comp B, fun x hxQ hxs => by
        have hBs : B x ∈ simplexProd n k := by
          show (B x).1 ∈ Simplex k
          rw [hB x hxs]
          exact (stdSimplex.map φ ⟨x.1, hxs⟩).2
        have h1 : σ.1 (stdSimplex.map φ ⟨x.1, hxs⟩) x.2 = σ.1 ⟨(B x).1, hBs⟩ x.2 :=
          congrArg (fun g : TOP n => g x.2) (congrArg σ.1 (Subtype.ext (hB x hxs)))
        exact h1.trans (hA (B x) hxQ hBs)⟩⟩

/-- The simplicial set `PL_S(n)` of PL homeomorphisms `Δᵏ × ℝⁿ → Δᵏ × ℝⁿ` over `Δᵏ`. -/
noncomputable def PLSSet (n : ℕ) : SSet where
  obj a := PLSimplex n a.unop.len
  map {a b} f := TypeCat.ofHom (fun σ => PLSimplex.pull (n := n) f.unop.toOrderHom σ)
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply Homeomorph.ext
    intro v
    show σ.1 (stdSimplex.map (⇑(SimplexCategory.Hom.toOrderHom (𝟙 a.unop))) t) v = σ.1 t v
    have h : ⇑(SimplexCategory.Hom.toOrderHom (𝟙 a.unop)) = id := rfl
    rw [h, stdSimplex.map_id_apply]
  map_comp {a b c} f g := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply Homeomorph.ext
    intro v
    show σ.1 (stdSimplex.map (⇑(SimplexCategory.Hom.toOrderHom (f ≫ g).unop)) t) v =
      σ.1 (stdSimplex.map (⇑(SimplexCategory.Hom.toOrderHom f.unop))
        (stdSimplex.map (⇑(SimplexCategory.Hom.toOrderHom g.unop)) t)) v
    rw [show (f ≫ g).unop = g.unop ≫ f.unop from rfl, SimplexCategory.comp_toOrderHom,
      stdSimplex.map_comp_apply]
    rfl

/-- `PL(n) = |PL_S(n)|`, the geometric realization of the simplicial group `PL_S(n)`. -/
noncomputable abbrev PL (n : ℕ) : Type := SSet.toTop.obj (PLSSet n)

/-- The inclusion `PL_S(n) ↪ TOP_S(n)` into the singular complex of `TOP(n)`. -/
noncomputable def PLtoSingular (n : ℕ) :
    PLSSet n ⟶ TopCat.toSSet.obj (TopCat.of (TOP n)) where
  app a := TypeCat.ofHom (fun σ => (TopCat.toSSetObjEquiv (TopCat.of (TOP n)) a).symm σ.1)
  naturality {a b} f := by
    ext : 2
    funext σ
    change (TopCat.toSSetObjEquiv (TopCat.of (TOP n)) b).symm
        (PLSimplex.pull (n := n) f.unop.toOrderHom σ).1 =
      (TopCat.toSSet.obj (TopCat.of (TOP n))).map f.unop.op
        ((TopCat.toSSetObjEquiv (TopCat.of (TOP n)) a).symm σ.1)
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    congr 1

/-- The canonical map of topological groups `PL(n) → TOP(n)`. -/
noncomputable def canonicalMap (n : ℕ) : C(PL n, TOP n) :=
  ((sSetTopAdj.homEquiv (PLSSet n) (TopCat.of (TOP n))).symm (PLtoSingular n)).hom

/-- The homotopy fibre of `p : E → B` at `b`, in the path-space model. -/
abbrev HomotopyFiber {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (b : B) : Type :=
  { q : E × C(unitInterval, B) // q.2 0 = p q.1 ∧ q.2 1 = b }

/-- `TOP(n)/PL(n)`, the homotopy fibre of `BPL(n) → BTOP(n)`, modelled as the homotopy
fibre of `PL(n) → TOP(n)` at the identity (see the conventions above). -/
noncomputable abbrev TOPoverPL (n : ℕ) : Type :=
  HomotopyFiber (canonicalMap n) (Homeomorph.refl (Euclidean n))

/-- `X` has the homotopy type of the Eilenberg–MacLane space `K(ℤ/2, 3)`: it is path
connected, has trivial `π₁` and `π₂`, `π₃ ≅ ℤ/2`, and trivial higher homotopy groups. -/
def HasHomotopyTypeKZ23 (X : Type) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
    (∀ x : X, Subsingleton (HomotopyGroup.Pi 1 X x)) ∧
    (∀ x : X, Subsingleton (HomotopyGroup.Pi 2 X x)) ∧
    (∀ x : X, Nonempty (HomotopyGroup.Pi 3 X x ≃* Multiplicative (ZMod 2))) ∧
    (∀ (k : ℕ) (x : X), 4 ≤ k → Subsingleton (HomotopyGroup.Pi k X x))

/-- Is `TOP(4)/PL(4)` not equivalent to `K(ℤ/2, 3)`? -/
theorem main : ¬ HasHomotopyTypeKZ23 (TOPoverPL 4) := by
  sorry

end OMA.S_mo_106971

import Mathlib

/-!
# Why "non-linear similarity" is the same as equivalence of representations for connected Lie groups?

Source: https://mathoverflow.net/questions/165197
Credit: @SirMacke

Let `G` be a compact Lie group and `V` a finite-dimensional orthogonal `G`-representation, and let
`S^V = D(V)/S(V)` (unit disk with its boundary sphere collapsed to a point). Cappell and Shaneson
showed that for some finite groups there are inequivalent `V`, `W` with `S^V`, `S^W` of the same
`G`-homotopy type. The source asks why (as claimed by Smoller and Wasserman, Invent. Math. 100
(1990)) this cannot happen for compact *connected* Lie groups. We state that claim:

if `G` is a compact connected Lie group and `V`, `W` are finite-dimensional orthogonal
`G`-representations such that `S^V` and `S^W` are `G`-homotopy equivalent, then `V` and `W` are
equivalent `G`-representations.

Conventions.
* All types live in `Type` (universe 0), which loses nothing for these finite-dimensional objects.
* Lie group: a smooth (`C^∞`) real Lie group modelled on a finite-dimensional real normed space,
  compact and connected.
* Orthogonal representation: a group homomorphism `ρ : G →* (V ≃ₗᵢ[ℝ] V)` into the linear
  isometries of a finite-dimensional real inner product space, with `(g, v) ↦ ρ g v` continuous.
* `S^V` is the quotient topological space of the closed unit ball by the relation collapsing the
  unit sphere to one point; `G` acts on it through `ρ` (which preserves the ball and the sphere).
* `G`-homotopy equivalence (unpointed, as in the source): continuous `G`-maps `f : S^V → S^W`,
  `k : S^W → S^V` such that `k ∘ f` and `f ∘ k` are homotopic to the identities through
  `G`-homotopies (every stage of the homotopy is a `G`-map).
* Equivalence of representations: a real linear isomorphism `V ≃ W` intertwining `ρ` and `σ`.
-/

namespace OMA.S_mo_165197

open Metric Manifold ContDiff

/-- The relation on `D(V)` collapsing the unit sphere `S(V)` to a point. -/
def collapseSetoid (V : Type*) [NormedAddCommGroup V] : Setoid (closedBall (0 : V) 1) where
  r x y := x = y ∨ ((x : V) ∈ sphere (0 : V) 1 ∧ (y : V) ∈ sphere (0 : V) 1)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)
      trans := fun h₁ h₂ => by
        rcases h₁ with h₁ | h₁
        · subst h₁; exact h₂
        · rcases h₂ with h₂ | h₂
          · subst h₂; exact Or.inr h₁
          · exact Or.inr ⟨h₁.1, h₂.2⟩ }

/-- `S^V = D(V)/S(V)`. -/
abbrev SV (V : Type*) [NormedAddCommGroup V] : Type _ := Quotient (collapseSetoid V)

/-- A linear isometry maps the closed unit ball to itself. -/
def ballMap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗᵢ[ℝ] V) :
    closedBall (0 : V) 1 → closedBall (0 : V) 1 :=
  fun x => ⟨e x, by
    have hx := x.2
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [LinearIsometryEquiv.norm_map]
    exact hx⟩

/-- The induced self-map of `S^V`. -/
def sAct {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : V ≃ₗᵢ[ℝ] V) :
    SV V → SV V :=
  Quotient.map (ballMap e) (by
    rintro x y (h | ⟨hx, hy⟩)
    · exact Or.inl (by rw [h])
    · refine Or.inr ⟨?_, ?_⟩
      · show e x ∈ sphere (0 : V) 1
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp hx
      · show e y ∈ sphere (0 : V) 1
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp hy)

/-- A `G`-map `S^V → S^W`. -/
def IsGMap {G V W : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (σ : G →* (W ≃ₗᵢ[ℝ] W)) (f : SV V → SV W) : Prop :=
  ∀ (g : G) (x : SV V), f (sAct (ρ g) x) = sAct (σ g) (f x)

/-- `f₀` and `f₁` are homotopic through `G`-maps. -/
def GHomotopic {G V W : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (σ : G →* (W ≃ₗᵢ[ℝ] W)) (f₀ f₁ : C(SV V, SV W)) : Prop :=
  ∃ H : ContinuousMap.Homotopy f₀ f₁,
    ∀ t : unitInterval, IsGMap ρ σ (fun x => H (t, x))

/-- `S^V` and `S^W` have the same `G`-homotopy type. -/
def GHomotopyEquivalent {G V W : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (σ : G →* (W ≃ₗᵢ[ℝ] W)) : Prop :=
  ∃ (f : C(SV V, SV W)) (k : C(SV W, SV V)),
    IsGMap ρ σ f ∧ IsGMap σ ρ k ∧
      GHomotopic ρ ρ (k.comp f) (ContinuousMap.id _) ∧
      GHomotopic σ σ (f.comp k) (ContinuousMap.id _)

theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      [CompactSpace G] [ConnectedSpace G]
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (_ : Continuous fun p : G × V => ρ p.1 p.2)
      (σ : G →* (W ≃ₗᵢ[ℝ] W)) (_ : Continuous fun p : G × W => σ p.1 p.2),
      GHomotopyEquivalent ρ σ →
        ∃ L : V ≃ₗ[ℝ] W, ∀ (g : G) (v : V), L (ρ g v) = σ g (L v) := by
  sorry

end OMA.S_mo_165197

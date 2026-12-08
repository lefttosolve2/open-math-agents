import Mathlib

/-!
# Characterizations of product groups under quasi-isometry

Source: https://mathoverflow.net/questions/150071
Credit: @SirMacke

Question: if all the asymptotic cones of a finitely generated group are the product of a metric
tree with the real line, is the group quasi-isometric to a product of a hyperbolic group with `ℤ`?
We state the positive answer.

Conventions (standard, e.g. Druțu–Kapovich, *Geometric group theory*):
* `G` carries the word metric of a finite generating set `S` (graph distance in the Cayley graph).
* An asymptotic cone `Cone_ω(G, d)` is taken for a non-principal ultrafilter `ω` on `ℕ` and a
  scaling sequence `d n > 0` with `ω-lim d n = ∞`; base point `1` (any base point gives an
  isometric cone since `G` acts transitively by isometries). Its points are the sequences `x` with
  `wordDist (x n) 1 ≤ C * d n` for `ω`-almost all `n`, and the (pseudo)distance is the `ω`-limit of
  `wordDist (x n) (y n) / d n` (for these bounded sequences the `ω`-limit equals `limsup` along `ω`).
  The cone is the metric quotient; a surjective bi-Lipschitz map from the sequences to `T × ℝ`
  is the same as a bi-Lipschitz bijection from that quotient.
* "is the product of a metric tree with the real line" is read up to bi-Lipschitz equivalence,
  the reading invariant under change of generating set and under quasi-isometry (the asymptotic
  cones of `H × ℤ` are the products `T × ℝ` only up to bi-Lipschitz equivalence for general word
  metrics); all the usual product metrics on `T × ℝ` are bi-Lipschitz equivalent, Mathlib's is the
  sup metric. The tree `T` may depend on the cone.
* A metric tree (ℝ-tree) is a geodesic metric space satisfying the 0-hyperbolic four-point
  condition. A group is hyperbolic if its word metric for some finite generating set is
  Gromov hyperbolic (four-point condition with some `δ`).
* `H × ℤ` carries the ℓ¹ product of the word metric of `H` and the usual metric of `ℤ`
  (quasi-isometric to any word metric on `H × ℤ`).
-/

namespace OMA.S_mo_150071

/-- The Cayley graph of `G` with respect to `S`: `g` is adjacent to `g * s` for `s ∈ S`. -/
def cayley {G : Type} [Group G] (S : Set G) : SimpleGraph G where
  Adj g h := g ≠ h ∧ ∃ s ∈ S, h = g * s ∨ g = h * s
  symm := ⟨fun g h ⟨hne, s, hs, h1⟩ => ⟨hne.symm, s, hs, h1.symm⟩⟩
  loopless := ⟨fun g ⟨h, _⟩ => h rfl⟩

/-- The word metric of `S` on `G`. -/
noncomputable def wordDist {G : Type} [Group G] (S : Set G) (g h : G) : ℝ :=
  ((cayley S).dist g h : ℝ)

/-- `S` is a finite generating set of `G`. -/
def IsFinGenSet {G : Type} [Group G] (S : Set G) : Prop :=
  S.Finite ∧ Subgroup.closure S = ⊤

/-- Gromov hyperbolicity (four-point condition with constant `δ`). -/
def IsGromovHyperbolic {X : Type} (d : X → X → ℝ) : Prop :=
  ∃ δ : ℝ, ∀ x y z w : X, d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ

/-- A metric tree (ℝ-tree): a geodesic, 0-hyperbolic metric space. -/
def IsRealTree (T : Type) [MetricSpace T] : Prop :=
  (∀ x y : T, ∃ γ : ℝ → T, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (dist x y), ∀ t ∈ Set.Icc (0 : ℝ) (dist x y),
        dist (γ s) (γ t) = |s - t|) ∧
    ∀ x y z w : T, dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z)

/-- `f` is a quasi-isometry from `(X, dX)` to `(Y, dY)`. -/
def IsQuasiIsometry {X Y : Type} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∃ K C : ℝ, 1 ≤ K ∧ 0 ≤ C ∧
    (∀ x x' : X, dX x x' / K - C ≤ dY (f x) (f x') ∧ dY (f x) (f x') ≤ K * dX x x' + C) ∧
    ∀ y : Y, ∃ x : X, dY (f x) y ≤ C

/-- The sequences giving points of the asymptotic cone `Cone_ω(G, d)` (base point `1`). -/
def IsConeSeq {G : Type} [Group G] (S : Set G) (ω : Ultrafilter ℕ) (d : ℕ → ℝ)
    (x : ℕ → G) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in (ω : Filter ℕ), wordDist S (x n) 1 ≤ C * d n

/-- The distance in the asymptotic cone: the `ω`-limit of `wordDist (x n) (y n) / d n`. -/
noncomputable def coneDist {G : Type} [Group G] (S : Set G) (ω : Ultrafilter ℕ) (d : ℕ → ℝ)
    (x y : ℕ → G) : ℝ :=
  Filter.limsup (fun n => wordDist S (x n) (y n) / d n) (ω : Filter ℕ)

/-- The asymptotic cone `Cone_ω(G, d)` is bi-Lipschitz equivalent to `T × ℝ` for a metric tree `T`. -/
def ConeIsTreeTimesLine {G : Type} [Group G] (S : Set G) (ω : Ultrafilter ℕ) (d : ℕ → ℝ) :
    Prop :=
  ∃ (T : Type) (_ : MetricSpace T), IsRealTree T ∧
    ∃ (φ : {x : ℕ → G // IsConeSeq S ω d x} → T × ℝ) (K : ℝ), 1 ≤ K ∧
      Function.Surjective φ ∧
      ∀ x y, coneDist S ω d x.1 y.1 / K ≤ dist (φ x) (φ y) ∧
        dist (φ x) (φ y) ≤ K * coneDist S ω d x.1 y.1

theorem main :
    ∀ (G : Type) [Group G] (S : Set G), IsFinGenSet S →
      (∀ ω : Ultrafilter ℕ, (ω : Filter ℕ) ≤ Filter.cofinite →
        ∀ d : ℕ → ℝ, (∀ n, 0 < d n) → Filter.Tendsto d (ω : Filter ℕ) Filter.atTop →
          ConeIsTreeTimesLine S ω d) →
      ∃ (H : Type) (_ : Group H) (SH : Set H), IsFinGenSet SH ∧
        IsGromovHyperbolic (wordDist SH) ∧
        ∃ f : G → H × ℤ, IsQuasiIsometry (wordDist S)
          (fun p q : H × ℤ => wordDist SH p.1 q.1 + |((p.2 - q.2 : ℤ) : ℝ)|) f := by
  sorry

end OMA.S_mo_150071

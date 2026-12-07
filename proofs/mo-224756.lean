import OMAStatements.S_mo_224756
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Satisfiability
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.Field

namespace Mathoverflow224756

section

universe u

/-- The subset of an `L`-structure `M` defined by a bounded formula `phi` in `k + 1` variables,
where the last variable is the point variable `x` and the first `k` variables are instantiated
by the parameter tuple `a : Fin k -> M`. -/
def basicSet {L : FirstOrder.Language} {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) (M : Type u) [L.Structure M]
    (a : Fin k → M) : Set M :=
  {x : M | φ.Realize default (Fin.snoc a x)}

/-- The definable zero-neighborhood basis `{phi(M, a) | a : Fin k -> M}` in `M`. -/
def basisFamily {L : FirstOrder.Language} {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) (M : Type u) [L.Structure M] : Set (Set M) :=
  Set.range (basicSet φ M)

/-- Compatibility of a `Field` structure on `M` with the `FirstOrder.Language.ring` reduct of a
`(FirstOrder.Language.ring.sum L')`-structure on `M`. -/
def IsRingCompatible {L' : FirstOrder.Language.{u, u}} (M : Type u)
    [(FirstOrder.Language.ring.sum L').Structure M] [Field M] : Prop :=
  (∀ x : Fin 2 → M,
    FirstOrder.Language.Structure.funMap
      (L := FirstOrder.Language.ring.sum L') (Sum.inl FirstOrder.Ring.addFunc) x = x 0 + x 1) ∧
  (∀ x : Fin 2 → M,
    FirstOrder.Language.Structure.funMap
      (L := FirstOrder.Language.ring.sum L') (Sum.inl FirstOrder.Ring.mulFunc) x = x 0 * x 1) ∧
  (∀ x : Fin 1 → M,
    FirstOrder.Language.Structure.funMap
      (L := FirstOrder.Language.ring.sum L') (Sum.inl FirstOrder.Ring.negFunc) x = -x 0) ∧
  (∀ x : Fin 0 → M,
    FirstOrder.Language.Structure.funMap
      (L := FirstOrder.Language.ring.sum L') (Sum.inl FirstOrder.Ring.zeroFunc) x = 0) ∧
  (∀ x : Fin 0 → M,
    FirstOrder.Language.Structure.funMap
      (L := FirstOrder.Language.ring.sum L') (Sum.inl FirstOrder.Ring.oneFunc) x = 1)

/-- Witness data making an `L`-structure `M` (for `L = FirstOrder.Language.ring.sum L'`) a
Hausdorff topological `L`-field with open zero-neighborhood basis defined by `phi`. -/
def IsTopologicalLFieldWithBasis {L' : FirstOrder.Language.{u, u}} {k : ℕ}
    (φ : (FirstOrder.Language.ring.sum L').BoundedFormula Empty (k + 1))
    (M : Type u) [(FirstOrder.Language.ring.sum L').Structure M]
    (hF : Field M) (τ : TopologicalSpace M) : Prop :=
  @IsRingCompatible L' M _ hF ∧
  @IsTopologicalDivisionRing M hF.toDivisionRing τ ∧
  @T2Space M τ ∧
  (∀ (n : ℕ) (f : (FirstOrder.Language.ring.sum L').Functions n),
    @Continuous (Fin n → M) M
      (@Pi.topologicalSpace (Fin n) (fun _ => M) (fun _ => τ)) τ
      (FirstOrder.Language.Structure.funMap f)) ∧
  (@nhds M τ hF.toZero.zero).HasBasis (fun _ : Fin k → M => True) (basicSet φ M) ∧
  ∀ a : Fin k → M, @IsOpen M τ (basicSet φ M a)

/-- A first-order theory `T` in `L = FirstOrder.Language.ring.sum L'` is a topological `L`-theory
of fields (in the sense of Pillay and Guzy--Point) with basis formula `phi` if every model `M`
of `T` admits a compatible field structure and a Hausdorff field topology in which all
`L`-functions are continuous and `{phi(M, a) | a : Fin k -> M}` is an open zero-neighborhood
basis. -/
def IsPillayTopologicalFieldTheory (L' : FirstOrder.Language.{u, u}) {k : ℕ}
    (T : (FirstOrder.Language.ring.sum L').Theory)
    (φ : (FirstOrder.Language.ring.sum L').BoundedFormula Empty (k + 1)) : Prop :=
  ∀ (M : Type u) [(FirstOrder.Language.ring.sum L').Structure M], T.Model M →
    ∃ (hF : Field M),
      @IsRingCompatible L' M _ hF ∧
      ∃ (τ : TopologicalSpace M),
        @IsTopologicalDivisionRing M hF.toDivisionRing τ ∧
        @T2Space M τ ∧
        (∀ (n : ℕ) (f : (FirstOrder.Language.ring.sum L').Functions n),
          @Continuous (Fin n → M) M
            (@Pi.topologicalSpace (Fin n) (fun _ => M) (fun _ => τ)) τ
            (FirstOrder.Language.Structure.funMap f)) ∧
        (@nhds M τ hF.toZero.zero).HasBasis (fun _ : Fin k → M => True) (basicSet φ M) ∧
        ∀ a : Fin k → M, @IsOpen M τ (basicSet φ M a)

/-- Strengthened strictly non-discrete variant of `IsPillayTopologicalFieldTheory` requiring in
addition `Not (DiscreteTopology M)` on every model of `T`. -/
def IsNonDiscretePillayFieldTheory (L' : FirstOrder.Language.{u, u}) {k : ℕ}
    (T : (FirstOrder.Language.ring.sum L').Theory)
    (φ : (FirstOrder.Language.ring.sum L').BoundedFormula Empty (k + 1)) : Prop :=
  ∀ (M : Type u) [(FirstOrder.Language.ring.sum L').Structure M], T.Model M →
    ∃ (hF : Field M) (τ : TopologicalSpace M),
      IsTopologicalLFieldWithBasis φ M hF τ ∧ ¬ @DiscreteTopology M τ

/-- A first-order theory `T` is model-complete if every `L`-embedding between models of `T` is an
elementary embedding. -/
def IsModelComplete {L : FirstOrder.Language.{u, u}} (T : L.Theory) : Prop :=
  ∀ (M N : Type u) [L.Structure M] [L.Structure N], T.Model M → T.Model N →
    ∀ (ι : L.Embedding M N) (n : ℕ) (ψ : L.BoundedFormula Empty n) (v : Fin n → M),
      ψ.Realize default (ι ∘ v) ↔ ψ.Realize default v

/-- Topological `L`-extension condition (Definition 2.2 of Guzy and Point): `iota` is an
`L`-embedding preserving inversion (hence an `L u {inv}`-substructure) and every basic zero
neighborhood `V` of `M` is the trace on `range iota` of some basic zero neighborhood `W` of `N`. -/
def IsTopologicalLExtension {L' : FirstOrder.Language.{u, u}} {k : ℕ}
    (φ : (FirstOrder.Language.ring.sum L').BoundedFormula Empty (k + 1))
    {M N : Type u}
    [(FirstOrder.Language.ring.sum L').Structure M]
    [(FirstOrder.Language.ring.sum L').Structure N]
    [Field M] [Field N]
    (ι : (FirstOrder.Language.ring.sum L').Embedding M N) : Prop :=
  (∀ a : M, ι a⁻¹ = (ι a)⁻¹) ∧
  ∀ V ∈ basisFamily φ M, ∃ W ∈ basisFamily φ N, W ∩ Set.range ι = ι '' V

/-- Condition `C(K)` (Definition 2.3 of Guzy and Point) for a subset `Wtilde` of the definable
zero-neighborhood basis of `N` over an `L`-embedding `iota : M -> N` of fields. -/
def SatisfiesConditionCK {L' : FirstOrder.Language.{u, u}} {k : ℕ}
    (φ : (FirstOrder.Language.ring.sum L').BoundedFormula Empty (k + 1))
    {M N : Type u}
    [(FirstOrder.Language.ring.sum L').Structure M]
    [(FirstOrder.Language.ring.sum L').Structure N]
    [Field M] [Field N]
    (ι : (FirstOrder.Language.ring.sum L').Embedding M N)
    (Wtilde : Set (Set N)) : Prop :=
  Wtilde ⊆ basisFamily φ N ∧
  (∀ V ∈ basisFamily φ M, ∃ W ∈ Wtilde, W ∩ Set.range ι = ι '' V) ∧
  (∀ W ∈ Wtilde, ∃ V ∈ basisFamily φ M, W ∩ Set.range ι = ι '' V) ∧
  (∀ (a₀ a₁ : M) (V₀ V₁ : Set M), V₀ ∈ basisFamily φ M → V₁ ∈ basisFamily φ M →
    ∀ (W₀ W₁ : Set N), W₀ ∈ Wtilde → W₁ ∈ Wtilde →
      W₀ ∩ Set.range ι = ι '' V₀ → W₁ ∩ Set.range ι = ι '' V₁ →
      Disjoint ((fun x => a₀ + x) '' V₀) ((fun x => a₁ + x) '' V₁) →
      Disjoint ((fun y => ι a₀ + y) '' W₀) ((fun y => ι a₁ + y) '' W₁)) ∧
  (∀ (n : ℕ) (f : (FirstOrder.Language.ring.sum L').Functions n)
      (a : Fin n → M) (V₀ : Set M) (V : Fin n → Set M),
      V₀ ∈ basisFamily φ M → (∀ i : Fin n, V i ∈ basisFamily φ M) →
      (∀ x : Fin n → M, (∀ i : Fin n, x i ∈ V i) →
        FirstOrder.Language.Structure.funMap f (fun i => a i + x i) ∈
          (fun z => FirstOrder.Language.Structure.funMap f a + z) '' V₀) →
      ∀ (W₀ : Set N) (W : Fin n → Set N),
        W₀ ∈ Wtilde → (∀ i : Fin n, W i ∈ Wtilde) →
        W₀ ∩ Set.range ι = ι '' V₀ →
        (∀ i : Fin n, W i ∩ Set.range ι = ι '' V i) →
        ∀ y : Fin n → N, (∀ i : Fin n, y i ∈ W i) →
          FirstOrder.Language.Structure.funMap f (fun i => ι (a i) + y i) ∈
            (fun z => FirstOrder.Language.Structure.funMap f (ι ∘ a) + z) '' W₀) ∧
  (∀ (a : M), a ≠ 0 →
    ∀ (V₀ V₁ : Set M), V₀ ∈ basisFamily φ M → V₁ ∈ basisFamily φ M →
      (0 : M) ∉ (fun x => a + x) '' V₁ →
      (∀ x ∈ V₁, (a + x)⁻¹ ∈ (fun z => a⁻¹ + z) '' V₀) →
      ∀ (W₀ W₁ : Set N), W₀ ∈ Wtilde → W₁ ∈ Wtilde →
        W₀ ∩ Set.range ι = ι '' V₀ → W₁ ∩ Set.range ι = ι '' V₁ →
        (0 : N) ∉ (fun y => ι a + y) '' W₁ ∧
        ∀ y ∈ W₁, (ι a + y)⁻¹ ∈ (fun z => (ι a)⁻¹ + z) '' W₀)

/-- The `Wtilde`-infinitesimal monad `mu(Wtilde) = {t : N | forall W in Wtilde, t in W}`. -/
def ckMonad {N : Type u} (Wtilde : Set (Set N)) : Set N :=
  {t : N | ∀ W ∈ Wtilde, t ∈ W}

/-- The Guzy--Point infinitesimal-closeness relation `x ~_{Wtilde} y` iff `x - y in mu(Wtilde)`. -/
def infinitelyClose {N : Type u} [Field N] (Wtilde : Set (Set N)) (x y : N) : Prop :=
  x - y ∈ ckMonad Wtilde

/-- The family of canonical extensions `{phi(N, iota o c) | c : Fin k -> M}` of basic zero
neighborhoods of `M` to `N`. -/
def canonicalBasis {L : FirstOrder.Language} {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) {M N : Type u} [L.Structure M] [L.Structure N]
    (ι : M → N) : Set (Set N) :=
  Set.range (fun c : Fin k → M => basicSet φ N (ι ∘ c))

/-- The canonical infinitesimal monad `{t : N | forall c : Fin k -> M, t in phi(N, iota o c)}`. -/
def canonicalMonad {L : FirstOrder.Language} {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) {M N : Type u} [L.Structure M] [L.Structure N]
    (ι : M → N) : Set N :=
  {t : N | ∀ c : Fin k → M, t ∈ basicSet φ N (ι ∘ c)}

/-- The `M`-finite carrier `range iota + mu(Wtilde)` associated to an extension subset `Wtilde`. -/
def ckLocalCarrier {M N : Type u} [Field N] (ι : M → N) (Wtilde : Set (Set N)) : Set N :=
  {z : N | ∃ (a : M) (u : N), u ∈ ckMonad Wtilde ∧ z = ι a + u}

private lemma embedding_map_zero {L' : FirstOrder.Language.{u, u}} {M N : Type u}
    [(FirstOrder.Language.ring.sum L').Structure M]
    [(FirstOrder.Language.ring.sum L').Structure N]
    [Field M] [Field N] (hM : IsRingCompatible (L' := L') M)
    (hN : IsRingCompatible (L' := L') N)
    (ι : (FirstOrder.Language.ring.sum L').Embedding M N) : ι 0 = 0 := by
  rcases hM with ⟨_, _, _, hM0, _⟩
  rcases hN with ⟨_, _, _, hN0, _⟩
  have h := ι.map_fun (Sum.inl FirstOrder.Ring.zeroFunc) Fin.elim0
  rw [hM0 Fin.elim0, hN0 (ι ∘ Fin.elim0)] at h
  exact h

private lemma embedding_map_one {L' : FirstOrder.Language.{u, u}} {M N : Type u}
    [(FirstOrder.Language.ring.sum L').Structure M]
    [(FirstOrder.Language.ring.sum L').Structure N]
    [Field M] [Field N] (hM : IsRingCompatible (L' := L') M)
    (hN : IsRingCompatible (L' := L') N)
    (ι : (FirstOrder.Language.ring.sum L').Embedding M N) : ι 1 = 1 := by
  rcases hM with ⟨_, _, _, _, hM1⟩
  rcases hN with ⟨_, _, _, _, hN1⟩
  have h := ι.map_fun (Sum.inl FirstOrder.Ring.oneFunc) Fin.elim0
  rw [hM1 Fin.elim0, hN1 (ι ∘ Fin.elim0)] at h
  exact h

private lemma embedding_map_add {L' : FirstOrder.Language.{u, u}} {M N : Type u}
    [(FirstOrder.Language.ring.sum L').Structure M]
    [(FirstOrder.Language.ring.sum L').Structure N]
    [Field M] [Field N] (hM : IsRingCompatible (L' := L') M)
    (hN : IsRingCompatible (L' := L') N)
    (ι : (FirstOrder.Language.ring.sum L').Embedding M N) (x y : M) :
    ι (x + y) = ι x + ι y := by
  rcases hM with ⟨hMa, _, _, _, _⟩
  rcases hN with ⟨hNa, _, _, _, _⟩
  have h := ι.map_fun (Sum.inl FirstOrder.Ring.addFunc) ![x, y]
  rw [hMa ![x, y], hNa (ι ∘ ![x, y])] at h
  simpa using h

private lemma embedding_map_mul {L' : FirstOrder.Language.{u, u}} {M N : Type u}
    [(FirstOrder.Language.ring.sum L').Structure M]
    [(FirstOrder.Language.ring.sum L').Structure N]
    [Field M] [Field N] (hM : IsRingCompatible (L' := L') M)
    (hN : IsRingCompatible (L' := L') N)
    (ι : (FirstOrder.Language.ring.sum L').Embedding M N) (x y : M) :
    ι (x * y) = ι x * ι y := by
  rcases hM with ⟨_, hMm, _, _, _⟩
  rcases hN with ⟨_, hNm, _, _, _⟩
  have h := ι.map_fun (Sum.inl FirstOrder.Ring.mulFunc) ![x, y]
  rw [hMm ![x, y], hNm (ι ∘ ![x, y])] at h
  simpa using h

private lemma embedding_map_neg {L' : FirstOrder.Language.{u, u}} {M N : Type u}
    [(FirstOrder.Language.ring.sum L').Structure M]
    [(FirstOrder.Language.ring.sum L').Structure N]
    [Field M] [Field N] (hM : IsRingCompatible (L' := L') M)
    (hN : IsRingCompatible (L' := L') N)
    (ι : (FirstOrder.Language.ring.sum L').Embedding M N) (x : M) :
    ι (-x) = -ι x := by
  rcases hM with ⟨_, _, hMn, _, _⟩
  rcases hN with ⟨_, _, hNn, _, _⟩
  have h := ι.map_fun (Sum.inl FirstOrder.Ring.negFunc) ![x]
  rw [hMn ![x], hNn (ι ∘ ![x])] at h
  simpa using h

private def ringHomOfEmbedding {L' : FirstOrder.Language.{u, u}} {M N : Type u}
    [(FirstOrder.Language.ring.sum L').Structure M]
    [(FirstOrder.Language.ring.sum L').Structure N]
    [Field M] [Field N] (hM : IsRingCompatible (L' := L') M)
    (hN : IsRingCompatible (L' := L') N)
    (ι : (FirstOrder.Language.ring.sum L').Embedding M N) : M →+* N where
  toFun := ι
  map_zero' := embedding_map_zero hM hN ι
  map_one' := embedding_map_one hM hN ι
  map_add' := embedding_map_add hM hN ι
  map_mul' := embedding_map_mul hM hN ι

private lemma embedding_map_inv {L' : FirstOrder.Language.{u, u}} {M N : Type u}
    [(FirstOrder.Language.ring.sum L').Structure M]
    [(FirstOrder.Language.ring.sum L').Structure N]
    [Field M] [Field N] (hM : IsRingCompatible (L' := L') M)
    (hN : IsRingCompatible (L' := L') N)
    (ι : (FirstOrder.Language.ring.sum L').Embedding M N) (x : M) :
    ι x⁻¹ = (ι x)⁻¹ :=
  map_inv₀ (ringHomOfEmbedding hM hN ι) x

private lemma trace_eq_iff {M N : Type u} {ι : M → N} (hι : Function.Injective ι)
    {W : Set N} {V : Set M} :
    W ∩ Set.range ι = ι '' V ↔ ∀ a : M, ι a ∈ W ↔ a ∈ V := by
  constructor
  · intro h a
    constructor
    · intro ha
      have hm : ι a ∈ ι '' V := h ▸ ⟨ha, ⟨a, rfl⟩⟩
      rcases hm with ⟨a', ha', heq⟩
      exact hι heq ▸ ha'
    · intro ha
      have hm : ι a ∈ W ∩ Set.range ι := h.symm ▸ ⟨a, ha, rfl⟩
      exact hm.1
  · intro h
    ext y
    constructor
    · rintro ⟨hy, a, rfl⟩
      exact ⟨a, (h a).mp hy, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(h a).mpr ha, a, rfl⟩

/-- Every `L`-embedding between ring-compatible models supporting a Condition `C(K)` family is
automatically a topological `L`-extension in the sense of Guzy and Point (Definition 2.2). -/
theorem conditionCK_implies_topologicalLExtension {L' : FirstOrder.Language.{u, u}} {k : ℕ}
    {φ : (FirstOrder.Language.ring.sum L').BoundedFormula Empty (k + 1)}
    {M N : Type u}
    [(FirstOrder.Language.ring.sum L').Structure M]
    [(FirstOrder.Language.ring.sum L').Structure N]
    [Field M] [Field N]
    (hM : IsRingCompatible (L' := L') M) (hN : IsRingCompatible (L' := L') N)
    {ι : (FirstOrder.Language.ring.sum L').Embedding M N} {Wtilde : Set (Set N)}
    (hCK : SatisfiesConditionCK φ ι Wtilde) :
    IsTopologicalLExtension φ ι := by
  refine ⟨embedding_map_inv hM hN ι, fun V hV => ?_⟩
  rcases hCK.2.1 V hV with ⟨W, hW, htr⟩
  exact ⟨W, hCK.1 hW, htr⟩

end

section

open FirstOrder FirstOrder.Language

/-- A divisible linearly ordered abelian group equipped with a total convex-subgroup preorder `cpre`
extended by absolute values whose nonzero equivalence classes form a dense linear order without
endpoints. -/
structure ConvexPreorderedDOAG (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] where
  /-- Divisibility of every element by every positive natural number. -/
  divisible : ∀ (g : Γ) (n : ℕ), 0 < n → ∃ h : Γ, n • h = g
  /-- The total convex-subgroup preorder on `Gamma`, with `0` as strict minimum. -/
  cpre : Γ → Γ → Prop
  /-- Invariance of `cpre` under replacing arguments by their absolute values. -/
  cpre_abs : ∀ g h : Γ, cpre g h ↔ cpre |g| |h|
  /-- Zero precedes every element under `cpre`. -/
  cpre_zero : ∀ g : Γ, cpre 0 g
  /-- No nonzero element precedes zero under `cpre`. -/
  not_cpre_zero : ∀ g : Γ, g ≠ 0 → ¬ cpre g 0
  /-- Totality of `cpre`. -/
  cpre_total : ∀ g h : Γ, cpre g h ∨ cpre h g
  /-- Transitivity of `cpre`. -/
  cpre_trans : ∀ {g h z : Γ}, cpre g h → cpre h z → cpre g z
  /-- Compatibility of `cpre` with the linear order on nonnegative elements. -/
  cpre_of_le : ∀ {g h : Γ}, 0 ≤ g → g ≤ h → cpre g h
  /-- Additive closure of principal `cpre`-initial segments on nonnegative elements. -/
  cpre_add : ∀ {g h z : Γ}, 0 ≤ g → 0 ≤ h → cpre g z → cpre h z → cpre (g + h) z
  /-- Nontriviality of the ordered group. -/
  exists_pos : ∃ g : Γ, 0 < g
  /-- Absence of a smallest positive `cpre`-class. -/
  spine_no_min : ∀ g : Γ, 0 < g → ∃ h : Γ, 0 < h ∧ ¬ cpre g h
  /-- Absence of a largest positive `cpre`-class. -/
  spine_no_max : ∀ g : Γ, 0 < g → ∃ z : Γ, 0 < z ∧ ¬ cpre z g
  /-- Density of the linearly ordered spine of positive `cpre`-classes. -/
  spine_dense : ∀ g h : Γ, 0 < g → 0 < h → ¬ cpre h g →
    ∃ z : Γ, 0 < z ∧ ¬ cpre z g ∧ ¬ cpre h z

/-- The convex `cpre`-ball centered at `e` of radius `f`, open (`~cpre f (x - e)`) when
`strict = true` and closed (`cpre (x - e) f`) when `strict = false`. -/
def convexPreBall {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (D : ConvexPreorderedDOAG Γ) (strict : Bool) (e f : Γ) : Set Γ :=
  if strict then {γ : Γ | ¬ D.cpre f (γ - e)} else {γ : Γ | D.cpre (γ - e) f}

section
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (D : ConvexPreorderedDOAG Γ)

private lemma p3_cpre_refl (g : Γ) : D.cpre g g := (D.cpre_total g g).elim id id
private lemma p3_cpre_neg_l (g h : Γ) : D.cpre (-g) h ↔ D.cpre g h := by
  rw [D.cpre_abs (-g), D.cpre_abs g, abs_neg]
private lemma p3_cpre_neg_r (g h : Γ) : D.cpre g (-h) ↔ D.cpre g h := by
  rw [D.cpre_abs _ (-h), D.cpre_abs g, abs_neg]
private lemma p3_cpre_abs_l (g h : Γ) : D.cpre |g| h ↔ D.cpre g h := by
  rw [D.cpre_abs |g|, D.cpre_abs g, abs_abs]
private lemma p3_cpre_abs_r (g h : Γ) : D.cpre g |h| ↔ D.cpre g h := by
  rw [D.cpre_abs _ |h|, D.cpre_abs g, abs_abs]

private lemma p3_cpre_add {g h z : Γ} (hg : D.cpre g z) (hh : D.cpre h z) : D.cpre (g + h) z := by
  rw [D.cpre_abs] at hg hh ⊢; exact D.cpre_trans (D.cpre_of_le (abs_nonneg _) (abs_add_le g h))
    (D.cpre_add (abs_nonneg g) (abs_nonneg h) hg hh)

private lemma p3_cpre_zsmul_l {k : ℤ} (hk : k ≠ 0) (g h : Γ) :
    D.cpre (k • g) h ↔ D.cpre g h := by
  have na : ∀ n : ℕ, |n • g| = n • |g| := fun n => (le_total 0 g).elim
    (fun p => by rw [abs_of_nonneg (nsmul_nonneg p n), abs_of_nonneg p])
    (fun p => by rw [abs_of_nonpos (nsmul_nonpos p n), abs_of_nonpos p, smul_neg])
  have hn : ∀ {n : ℕ}, 0 < n → D.cpre (n • |g|) |g| ∧ D.cpre |g| (n • |g|) := fun {n} hp => by
    refine ⟨?_, D.cpre_of_le (abs_nonneg g)
      (by simpa using nsmul_le_nsmul_left (abs_nonneg g) hp)⟩
    induction n with
    | zero => exact (lt_irrefl 0 hp).elim
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm; · simpa using p3_cpre_refl D |g|
      rw [succ_nsmul]; exact p3_cpre_add D (ih hm) (p3_cpre_refl D |g|)
  have ⟨h1, h2⟩ := hn (Int.natAbs_pos.mpr hk)
  have hz : |k • g| = k.natAbs • |g| := (Int.natAbs_eq k).elim
    (fun e => by conv_lhs => rw [e, natCast_zsmul, na])
    (fun e => by conv_lhs => rw [e, neg_zsmul, abs_neg, natCast_zsmul, na])
  rw [D.cpre_abs (k • g), hz, D.cpre_abs g]; exact ⟨D.cpre_trans h2, D.cpre_trans h1⟩

private lemma p3_cpre_zsmul_r {k : ℤ} (hk : k ≠ 0) (g h : Γ) : D.cpre g (k • h) ↔ D.cpre g h :=
  ⟨fun x => D.cpre_trans x ((p3_cpre_zsmul_l D hk h h).mpr (p3_cpre_refl D h)),
   fun x => D.cpre_trans x ((p3_cpre_zsmul_l D hk h _).mp (p3_cpre_refl D _))⟩

private lemma p3_cpre_collapse (c₁ c₂ γ : Γ) :
    D.cpre (γ - c₁) (γ - c₂) ↔ D.cpre (c₁ - c₂) (γ - c₂) :=
  have sb {a b z : Γ} (ha : D.cpre a z) (hb : D.cpre b z) : D.cpre (a - b) z :=
    sub_eq_add_neg a b ▸ p3_cpre_add D ha ((p3_cpre_neg_l D b z).mpr hb)
  ⟨fun h => (by abel : γ - c₂ - (γ - c₁) = c₁ - c₂) ▸ sb (p3_cpre_refl D _) h,
   fun h => (by abel : γ - c₂ - (c₁ - c₂) = γ - c₁) ▸ sb (p3_cpre_refl D _) h⟩

private lemma p3_ball_neg (s : Bool) (f x : Γ) (hx : x ∈ convexPreBall D s 0 f) :
    -x ∈ convexPreBall D s 0 f := by
  cases s <;> simp only [convexPreBall, sub_zero] at hx ⊢
  · exact (p3_cpre_neg_l D x f).mpr hx
  · exact fun h => hx ((p3_cpre_neg_r D f x).mp h)

private lemma p3_ball_add (s : Bool) (f x y : Γ)
    (hx : x ∈ convexPreBall D s 0 f) (hy : y ∈ convexPreBall D s 0 f) :
    x + y ∈ convexPreBall D s 0 f := by
  cases s <;> dsimp [convexPreBall] at hx hy ⊢ <;> rw [sub_zero] at hx hy ⊢
  · exact p3_cpre_add D hx hy
  · exact fun h => (D.cpre_total x y).elim
      (fun u => hy (D.cpre_trans h (p3_cpre_add D u (p3_cpre_refl D y))))
      (fun u => hx (D.cpre_trans h (p3_cpre_add D (p3_cpre_refl D x) u)))

private lemma p3_ball_mem0 (s : Bool) (e f x : Γ) :
    x ∈ convexPreBall D s e f ↔ x - e ∈ convexPreBall D s 0 f := by cases s <;> simp [convexPreBall]

private lemma p3_ball_diff (s : Bool) (e f x y : Γ)
    (hx : x ∈ convexPreBall D s e f) (hy : y ∈ convexPreBall D s e f) :
    x - y ∈ convexPreBall D s 0 f := by
  rw [p3_ball_mem0] at hx hy; rw [show x - y = x - e + -(y - e) by abel]
  exact p3_ball_add D s f _ _ hx (p3_ball_neg D s f _ hy)

private lemma p3_ball_shift (s : Bool) (e f x δ : Γ)
    (hx : x ∈ convexPreBall D s e f) (hδ : δ ∈ convexPreBall D s 0 f) :
    x + δ ∈ convexPreBall D s e f := by
  rw [p3_ball_mem0] at hx ⊢; rw [show x + δ - e = x - e + δ by abel]
  exact p3_ball_add D s f _ _ hx hδ

private lemma p3_ball_convex (s : Bool) (e f : Γ) {x y z : Γ}
    (hx : x ∈ convexPreBall D s e f) (hy : y ∈ convexPreBall D s e f)
    (hxz : x ≤ z) (hzy : z ≤ y) : z ∈ convexPreBall D s e f := by
  have mn {u w : Γ} (hu : |u| ≤ |w|) (hw : w ∈ convexPreBall D s 0 f) :
      u ∈ convexPreBall D s 0 f := by
    have hc := (D.cpre_abs u w).mpr (D.cpre_of_le (abs_nonneg u) hu)
    cases s <;> dsimp [convexPreBall] at hw ⊢ <;> rw [sub_zero] at hw ⊢
    · exact D.cpre_trans hc hw
    · exact fun h => hw (D.cpre_trans h hc)
  rw [p3_ball_mem0] at hx hy ⊢; rcases le_total 0 (z - e) with hp | hn
  · refine mn ?_ hy; rw [abs_of_nonneg hp, abs_of_nonneg (hp.trans (sub_le_sub_right hzy e))]
    exact sub_le_sub_right hzy e
  · refine mn ?_ hx; rw [abs_of_nonpos hn, abs_of_nonpos ((sub_le_sub_right hxz e).trans hn)]
    exact neg_le_neg (sub_le_sub_right hxz e)

private def p3_radLe {α : Type*} (c : α → α → Prop) : Bool → α → Bool → α → Prop
  | false, f₁, true, f₂ => ¬ c f₂ f₁
  | _, f₁, _, f₂ => c f₁ f₂

private lemma p3_radLe_total (s₁ : Bool) (f₁ : Γ) (s₂ : Bool) (f₂ : Γ) :
    p3_radLe D.cpre s₁ f₁ s₂ f₂ ∨ p3_radLe D.cpre s₂ f₂ s₁ f₁ := by
  cases s₁ <;> cases s₂ <;> first | exact D.cpre_total _ _ | exact (em _).symm | exact em _

private lemma p3_radLe_trans {s₁ s₂ s₃ : Bool} {f₁ f₂ f₃ : Γ}
    (h1 : p3_radLe D.cpre s₁ f₁ s₂ f₂) (h2 : p3_radLe D.cpre s₂ f₂ s₃ f₃) :
    p3_radLe D.cpre s₁ f₁ s₃ f₃ := by
  cases s₁ <;> cases s₂ <;> cases s₃
  · exact D.cpre_trans h1 h2
  · exact fun h => h2 (D.cpre_trans h h1)
  · exact D.cpre_trans ((D.cpre_total f₁ f₂).resolve_right h1) h2
  · exact fun h => h1 (D.cpre_trans h2 h)
  · exact D.cpre_trans h1 h2
  · exact (D.cpre_total f₁ f₃).resolve_right fun h => h2 (D.cpre_trans h h1)
  · exact D.cpre_trans h1 h2
  · exact D.cpre_trans h1 h2

private lemma p3_ball_sub {s₁ s₂ : Bool} {e₁ f₁ e₂ f₂ z : Γ} (hr : p3_radLe D.cpre s₁ f₁ s₂ f₂)
    (hz1 : z ∈ convexPreBall D s₁ e₁ f₁) (hz2 : z ∈ convexPreBall D s₂ e₂ f₂) :
    convexPreBall D s₁ e₁ f₁ ⊆ convexPreBall D s₂ e₂ f₂ := fun x hx => by
  rw [show x = z + (x - z) by abel]; refine p3_ball_shift D s₂ e₂ f₂ z _ hz2 ?_
  have hd := p3_ball_diff D s₁ e₁ f₁ x z hx hz1
  cases s₁ <;> cases s₂ <;> dsimp [convexPreBall] at hd ⊢ <;> rw [sub_zero] at hd ⊢
  · exact D.cpre_trans hd hr
  · exact fun h => hr (D.cpre_trans h hd)
  · exact D.cpre_trans ((D.cpre_total _ f₁).resolve_right hd) hr
  · exact fun h => hd (D.cpre_trans hr h)

private lemma p3_mid (D : ConvexPreorderedDOAG Γ) {a b : Γ} (hab : a < b) :
    ∃ μ : Γ, 2 • μ = a + b ∧ a < μ ∧ μ < b := by
  rcases D.divisible (a + b) 2 (by norm_num) with ⟨μ, hμ⟩
  have h2 : μ + μ = a + b := by rwa [← two_nsmul]
  exact ⟨μ, hμ, lt_of_not_ge fun h => (h2 ▸ add_le_add h h).not_gt (add_lt_add_right hab a),
    lt_of_not_ge fun h => (h2 ▸ add_le_add h h).not_gt (add_lt_add_left hab b)⟩

private lemma p3_mid_out {s : Bool} {e f a b μ : Γ} (hμ : 2 • μ = a + b)
    (ha : a ∈ convexPreBall D s e f) (hb : b ∉ convexPreBall D s e f) :
    μ ∉ convexPreBall D s e f := fun hm =>
  have hd := p3_ball_diff D s e f μ a hm ha
  have he : a + (μ - a + (μ - a)) = b := by
    have h2 : μ + μ = a + b := by rwa [← two_nsmul]
    rw [show a + (μ - a + (μ - a)) = μ + μ - a by abel, h2]; abel
  hb (he ▸ p3_ball_shift D s e f a _ ha (p3_ball_add D s f _ _ hd hd))

private lemma p3_convex_cover {C : Set Γ} (hCne : C.Nonempty)
    (hCc : ∀ x ∈ C, ∀ y ∈ C, ∀ z : Γ, x ≤ z → z ≤ y → z ∈ C) (balls : List (Bool × Γ × Γ))
    (hcov : ∀ γ ∈ C, ∃ b ∈ balls, γ ∈ convexPreBall D b.1 b.2.1 b.2.2) :
    ∃ b ∈ balls, C ⊆ convexPreBall D b.1 b.2.1 b.2.2 := by
  have aux : ∀ (n : ℕ) (bs : Fin n → Bool × Γ × Γ),
      (C ⊆ ⋃ i, convexPreBall D (bs i).1 (bs i).2.1 (bs i).2.2) →
      ∃ i, C ⊆ convexPreBall D (bs i).1 (bs i).2.1 (bs i).2.2 := by
    intro n; induction n with
    | zero => intro _ hc; rcases hCne with ⟨x, hx⟩; exact (Set.mem_iUnion.mp (hc hx)).choose.elim0
    | succ m ih =>
      intro bs hc; let H (i : Fin (m + 1)) := convexPreBall D (bs i).1 (bs i).2.1 (bs i).2.2
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨0, fun x hx => by
          rcases Set.mem_iUnion.mp (hc hx) with ⟨i, hi⟩; rwa [Fin.eq_zero i] at hi⟩
      by_cases he : ∃ i, ¬ (C ∩ H i).Nonempty
      · rcases he with ⟨i₀, hi₀⟩
        rcases ih (bs ∘ i₀.succAbove) fun x hx => by
          rcases Set.mem_iUnion.mp (hc hx) with ⟨i, hi⟩
          rcases Fin.exists_succAbove_eq (fun e : i = i₀ => hi₀ ⟨x, hx, e ▸ hi⟩) with ⟨j, rfl⟩
          exact Set.mem_iUnion.mpr ⟨j, hi⟩ with ⟨j, hj⟩
        exact ⟨i₀.succAbove j, hj⟩
      by_cases ho : ∃ i j, i ≠ j ∧ (H i ∩ H j).Nonempty
      · rcases ho with ⟨i, j, hij, z, hzi, hzj⟩
        have hd : ∃ i₀ j₀, i₀ ≠ j₀ ∧ H i₀ ⊆ H j₀ :=
          (p3_radLe_total D (bs i).1 (bs i).2.2 (bs j).1 (bs j).2.2).elim
            (fun h => ⟨i, j, hij, p3_ball_sub D h hzi hzj⟩)
            (fun h => ⟨j, i, hij.symm, p3_ball_sub D h hzj hzi⟩)
        rcases hd with ⟨i₀, j₀, hij₀, hsub⟩
        rcases ih (bs ∘ i₀.succAbove) fun x hx => by
          rcases Set.mem_iUnion.mp (hc hx) with ⟨k, hk⟩
          by_cases hki : k = i₀
          · rcases Fin.exists_succAbove_eq hij₀.symm with ⟨k', hk'⟩
            refine Set.mem_iUnion.mpr ⟨k', ?_⟩; change x ∈ H _; rw [hk']; exact hsub (hki ▸ hk)
          · rcases Fin.exists_succAbove_eq hki with ⟨k', rfl⟩; exact Set.mem_iUnion.mpr ⟨k', hk⟩
          with ⟨k, hk⟩
        exact ⟨i₀.succAbove k, hk⟩
      have hall : ∀ i, (C ∩ H i).Nonempty := fun i => Classical.not_not.mp fun hn => he ⟨i, hn⟩
      have hdj : ∀ i j, i ≠ j → ∀ z ∈ H i, z ∉ H j := fun i j h z a b => ho ⟨i, j, h, z, a, b⟩
      let pt (i : Fin (m + 1)) := (hall i).choose
      have hpC : ∀ i, pt i ∈ C := fun i => (hall i).choose_spec.1
      have hpH : ∀ i, pt i ∈ H i := fun i => (hall i).choose_spec.2
      rcases Finset.exists_min_image Finset.univ pt Finset.univ_nonempty with ⟨a, _, ha⟩
      have hne : (Finset.univ.erase a).Nonempty :=
        if h0 : a = 0 then ⟨⟨1, Nat.succ_lt_succ hm⟩, Finset.mem_erase.mpr
          ⟨fun e => Nat.zero_ne_one (congr_arg Fin.val (h0.symm.trans e.symm)), Finset.mem_univ _⟩⟩
        else ⟨0, Finset.mem_erase.mpr ⟨Ne.symm h0, Finset.mem_univ _⟩⟩
      rcases Finset.exists_min_image _ pt hne with ⟨b, hbm, hb⟩
      have hba : b ≠ a := (Finset.mem_erase.mp hbm).1
      rcases p3_mid D (lt_of_le_of_ne (ha b (Finset.mem_univ b)) fun e =>
        hdj a b hba.symm _ (hpH a) (e.symm ▸ hpH b)) with ⟨μ, hμ, haμ, hμb⟩
      rcases Set.mem_iUnion.mp (hc (hCc _ (hpC a) _ (hpC b) μ haμ.le hμb.le)) with ⟨k, hk⟩
      by_cases hka : k = a
      · exact (p3_mid_out D hμ (hpH a) (hdj b a hba _ (hpH b)) (hka ▸ hk)).elim
      by_cases hkb : k = b
      · exact (p3_mid_out D (add_comm (pt a) (pt b) ▸ hμ) (hpH b)
          (hdj a b hba.symm _ (hpH a)) (hkb ▸ hk)).elim
      exact (hdj b k (Ne.symm hkb) _ (hpH b) (p3_ball_convex D _ _ _ hk (hpH k) hμb.le
        (hb k (Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩)))).elim
  rcases aux balls.length balls.get fun γ hγ => by
    rcases hcov γ hγ with ⟨b, hb, hm⟩; rcases List.mem_iff_get.mp hb with ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, hm⟩ with ⟨i, hi⟩
  exact ⟨balls.get i, List.get_mem balls i, hi⟩

private lemma p3_lmax {α : Type*} [LinearOrder α] : ∀ {l : List α}, l ≠ [] → ∃ a ∈ l, ∀ x ∈ l, x ≤ a
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_singleton_self a, fun _ h => (List.mem_singleton.mp h).le⟩
  | a :: b :: rs, _ => let ⟨m, hm, hl⟩ := p3_lmax (List.cons_ne_nil b rs)
    (le_total a m).elim
      (fun h => ⟨m, List.mem_cons_of_mem a hm, fun x hx =>
        (List.mem_cons.mp hx).elim (· ▸ h) (hl x)⟩)
      (fun h => ⟨a, List.mem_cons_self, fun x hx =>
        (List.mem_cons.mp hx).elim le_of_eq fun hx => (hl x hx).trans h⟩)

private lemma p3_lmin {α : Type*} [LinearOrder α] {l : List α} (h : l ≠ []) :
    ∃ a ∈ l, ∀ x ∈ l, a ≤ x := p3_lmax (α := αᵒᵈ) h

private lemma p3_pos_ball0 (s : Bool) {r : Γ} (hr : r ≠ 0) :
    ∃ δ : Γ, 0 < δ ∧ δ ∈ convexPreBall D s 0 r := by
  cases s
  · exact ⟨|r|, abs_pos.mpr hr, by
      dsimp [convexPreBall]; rw [sub_zero]; exact (p3_cpre_abs_l D r r).mpr (p3_cpre_refl D r)⟩
  · rcases D.spine_no_min |r| (abs_pos.mpr hr) with ⟨δ, hδ, hn⟩
    exact ⟨δ, hδ, by
      dsimp [convexPreBall]; rw [sub_zero]; exact fun h => hn ((p3_cpre_abs_l D r δ).mpr h)⟩

private lemma p3_pos_sep (s₀ t : Bool) {r₀ f : Γ} (hr₀ : r₀ ≠ 0) (htf : t = false ∨ f ≠ 0)
    (hnr : ¬ p3_radLe D.cpre s₀ r₀ t f) :
    ∃ η : Γ, 0 < η ∧ η ∈ convexPreBall D s₀ 0 r₀ ∧ η ∉ convexPreBall D t 0 f := by
  by_cases hf0 : f = 0
  · subst hf0; rcases htf with rfl | hne; swap; · exact (hne rfl).elim
    rcases p3_pos_ball0 D s₀ hr₀ with ⟨δ, hδ, hm⟩
    exact ⟨δ, hδ, hm, by dsimp [convexPreBall]; rw [sub_zero]; exact D.not_cpre_zero δ hδ.ne'⟩
  have hR := abs_pos.mpr hr₀; have hF := abs_pos.mpr hf0
  have rf {x : Γ} : D.cpre |x| x ∧ D.cpre x |x| :=
    ⟨(p3_cpre_abs_l D x x).mpr (p3_cpre_refl D x), (p3_cpre_abs_r D x x).mpr (p3_cpre_refl D x)⟩
  cases s₀ <;> cases t <;> dsimp only [convexPreBall] <;> simp only [sub_zero]
  · exact ⟨|r₀|, hR, rf.1, fun h => hnr ((p3_cpre_abs_l D r₀ f).mp h)⟩
  · exact ⟨|f|, hF, (p3_cpre_abs_l D f r₀).mpr (Classical.not_not.mp hnr), not_not.mpr rf.2⟩
  · rcases D.spine_dense |f| |r₀| hF hR (fun h => hnr ((D.cpre_abs r₀ f).mpr h)) with ⟨η, h, a, b⟩
    exact ⟨η, h, fun c => b ((p3_cpre_abs_l D r₀ η).mpr c),
      fun c => a ((p3_cpre_abs_r D η f).mpr c)⟩
  · exact ⟨|f|, hF, fun h => hnr ((p3_cpre_abs_r D r₀ f).mp h), not_not.mpr rf.2⟩

private lemma p3_escape (lo hi : List Γ) (B : Set Γ)
    (hBc : ∀ x ∈ B, ∀ y ∈ B, ∀ z : Γ, x ≤ z → z ≤ y → z ∈ B)
    {t : Bool} {e f x₀ η : Γ} (hlo : ∀ a ∈ lo, a < x₀) (hhi : ∀ b ∈ hi, x₀ < b) (hxB : x₀ ∈ B)
    (hη : 0 < η) (hxp : x₀ + η ∈ B) (hxm : x₀ - η ∈ B) (hηH : η ∉ convexPreBall D t 0 f)
    (hcov : ∀ z, (∀ a ∈ lo, a < z) → (∀ b ∈ hi, z < b) → z ∈ B → z ∈ convexPreBall D t e f) :
    (∃ a ∈ lo, a ∈ convexPreBall D t e f) ∧ (∃ b ∈ hi, b ∈ convexPreBall D t e f) := by
  have hxH := hcov x₀ hlo hhi hxB
  have hxpH : x₀ + η ∉ convexPreBall D t e f := fun h =>
    hηH (add_sub_cancel_left x₀ η ▸ p3_ball_diff D t e f _ _ h hxH)
  have hxmH : x₀ - η ∉ convexPreBall D t e f := fun h =>
    hηH (sub_sub_cancel x₀ η ▸ p3_ball_diff D t e f _ _ hxH h)
  refine ⟨?_, ?_⟩
  · by_cases he : lo = []
    · exact (hxmH (hcov _ (by simp [he]) (fun b hb => (sub_lt_self x₀ hη).trans (hhi b hb))
        hxm)).elim
    rcases p3_lmax he with ⟨a, ham, hal⟩; rcases lt_or_ge a (x₀ - η) with hl | hg
    · exact (hxmH (hcov _ (fun x hx => (hal x hx).trans_lt hl)
        (fun b hb => (sub_lt_self x₀ hη).trans (hhi b hb)) hxm)).elim
    refine ⟨a, ham, Classical.byContradiction fun haH => ?_⟩
    rcases p3_mid D (hlo a ham) with ⟨μ, hμ, haμ, hμx⟩
    exact p3_mid_out D (add_comm a x₀ ▸ hμ) hxH haH (hcov μ (fun x hx => (hal x hx).trans_lt haμ)
      (fun b hb => hμx.trans (hhi b hb))
      (hBc a (hBc _ hxm x₀ hxB a hg (hlo a ham).le) x₀ hxB μ haμ.le hμx.le))
  · by_cases he : hi = []
    · exact (hxpH (hcov _ (fun a ha => (hlo a ha).trans (lt_add_of_pos_right x₀ hη)) (by simp [he])
        hxp)).elim
    rcases p3_lmin he with ⟨b, hbm, hbl⟩; rcases lt_or_ge (x₀ + η) b with hl | hg
    · exact (hxpH (hcov _ (fun a ha => (hlo a ha).trans (lt_add_of_pos_right x₀ hη))
        (fun y hy => hl.trans_le (hbl y hy)) hxp)).elim
    refine ⟨b, hbm, Classical.byContradiction fun hbH => ?_⟩
    rcases p3_mid D (hhi b hbm) with ⟨μ, hμ, hxμ, hμb⟩
    exact p3_mid_out D hμ hxH hbH (hcov μ (fun a ha => (hlo a ha).trans hxμ)
      (fun y hy => hμb.trans_le (hbl y hy))
      (hBc x₀ hxB b (hBc x₀ hxB _ hxp b (hhi b hbm).le hg) μ hxμ.le hμb.le))

private lemma p3_int_ball_ne (lo hi : List Γ) (s₀ : Bool) (c₀ r₀ : Γ) (hr₀ : r₀ ≠ 0)
    (hlh : ∀ a ∈ lo, ∀ b ∈ hi, a < b)
    (hloB : ∀ a ∈ lo, c₀ ≤ a → a ∈ convexPreBall D s₀ c₀ r₀)
    (hhiB : ∀ b ∈ hi, b ≤ c₀ → b ∈ convexPreBall D s₀ c₀ r₀) :
    ∃ x : Γ, (∀ a ∈ lo, a < x) ∧ (∀ b ∈ hi, x < b) ∧ x ∈ convexPreBall D s₀ c₀ r₀ := by
  have hc₀ : c₀ ∈ convexPreBall D s₀ c₀ r₀ := by
    cases s₀ <;> dsimp [convexPreBall] <;> rw [sub_self]
    · exact D.cpre_zero r₀
    · exact D.not_cpre_zero r₀ hr₀
  rcases p3_pos_ball0 D s₀ hr₀ with ⟨δ, hδ, hδm⟩
  by_cases hca : ∃ a ∈ lo, c₀ ≤ a
  · rcases hca with ⟨a', ha', hca'⟩; rcases p3_lmax (List.ne_nil_of_mem ha') with ⟨a, ham, hal⟩
    have haB := hloB a ham (hca'.trans (hal a' ha'))
    have haδ := p3_ball_shift D s₀ c₀ r₀ a δ haB hδm
    by_cases he : hi = []
    · exact ⟨a + δ, fun x hx => (hal x hx).trans_lt (lt_add_of_pos_right a hδ), by simp [he], haδ⟩
    rcases p3_lmin he with ⟨b, hbm, hbl⟩; rcases lt_or_ge (a + δ) b with hl | hg
    · exact ⟨a + δ, fun x hx => (hal x hx).trans_lt (lt_add_of_pos_right a hδ),
        fun y hy => hl.trans_le (hbl y hy), haδ⟩
    rcases p3_mid D (hlh a ham b hbm) with ⟨μ, _, haμ, hμb⟩
    exact ⟨μ, fun x hx => (hal x hx).trans_lt haμ, fun y hy => hμb.trans_le (hbl y hy),
      p3_ball_convex D s₀ c₀ r₀ haB (p3_ball_convex D s₀ c₀ r₀ haB haδ (hlh a ham b hbm).le hg)
        haμ.le hμb.le⟩
  by_cases hbc : ∃ b ∈ hi, b ≤ c₀
  · rcases hbc with ⟨b', hb', hbc'⟩; rcases p3_lmin (List.ne_nil_of_mem hb') with ⟨b, hbm, hbl⟩
    have hbB := hhiB b hbm ((hbl b' hb').trans hbc')
    have hbδ : b - δ ∈ convexPreBall D s₀ c₀ r₀ := sub_eq_add_neg b δ ▸
      p3_ball_shift D s₀ c₀ r₀ b (-δ) hbB (p3_ball_neg D s₀ r₀ δ hδm)
    by_cases he : lo = []
    · exact ⟨b - δ, by simp [he], fun y hy => (sub_lt_self b hδ).trans_le (hbl y hy), hbδ⟩
    rcases p3_lmax he with ⟨a, ham, hal⟩; rcases lt_or_ge a (b - δ) with hl | hg
    · exact ⟨b - δ, fun x hx => (hal x hx).trans_lt hl,
        fun y hy => (sub_lt_self b hδ).trans_le (hbl y hy), hbδ⟩
    rcases p3_mid D (hlh a ham b hbm) with ⟨μ, _, haμ, hμb⟩
    exact ⟨μ, fun x hx => (hal x hx).trans_lt haμ, fun y hy => hμb.trans_le (hbl y hy),
      p3_ball_convex D s₀ c₀ r₀ (p3_ball_convex D s₀ c₀ r₀ hbδ hbB hg (hlh a ham b hbm).le) hbB
        haμ.le hμb.le⟩
  exact ⟨c₀, fun a ha => lt_of_not_ge fun h => hca ⟨a, ha, h⟩,
    fun b hb => lt_of_not_ge fun h => hbc ⟨b, hb, h⟩, hc₀⟩

end

private lemma p3_ball_transfer {Γ₀ Γ₁ Γ₂ : Type*} [AddCommGroup Γ₀]
    [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
    [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂]
    (D₁ : ConvexPreorderedDOAG Γ₁) (D₂ : ConvexPreorderedDOAG Γ₂) (j₁ : Γ₀ →+ Γ₁) (j₂ : Γ₀ →+ Γ₂)
    (hjord : ∀ a b : Γ₀, j₁ a < j₁ b ↔ j₂ a < j₂ b)
    (hjcp : ∀ a b : Γ₀, D₁.cpre (j₁ a) (j₁ b) ↔ D₂.cpre (j₂ a) (j₂ b))
    (lo hi : List Γ₀) (pos neg : List (Bool × Γ₀ × Γ₀)) (γ₁ : Γ₁)
    (hlo : ∀ a ∈ lo, j₁ a < γ₁) (hhi : ∀ b ∈ hi, γ₁ < j₁ b)
    (hpos : ∀ p ∈ pos, γ₁ ∈ convexPreBall D₁ p.1 (j₁ p.2.1) (j₁ p.2.2))
    (hneg : ∀ q ∈ neg, γ₁ ∉ convexPreBall D₁ q.1 (j₁ q.2.1) (j₁ q.2.2)) :
    ∃ γ₂ : Γ₂, (∀ a ∈ lo, j₂ a < γ₂) ∧ (∀ b ∈ hi, γ₂ < j₂ b) ∧
      (∀ p ∈ pos, γ₂ ∈ convexPreBall D₂ p.1 (j₂ p.2.1) (j₂ p.2.2)) ∧
      (∀ q ∈ neg, γ₂ ∉ convexPreBall D₂ q.1 (j₂ q.2.1) (j₂ q.2.2)) := by
  have hjle : ∀ a b, j₁ a ≤ j₁ b ↔ j₂ a ≤ j₂ b := fun a b => by
    rw [← not_lt, ← not_lt, hjord b a]
  have hjb : ∀ s c e f,
      j₁ c ∈ convexPreBall D₁ s (j₁ e) (j₁ f) ↔ j₂ c ∈ convexPreBall D₂ s (j₂ e) (j₂ f) := by
    intro s c e f; cases s <;> dsimp [convexPreBall] <;> rw [← map_sub, ← map_sub]
    · exact hjcp _ f
    · exact not_congr (hjcp f _)
  have hjr : ∀ s₁ f₁ s₂ f₂,
      p3_radLe D₁.cpre s₁ (j₁ f₁) s₂ (j₁ f₂) ↔ p3_radLe D₂.cpre s₁ (j₂ f₁) s₂ (j₂ f₂) := by
    intro s₁ f₁ s₂ f₂; cases s₁ <;> cases s₂ <;> first | exact hjcp _ _ | exact not_congr (hjcp _ _)
  have hlh₂ : ∀ a ∈ lo.map j₂, ∀ b ∈ hi.map j₂, a < b := fun _ ha _ hb => by
    rcases List.mem_map.mp ha with ⟨a, ha', rfl⟩; rcases List.mem_map.mp hb with ⟨b, hb', rfl⟩
    exact (hjord a b).mp ((hlo a ha').trans (hhi b hb'))
  have htf : ∀ {q : Bool × Γ₀ × Γ₀} {x : Γ₂},
      x ∈ convexPreBall D₂ q.1 (j₂ q.2.1) (j₂ q.2.2) → q.1 = false ∨ j₂ q.2.2 ≠ 0 := fun {q _} h =>
    match hq : q.1 with
    | false => Or.inl rfl
    | true => Or.inr fun h0 => by rw [hq, h0] at h; exact h (D₂.cpre_zero _)
  let neg₂ := neg.map fun q => (q.1, j₂ q.2.1, j₂ q.2.2)
  have mrad : ∀ {P : List (Bool × Γ₀ × Γ₀)}, P ≠ [] →
      ∃ p₀ ∈ P, ∀ p ∈ P, p3_radLe D₁.cpre p₀.1 (j₁ p₀.2.2) p.1 (j₁ p.2.2) := by
    intro P; induction P with
    | nil => exact fun h => (h rfl).elim
    | cons p rs ih =>
      intro _; rcases rs with _ | ⟨q, rs'⟩
      · exact ⟨p, List.mem_cons_self, fun x hx => by
          rw [List.mem_singleton.mp hx]; exact (p3_radLe_total D₁ p.1 _ p.1 _).elim id id⟩
      rcases ih (List.cons_ne_nil q rs') with ⟨m, hm, hl⟩
      exact (p3_radLe_total D₁ p.1 (j₁ p.2.2) m.1 (j₁ m.2.2)).elim
        (fun h => ⟨p, List.mem_cons_self, fun x hx => (List.mem_cons.mp hx).elim
          (fun e => by rw [e]; exact (p3_radLe_total D₁ p.1 _ p.1 _).elim id id)
          fun hx => p3_radLe_trans D₁ h (hl x hx)⟩)
        (fun h => ⟨m, List.mem_cons_of_mem p hm, fun x hx =>
          (List.mem_cons.mp hx).elim (fun e => e ▸ h) (hl x)⟩)
  by_cases hpe : pos = []
  · let C₂ : Set Γ₂ := {z | (∀ a ∈ lo, j₂ a < z) ∧ ∀ b ∈ hi, z < j₂ b}
    have hCne : C₂.Nonempty := by
      rcases D₂.exists_pos with ⟨g, hg⟩; by_cases h1 : lo = [] <;> by_cases h2 : hi = []
      · exact ⟨0, by simp [h1], by simp [h2]⟩
      · rcases p3_lmin (l := hi.map j₂) (by simpa using h2) with ⟨b, _, hbl⟩
        exact ⟨b - g, by simp [h1], fun y hy =>
          (sub_lt_self b hg).trans_le (hbl _ (List.mem_map_of_mem hy))⟩
      · rcases p3_lmax (l := lo.map j₂) (by simpa using h1) with ⟨a, _, hal⟩
        exact ⟨a + g, fun x hx => (hal _ (List.mem_map_of_mem hx)).trans_lt
          (lt_add_of_pos_right a hg), by simp [h2]⟩
      · rcases p3_lmax (l := lo.map j₂) (by simpa using h1) with ⟨a, ham, hal⟩
        rcases p3_lmin (l := hi.map j₂) (by simpa using h2) with ⟨b, hbm, hbl⟩
        rcases p3_mid D₂ (hlh₂ a ham b hbm) with ⟨μ, _, h1, h2⟩
        exact ⟨μ, fun x hx => (hal _ (List.mem_map_of_mem hx)).trans_lt h1,
          fun y hy => h2.trans_le (hbl _ (List.mem_map_of_mem hy))⟩
    by_contra hall
    rcases p3_convex_cover D₂ hCne (fun _ hx _ hy _ h1 h2 =>
      ⟨fun a ha => (hx.1 a ha).trans_le h1, fun b hb => h2.trans_lt (hy.2 b hb)⟩) neg₂
      (fun z hz => Classical.byContradiction fun hn => hall ⟨z, hz.1, hz.2, by simp [hpe],
        fun q hq h => hn ⟨_, List.mem_map_of_mem hq, h⟩⟩) with ⟨_, hb, hsub⟩
    rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩; rcases hCne with ⟨x₀, hx₀⟩
    have hηe : ∃ η : Γ₂, 0 < η ∧ η ∉ convexPreBall D₂ q.1 0 (j₂ q.2.2) := by
      by_cases hf0 : j₂ q.2.2 = 0
      · rcases htf (hsub hx₀) with hqf | hne; swap; · exact (hne hf0).elim
        rcases D₂.exists_pos with ⟨η, hη⟩
        exact ⟨η, hη, by rw [hqf, hf0]; dsimp [convexPreBall]; rw [sub_zero]
                         exact D₂.not_cpre_zero η hη.ne'⟩
      cases q.1 <;> dsimp only [convexPreBall] <;> simp only [sub_zero]
      · rcases D₂.spine_no_max |j₂ q.2.2| (abs_pos.mpr hf0) with ⟨η, hη, hn⟩
        exact ⟨η, hη, fun h => hn ((p3_cpre_abs_r D₂ _ _).mpr h)⟩
      · exact ⟨|j₂ q.2.2|, abs_pos.mpr hf0,
          not_not.mpr ((p3_cpre_abs_r D₂ _ _).mpr (p3_cpre_refl D₂ _))⟩
    rcases hηe with ⟨η, hη, hηH⟩
    rcases p3_escape D₂ (lo.map j₂) (hi.map j₂) Set.univ (fun _ _ _ _ _ _ _ => trivial)
      (by simpa using hx₀.1) (by simpa using hx₀.2) trivial hη trivial trivial hηH
      (fun z h1 h2 _ => hsub ⟨fun a ha => h1 _ (List.mem_map_of_mem ha),
        fun b hb => h2 _ (List.mem_map_of_mem hb)⟩) with ⟨⟨_, haM, haH⟩, ⟨_, hbM, hbH⟩⟩
    rcases List.mem_map.mp haM with ⟨a₀, ha₀, rfl⟩; rcases List.mem_map.mp hbM with ⟨b₀, hb₀, rfl⟩
    exact hneg q hq (p3_ball_convex D₁ q.1 _ _ ((hjb _ _ _ _).mpr haH) ((hjb _ _ _ _).mpr hbH)
      (hlo a₀ ha₀).le (hhi b₀ hb₀).le)
  rcases mrad hpe with ⟨p₀, hp₀, hp₀m⟩
  by_cases hr0 : j₁ p₀.2.2 = 0
  · have hγp := hpos p₀ hp₀
    have hs0 : p₀.1 = false := by
      cases hs : p₀.1; · rfl
      rw [hs, hr0] at hγp; exact (hγp (D₁.cpre_zero _)).elim
    rw [hs0, hr0] at hγp
    obtain rfl : γ₁ = j₁ p₀.2.1 :=
      sub_eq_zero.mp (Classical.byContradiction fun h => D₁.not_cpre_zero _ h hγp)
    exact ⟨j₂ p₀.2.1, fun a ha => (hjord _ _).mp (hlo a ha), fun b hb => (hjord _ _).mp (hhi b hb),
      fun p hp => (hjb _ _ _ _).mp (hpos p hp), fun q hq h => hneg q hq ((hjb _ _ _ _).mpr h)⟩
  have hr0₂ : j₂ p₀.2.2 ≠ 0 := fun h => hr0 (le_antisymm
    (by rw [← map_zero j₁]; exact (hjle _ 0).mpr (by simp [h]))
    (by rw [← map_zero j₁]; exact (hjle 0 _).mpr (by simp [h])))
  have hc₀₁ : j₁ p₀.2.1 ∈ convexPreBall D₁ p₀.1 (j₁ p₀.2.1) (j₁ p₀.2.2) := by
    cases p₀.1 <;> dsimp [convexPreBall] <;> rw [sub_self]
    · exact D₁.cpre_zero _
    · exact D₁.not_cpre_zero _ hr0
  have hc₀₂ := (hjb _ _ _ _).mp hc₀₁
  let B₂ := convexPreBall D₂ p₀.1 (j₂ p₀.2.1) (j₂ p₀.2.2)
  have hBs : ∀ p ∈ pos, B₂ ⊆ convexPreBall D₂ p.1 (j₂ p.2.1) (j₂ p.2.2) := fun p hp =>
    p3_ball_sub D₂ ((hjr _ _ _ _).mp (hp₀m p hp)) hc₀₂
      ((hjb _ _ _ _).mp (p3_ball_sub D₁ (hp₀m p hp) (hpos p₀ hp₀) (hpos p hp) hc₀₁))
  let C₂ : Set Γ₂ := {z | (∀ a ∈ lo, j₂ a < z) ∧ (∀ b ∈ hi, z < j₂ b) ∧ z ∈ B₂}
  have hCne : C₂.Nonempty := by
    rcases p3_int_ball_ne D₂ (lo.map j₂) (hi.map j₂) p₀.1 _ _ hr0₂ hlh₂
      (fun _ ha h => by
        rcases List.mem_map.mp ha with ⟨a, ha', rfl⟩; exact (hjb _ _ _ _).mp
          (p3_ball_convex D₁ _ _ _ hc₀₁ (hpos p₀ hp₀) ((hjle _ _).mpr h) (hlo a ha').le))
      (fun _ hb h => by
        rcases List.mem_map.mp hb with ⟨b, hb', rfl⟩; exact (hjb _ _ _ _).mp
          (p3_ball_convex D₁ _ _ _ (hpos p₀ hp₀) hc₀₁ (hhi b hb').le ((hjle _ _).mpr h)))
      with ⟨x, h1, h2, h3⟩
    exact ⟨x, fun a ha => h1 _ (List.mem_map_of_mem ha),
      fun b hb => h2 _ (List.mem_map_of_mem hb), h3⟩
  by_contra hall
  rcases p3_convex_cover D₂ hCne (fun _ hx _ hy _ h1 h2 =>
    ⟨fun a ha => (hx.1 a ha).trans_le h1, fun b hb => h2.trans_lt (hy.2.1 b hb),
      p3_ball_convex D₂ _ _ _ hx.2.2 hy.2.2 h1 h2⟩) neg₂
    (fun z hz => Classical.byContradiction fun hn => hall ⟨z, hz.1, hz.2.1,
      fun p hp => hBs p hp hz.2.2, fun q hq h => hn ⟨_, List.mem_map_of_mem hq, h⟩⟩)
    with ⟨_, hb, hsub⟩
  rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩; rcases hCne with ⟨x₀, hx₀⟩
  by_cases hrad : p3_radLe D₂.cpre p₀.1 (j₂ p₀.2.2) q.1 (j₂ q.2.2)
  · exact hneg q hq (p3_ball_sub D₁ ((hjr _ _ _ _).mpr hrad) hc₀₁
      ((hjb _ _ _ _).mpr (p3_ball_sub D₂ hrad hx₀.2.2 (hsub hx₀) hc₀₂)) (hpos p₀ hp₀))
  rcases p3_pos_sep D₂ p₀.1 q.1 hr0₂ (htf (hsub hx₀)) hrad with ⟨η, hη, hηB, hηH⟩
  rcases p3_escape D₂ (lo.map j₂) (hi.map j₂) B₂ (fun _ a _ b _ => p3_ball_convex D₂ _ _ _ a b)
    (by simpa using hx₀.1) (by simpa using hx₀.2.1) hx₀.2.2 hη
    (p3_ball_shift D₂ _ _ _ x₀ η hx₀.2.2 hηB)
    (sub_eq_add_neg x₀ η ▸ p3_ball_shift D₂ _ _ _ x₀ (-η) hx₀.2.2 (p3_ball_neg D₂ _ _ η hηB)) hηH
    (fun z h1 h2 h3 => hsub ⟨fun a ha => h1 _ (List.mem_map_of_mem ha),
      fun b hb => h2 _ (List.mem_map_of_mem hb), h3⟩) with ⟨⟨_, haM, haH⟩, ⟨_, hbM, hbH⟩⟩
  rcases List.mem_map.mp haM with ⟨a₀, ha₀, rfl⟩; rcases List.mem_map.mp hbM with ⟨b₀, hb₀, rfl⟩
  exact hneg q hq (p3_ball_convex D₁ q.1 _ _ ((hjb _ _ _ _).mpr haH) ((hjb _ _ _ _).mpr hbH)
    (hlo a₀ ha₀).le (hhi b₀ hb₀).le)

private lemma p3_zdiv {Γ₀ : Type*} [AddCommGroup Γ₀]
    (hdiv : ∀ (g : Γ₀) (n : ℕ), 0 < n → ∃ h : Γ₀, n • h = g) {k : ℤ} (hk : k ≠ 0) (β : Γ₀) :
    ∃ c : Γ₀, k • c = -β := by
  rcases Int.natAbs_eq k with e | e
  · rcases hdiv (-β) k.natAbs (Int.natAbs_pos.mpr hk) with ⟨c, hc⟩
    exact ⟨c, by rw [e, natCast_zsmul, hc]⟩
  · rcases hdiv β k.natAbs (Int.natAbs_pos.mpr hk) with ⟨c, hc⟩
    exact ⟨c, by rw [e, neg_zsmul, natCast_zsmul, hc]⟩

private noncomputable def p3_toBall {Γ₀ : Type*} [AddCommGroup Γ₀]
    (hdiv : ∀ (g : Γ₀) (n : ℕ), 0 < n → ∃ h : Γ₀, n • h = g)
    (q : (ℤ × Γ₀) × (ℤ × Γ₀)) : Option (Bool × Bool × Γ₀ × Γ₀) :=
  if h1 : q.1.1 = 0 then
    if h2 : q.2.1 = 0 then none else some (false, true, (p3_zdiv hdiv h2 q.2.2).choose, q.1.2)
  else if h2 : q.2.1 = 0 then some (true, false, (p3_zdiv hdiv h1 q.1.2).choose, q.2.2)
  else some (false, true, (p3_zdiv hdiv h2 q.2.2).choose,
    (p3_zdiv hdiv h1 q.1.2).choose - (p3_zdiv hdiv h2 q.2.2).choose)

private lemma p3_zsmul_lt0 {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {k : ℤ} {x : G} : (0 < k → (k • x < 0 ↔ x < 0)) ∧ (k < 0 → (k • x < 0 ↔ 0 < x)) := by
  have hn : ∀ {n : ℕ}, 0 < n → ∀ {y : G}, n • y < 0 ↔ y < 0 := fun {n} hp {y} =>
    ⟨fun h => lt_of_not_ge fun hy => (nsmul_nonneg hy n).not_gt h, fun hy => by
      induction n with
      | zero => exact (lt_irrefl 0 hp).elim
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with rfl | hm; · simpa using hy
        rw [succ_nsmul]; exact add_neg (ih hm) hy⟩
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · conv_lhs => rw [Int.eq_natAbs_of_nonneg hk.le, natCast_zsmul]
    exact hn (Int.natAbs_pos.mpr hk.ne')
  · have ek : k • x = (-k).natAbs • -x := by
      rw [smul_neg, ← natCast_zsmul, ← Int.eq_natAbs_of_nonneg (neg_nonneg.mpr hk.le),
        neg_zsmul, neg_neg]
    rw [ek, hn (Int.natAbs_pos.mpr (neg_ne_zero.mpr hk.ne)), neg_lt_zero]

private lemma p3_tB_sp {Γ₀ G : Type*} [AddCommGroup Γ₀] [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (hdiv : ∀ (g : Γ₀) (n : ℕ), 0 < n → ∃ h : Γ₀, n • h = g)
    (D : ConvexPreorderedDOAG G) (j : Γ₀ →+ G) (q : (ℤ × Γ₀) × (ℤ × Γ₀)) (γ : G)
    {m s : Bool} {e f : Γ₀} (h : p3_toBall hdiv q = some (m, s, e, f)) :
    D.cpre (q.1.1 • γ + j q.1.2) (q.2.1 • γ + j q.2.2) ↔
      if m then γ ∈ convexPreBall D s (j e) (j f) else γ ∉ convexPreBall D s (j e) (j f) := by
  have fc : ∀ {k : ℤ} (hk : k ≠ 0) (β : Γ₀),
      k • γ + j β = k • (γ - j (p3_zdiv hdiv hk β).choose) := fun hk β => by
    rw [zsmul_sub, ← map_zsmul, (p3_zdiv hdiv hk β).choose_spec, map_neg, sub_neg_eq_add]
  dsimp only [p3_toBall] at h
  by_cases h1 : q.1.1 = 0 <;> by_cases h2 : q.2.1 = 0
    <;> simp only [dif_pos, dif_neg, h1, h2, not_false_eq_true] at h
  · cases h
  all_goals cases h
  · rw [h1, zero_zsmul, zero_add, fc h2, p3_cpre_zsmul_r D h2]; simp [convexPreBall]
  · rw [h2, zero_zsmul, zero_add, fc h1, p3_cpre_zsmul_l D h1]; simp [convexPreBall]
  · rw [fc h1, fc h2, p3_cpre_zsmul_l D h1, p3_cpre_zsmul_r D h2, p3_cpre_collapse D, map_sub]
    simp [convexPreBall]

private lemma p3_doagPre_system_transfer {Γ₀ Γ₁ Γ₂ : Type*} [AddCommGroup Γ₀]
    (hdiv : ∀ (g : Γ₀) (n : ℕ), 0 < n → ∃ h : Γ₀, n • h = g)
    [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
    [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂]
    (D₁ : ConvexPreorderedDOAG Γ₁) (D₂ : ConvexPreorderedDOAG Γ₂) (j₁ : Γ₀ →+ Γ₁) (j₂ : Γ₀ →+ Γ₂)
    (hjord : ∀ a b : Γ₀, j₁ a < j₁ b ↔ j₂ a < j₂ b)
    (hjcp : ∀ a b : Γ₀, D₁.cpre (j₁ a) (j₁ b) ↔ D₂.cpre (j₂ a) (j₂ b))
    (eqs ltZero posZero : List (ℤ × Γ₀)) (cpres ncpres : List ((ℤ × Γ₀) × (ℤ × Γ₀))) (γ₁ : Γ₁)
    (heqs : ∀ p ∈ eqs, p.1 • γ₁ + j₁ p.2 = 0) (hlt : ∀ p ∈ ltZero, p.1 • γ₁ + j₁ p.2 < 0)
    (hgt : ∀ p ∈ posZero, 0 < p.1 • γ₁ + j₁ p.2)
    (hcp : ∀ q ∈ cpres, D₁.cpre (q.1.1 • γ₁ + j₁ q.1.2) (q.2.1 • γ₁ + j₁ q.2.2))
    (hncp : ∀ q ∈ ncpres, ¬ D₁.cpre (q.1.1 • γ₁ + j₁ q.1.2) (q.2.1 • γ₁ + j₁ q.2.2)) :
    ∃ γ₂ : Γ₂, (∀ p ∈ eqs, p.1 • γ₂ + j₂ p.2 = 0) ∧ (∀ p ∈ ltZero, p.1 • γ₂ + j₂ p.2 < 0) ∧
      (∀ p ∈ posZero, 0 < p.1 • γ₂ + j₂ p.2) ∧
      (∀ q ∈ cpres, D₂.cpre (q.1.1 • γ₂ + j₂ q.1.2) (q.2.1 • γ₂ + j₂ q.2.2)) ∧
      (∀ q ∈ ncpres, ¬ D₂.cpre (q.1.1 • γ₂ + j₂ q.1.2) (q.2.1 • γ₂ + j₂ q.2.2)) := by
  have hj0 : ∀ a, j₁ a = 0 ↔ j₂ a = 0 := fun a => by
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt,
      ← map_zero j₁, ← map_zero j₂, hjord, hjord]
  have fac₁ : ∀ {k : ℤ} (hk : k ≠ 0) (β : Γ₀),
      k • γ₁ + j₁ β = k • (γ₁ - j₁ (p3_zdiv hdiv hk β).choose) := fun hk β => by
    rw [zsmul_sub, ← map_zsmul, (p3_zdiv hdiv hk β).choose_spec, map_neg, sub_neg_eq_add]
  have fac₂ : ∀ (γ : Γ₂) {k : ℤ} (hk : k ≠ 0) (β : Γ₀),
      k • γ + j₂ β = k • (γ - j₂ (p3_zdiv hdiv hk β).choose) := fun _ {_} hk β => by
    rw [zsmul_sub, ← map_zsmul, (p3_zdiv hdiv hk β).choose_spec, map_neg, sub_neg_eq_add]
  by_cases henz : ∃ p ∈ eqs, p.1 ≠ 0
  · rcases henz with ⟨p₀, hp₀, hk₀⟩; rcases p3_zdiv hdiv hk₀ p₀.2 with ⟨c, hc⟩
    have h0 : p₀.1 • (γ₁ - j₁ c) = 0 := by
      rw [zsmul_sub, ← map_zsmul, hc, map_neg, sub_neg_eq_add]; exact heqs p₀ hp₀
    have hγ : γ₁ = j₁ c := sub_eq_zero.mp (Classical.byContradiction fun hne => by
      have h0n : p₀.1 • -(γ₁ - j₁ c) = 0 := by rw [zsmul_neg, h0, neg_zero]
      rcases lt_or_gt_of_ne hk₀ with h | h <;> rcases lt_or_gt_of_ne hne with u | u
      · exact lt_irrefl (0 : Γ₁) (h0n ▸ (p3_zsmul_lt0.2 h).mpr (neg_pos.mpr u))
      · exact lt_irrefl (0 : Γ₁) (h0 ▸ (p3_zsmul_lt0.2 h).mpr u)
      · exact lt_irrefl (0 : Γ₁) (h0 ▸ (p3_zsmul_lt0.1 h).mpr u)
      · exact lt_irrefl (0 : Γ₁) (h0n ▸ (p3_zsmul_lt0.1 h).mpr (neg_neg_of_pos u)))
    subst hγ
    exact ⟨j₂ c,
      fun p hp => by rw [← map_zsmul, ← map_add]; exact (hj0 _).mp (by simpa using heqs p hp),
      fun p hp => by rw [← map_zero j₂, ← map_zsmul, ← map_add]
                     exact (hjord _ 0).mp (by simpa using hlt p hp),
      fun p hp => by rw [← map_zero j₂, ← map_zsmul, ← map_add]
                     exact (hjord 0 _).mp (by simpa using hgt p hp),
      fun q hq => by rw [← map_zsmul, ← map_add, ← map_zsmul, ← map_add]
                     exact (hjcp _ _).mp (by simpa only [map_add, map_zsmul] using hcp q hq),
      fun q hq h => hncp q hq (by
        rw [← map_zsmul, ← map_add, ← map_zsmul, ← map_add] at h
        simpa only [map_add, map_zsmul] using (hjcp _ _).mpr h)⟩
  let allLt := ltZero ++ posZero.map fun p => (-p.1, -p.2)
  have ha₁ : ∀ p ∈ allLt, p.1 • γ₁ + j₁ p.2 < 0 := fun p hp => (List.mem_append.mp hp).elim
    (hlt p) fun h => by rcases List.mem_map.mp h with ⟨p', hp', rfl⟩
                        rw [neg_zsmul, map_neg, ← neg_add]; exact neg_lt_zero.mpr (hgt p' hp')
  let lo := allLt.filterMap fun p => if h : p.1 < 0 then some (p3_zdiv hdiv h.ne p.2).choose
    else none
  let hi := allLt.filterMap fun p => if h : 0 < p.1 then some (p3_zdiv hdiv h.ne' p.2).choose
    else none
  let pick (w : Bool) (qs : List ((ℤ × Γ₀) × (ℤ × Γ₀))) := qs.filterMap fun q =>
    match p3_toBall hdiv q with | some (m, b) => if m = w then some b else none | none => none
  rcases p3_ball_transfer D₁ D₂ j₁ j₂ hjord hjcp lo hi (pick true cpres ++ pick false ncpres)
    (pick false cpres ++ pick true ncpres) γ₁
    (fun _ h => by rcases List.mem_filterMap.mp h with ⟨p, hp, e⟩; split_ifs at e with hk; cases e
                   exact sub_pos.mp ((p3_zsmul_lt0.2 hk).mp (fac₁ hk.ne p.2 ▸ ha₁ p hp)))
    (fun _ h => by rcases List.mem_filterMap.mp h with ⟨p, hp, e⟩; split_ifs at e with hk; cases e
                   exact sub_neg.mp ((p3_zsmul_lt0.1 hk).mp (fac₁ hk.ne' p.2 ▸ ha₁ p hp)))
    (fun b hb => by
      rcases List.mem_append.mp hb with h | h <;> rcases List.mem_filterMap.mp h with ⟨q, hq, e⟩
        <;> rcases hr : p3_toBall hdiv q with _ | ⟨m, s, u, f⟩ <;> rw [hr] at e
      · cases e
      · dsimp only at e; split_ifs at e with hm; cases e; subst hm
        simpa using (p3_tB_sp hdiv D₁ j₁ q γ₁ hr).mp (hcp q hq)
      · cases e
      · dsimp only at e; split_ifs at e with hm; cases e; subst hm
        exact Classical.not_not.mp fun hn =>
          hncp q hq ((p3_tB_sp hdiv D₁ j₁ q γ₁ hr).mpr (by simpa using hn)))
    (fun b hb => by
      rcases List.mem_append.mp hb with h | h <;> rcases List.mem_filterMap.mp h with ⟨q, hq, e⟩
        <;> rcases hr : p3_toBall hdiv q with _ | ⟨m, s, u, f⟩ <;> rw [hr] at e
      · cases e
      · dsimp only at e; split_ifs at e with hm; cases e; subst hm
        simpa using (p3_tB_sp hdiv D₁ j₁ q γ₁ hr).mp (hcp q hq)
      · cases e
      · dsimp only at e; split_ifs at e with hm; cases e; subst hm
        exact fun hm => hncp q hq ((p3_tB_sp hdiv D₁ j₁ q γ₁ hr).mpr hm))
    with ⟨γ₂, hlo₂, hhi₂, hpos₂, hneg₂⟩
  have ha₂ : ∀ p ∈ allLt, p.1 • γ₂ + j₂ p.2 < 0 := fun p hp => by
    rcases lt_trichotomy p.1 0 with h | h | h
    · rw [fac₂ γ₂ h.ne, p3_zsmul_lt0.2 h, sub_pos]
      exact hlo₂ _ (List.mem_filterMap.mpr ⟨p, hp, dif_pos h⟩)
    · have h1 := ha₁ p hp; rw [h, zero_zsmul, zero_add] at h1 ⊢
      rw [← map_zero j₂]; exact (hjord p.2 0).mp (by rwa [map_zero])
    · rw [fac₂ γ₂ h.ne', p3_zsmul_lt0.1 h, sub_neg]
      exact hhi₂ _ (List.mem_filterMap.mpr ⟨p, hp, dif_pos h⟩)
  have h00 : ∀ {q}, p3_toBall hdiv q = none → q.1.1 = 0 ∧ q.2.1 = 0 := fun {q} hr => by
    dsimp only [p3_toBall] at hr; by_cases a : q.1.1 = 0 <;> by_cases b : q.2.1 = 0
      <;> simp [a, b] at hr; exact ⟨a, b⟩
  refine ⟨γ₂, fun p hp => ?_, fun p hp => ha₂ p (List.mem_append_left _ hp), fun p hp => ?_,
    fun q hq => ?_, fun q hq => ?_⟩
  · have h0 : p.1 = 0 := Classical.not_not.mp fun h => henz ⟨p, hp, h⟩
    have h1 := heqs p hp; rw [h0, zero_zsmul, zero_add] at h1 ⊢; exact (hj0 p.2).mp h1
  · have h := ha₂ (-p.1, -p.2) (List.mem_append_right _ (List.mem_map_of_mem hp))
    rwa [neg_zsmul, map_neg, ← neg_add, neg_lt_zero] at h
  · rcases hr : p3_toBall hdiv q with _ | ⟨m, s, u, f⟩
    · rcases h00 hr with ⟨a, b⟩; have c := hcp q hq; simp only [a, b, zero_zsmul, zero_add] at c ⊢
      exact (hjcp _ _).mp c
    rw [p3_tB_sp (m := m) (s := s) (e := u) (f := f) hdiv D₂ j₂ q γ₂ hr]; cases m
    · exact hneg₂ (s, u, f) (List.mem_append_left _ (List.mem_filterMap.mpr ⟨q, hq, by simp [hr]⟩))
    · exact hpos₂ (s, u, f) (List.mem_append_left _ (List.mem_filterMap.mpr ⟨q, hq, by simp [hr]⟩))
  · rcases hr : p3_toBall hdiv q with _ | ⟨m, s, u, f⟩
    · rcases h00 hr with ⟨a, b⟩; have c := hncp q hq; simp only [a, b, zero_zsmul, zero_add] at c ⊢
      exact fun h => c ((hjcp _ _).mpr h)
    rw [p3_tB_sp (m := m) (s := s) (e := u) (f := f) hdiv D₂ j₂ q γ₂ hr]; cases m
    · exact not_not.mpr
        (hpos₂ (s, u, f) (List.mem_append_right _ (List.mem_filterMap.mpr ⟨q, hq, by simp [hr]⟩)))
    · exact hneg₂ (s, u, f)
        (List.mem_append_right _ (List.mem_filterMap.mpr ⟨q, hq, by simp [hr]⟩))

/-- Two-variable collapse, midpoint non-covering of order-convex sets by finitely many convex
`cpre`-balls, and full one-variable affine existential transfer between divisible ordered abelian
groups with a DLO-spine convex-subgroup preorder. -/
theorem doagPre_two_var_collapse_and_transfer
    {Γ₁ : Type*} [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
    (D₁ : ConvexPreorderedDOAG Γ₁) :
    (∀ c₁ c₂ γ : Γ₁, c₁ ≠ c₂ → (D₁.cpre (γ - c₁) (γ - c₂) ↔ D₁.cpre (c₁ - c₂) (γ - c₂))) ∧
    (∀ (C : Set Γ₁), C.Nonempty → (∀ x ∈ C, ∀ y ∈ C, ∀ z : Γ₁, x ≤ z → z ≤ y → z ∈ C) →
      ∀ balls : List (Bool × Γ₁ × Γ₁),
        (∀ γ ∈ C, ∃ b ∈ balls, γ ∈ convexPreBall D₁ b.1 b.2.1 b.2.2) →
        ∃ b ∈ balls, C ⊆ convexPreBall D₁ b.1 b.2.1 b.2.2) ∧
    (∀ {Γ₂ : Type*} [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂]
        (D₂ : ConvexPreorderedDOAG Γ₂) (j : Γ₁ →+ Γ₂), StrictMono j →
        (∀ a b : Γ₁, D₂.cpre (j a) (j b) ↔ D₁.cpre a b) →
        ∀ (eqs ltZero posZero : List (ℤ × Γ₁)) (cpres ncpres : List ((ℤ × Γ₁) × (ℤ × Γ₁))),
          (∃ γ₂ : Γ₂, (∀ p ∈ eqs, p.1 • γ₂ + j p.2 = 0) ∧ (∀ p ∈ ltZero, p.1 • γ₂ + j p.2 < 0) ∧
            (∀ p ∈ posZero, 0 < p.1 • γ₂ + j p.2) ∧
            (∀ q ∈ cpres, D₂.cpre (q.1.1 • γ₂ + j q.1.2) (q.2.1 • γ₂ + j q.2.2)) ∧
            (∀ q ∈ ncpres, ¬ D₂.cpre (q.1.1 • γ₂ + j q.1.2) (q.2.1 • γ₂ + j q.2.2))) →
          (∃ γ₁ : Γ₁, (∀ p ∈ eqs, p.1 • γ₁ + p.2 = 0) ∧ (∀ p ∈ ltZero, p.1 • γ₁ + p.2 < 0) ∧
            (∀ p ∈ posZero, 0 < p.1 • γ₁ + p.2) ∧
            (∀ q ∈ cpres, D₁.cpre (q.1.1 • γ₁ + q.1.2) (q.2.1 • γ₁ + q.2.2)) ∧
            (∀ q ∈ ncpres, ¬ D₁.cpre (q.1.1 • γ₁ + q.1.2) (q.2.1 • γ₁ + q.2.2)))) :=
  ⟨fun c₁ c₂ γ _ => p3_cpre_collapse D₁ c₁ c₂ γ, fun _ => p3_convex_cover D₁,
   fun {_ _ _ _} D₂ j hm hc e l p cp nc ⟨γ₂, h1, h2, h3, h4, h5⟩ =>
    p3_doagPre_system_transfer D₁.divisible D₂ D₁ j (AddMonoidHom.id Γ₁) (fun _ _ => hm.lt_iff_lt)
      hc e l p cp nc γ₂ h1 h2 h3 h4 h5⟩

private lemma p3_nonunits_iff {F : Type*} [Field F] (W : ValuationSubring F) (x : F) :
    x ∈ W.nonunits ↔ x = 0 ∨ x⁻¹ ∉ W := W.mem_nonunits_iff_or

private lemma p3_maxIdeal_iff {F : Type*} [Field F] (W : ValuationSubring F) (x : W) :
    x ∈ IsLocalRing.maximalIdeal W ↔ x.1 ∈ W.nonunits := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, p3_nonunits_iff]
  by_cases hx : x.1 = 0
  · simp only [hx, true_or, iff_true]; rintro ⟨u, e⟩
    have h : (u : F) * (u.inv : F) = 1 := congr_arg Subtype.val u.val_inv
    rw [e, hx, zero_mul] at h; exact one_ne_zero h.symm
  simp only [hx, false_or]
  exact ⟨fun h hi => h ⟨⟨x, ⟨x.1⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ hx),
    Subtype.ext (inv_mul_cancel₀ hx)⟩, rfl⟩, fun h ⟨u, e⟩ => h (by
    have m : (u.inv : F) * x.1 = 1 := by have c := congr_arg Subtype.val u.inv_val; rwa [e] at c
    exact (show x.1⁻¹ = (u.inv : F) by rw [← one_mul x.1⁻¹, ← m, mul_assoc,
      mul_inv_cancel₀ hx, mul_one]) ▸ u.inv.2)⟩

private lemma p3_vmem_int {K E : Type*} [Field K] [Field E] [Algebra K E] (V₀ : ValuationSubring K)
    (W : ValuationSubring E) (hW : W.comap (algebraMap K E) = V₀) {x : E}
    (hx : IsIntegral V₀ x) : x ∈ W := by
  rcases hx with ⟨P, hPm, hPe⟩
  let f : V₀ →+* W :=
    { toFun := fun a => ⟨algebraMap K E a.1, (ValuationSubring.ext_iff.mp hW.symm a.1).mp a.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_one' := Subtype.ext (map_one _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
  rcases IsIntegrallyClosed.isIntegral_iff.mp (⟨P.map f, hPm.map f, by rwa [Polynomial.eval₂_map]⟩ :
    IsIntegral W x) with ⟨w, rfl⟩; exact w.2

private lemma p3_galois_val_finite {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K]
    [FiniteDimensional K E] [IsGalois K E] (V₀ : ValuationSubring K)
    (hchar : ∀ n : ℕ, n ≠ 0 → (n : K)⁻¹ ∈ V₀) (W₁ W₂ : ValuationSubring E)
    (hW₁ : W₁.comap (algebraMap K E) = V₀) (hW₂ : W₂.comap (algebraMap K E) = V₀) :
    ∃ τ : E ≃ₐ[K] E, W₂.comap τ.toRingHom = W₁ := by
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let _ := Classical.decEq (E ≃ₐ[K] E); let B := integralClosure V₀ E
  have hint : ∀ (W : ValuationSubring E), W.comap (algebraMap K E) = V₀ → ∀ {y : E},
      (∀ g : E ≃ₐ[K] E, g y ∈ W) → y ∈ B := fun W hW {y} hy => by
    let P : Polynomial E := ∏ g : E ≃ₐ[K] E, (Polynomial.X - Polynomial.C (g y))
    have hPm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hPW : ∀ s : Finset (E ≃ₐ[K] E), ∀ i,
        (∏ g ∈ s, (Polynomial.X - Polynomial.C (g y))).coeff i ∈ W := fun s =>
      Finset.induction_on s (fun i => by rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs
                                           <;> [exact W.one_mem; exact W.zero_mem])
        fun a s has ih i => by
          rw [Finset.prod_insert has, Polynomial.coeff_mul]
          refine sum_mem fun p _ => mul_mem ?_ (ih p.2)
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]; refine sub_mem ?_ ?_
          · split_ifs <;> [exact W.one_mem; exact W.zero_mem]
          · split_ifs <;> [exact hy a; exact W.zero_mem]
    have hPK : ∀ i, ∃ c : V₀, algebraMap K E c.1 = P.coeff i := fun i => by
      have hb : P.coeff i ∈ (⊥ : IntermediateField K E) := by
        rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K E)]; rintro ⟨h, _⟩
        change h.toRingHom (P.coeff i) = P.coeff i; rw [← Polynomial.coeff_map]
        refine congr_arg (fun q : Polynomial E => q.coeff i) ?_
        simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun _ => rfl
      rcases IntermediateField.mem_bot.mp hb with ⟨c, hc⟩
      exact ⟨⟨c, by rw [← hW]; change algebraMap K E c ∈ W; rw [hc]; exact hPW _ i⟩, hc⟩
    let Q : Polynomial V₀ := ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial i (hPK i).choose
    have hinj : Function.Injective (algebraMap V₀ E) := fun _ _ h =>
      Subtype.ext ((algebraMap K E).injective h)
    have hQm : Q.map (algebraMap V₀ E) = P := Polynomial.ext fun i => by
      simp only [Q, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with hi; · exact (hPK i).choose_spec
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    exact ⟨Q, by
        rw [Polynomial.Monic, Polynomial.leadingCoeff,
          ← Polynomial.natDegree_map_eq_of_injective hinj Q, hQm]
        exact hinj (by rw [← Polynomial.coeff_map, hQm, ← Polynomial.leadingCoeff,
          hPm.leadingCoeff, map_one]),
      by rw [← Polynomial.eval_map, hQm, Polynomial.eval_prod]
         exact Finset.prod_eq_zero (Finset.mem_univ (1 : E ≃ₐ[K] E)) (by simp)⟩
  let toW (W : ValuationSubring E) (hW : W.comap (algebraMap K E) = V₀) : B →+* W :=
    { toFun := fun b => ⟨b.1, p3_vmem_int V₀ W hW b.2⟩
      map_zero' := rfl, map_one' := rfl, map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  let P₁ := Ideal.comap (toW W₁ hW₁) (IsLocalRing.maximalIdeal W₁)
  let P₂ := Ideal.comap (toW W₂ hW₂) (IsLocalRing.maximalIdeal W₂)
  have _ : P₁.IsPrime := Ideal.comap_isPrime _ _
  have _ : P₂.IsPrime := Ideal.comap_isPrime _ _
  have hlo : ∀ W hW, (Ideal.comap (toW W hW) (IsLocalRing.maximalIdeal W)).LiesOver
      (IsLocalRing.maximalIdeal V₀) := fun W hW => ⟨Ideal.ext fun a => by
    rw [p3_maxIdeal_iff, Ideal.mem_comap, Ideal.mem_comap, p3_maxIdeal_iff]
    change a.1 ∈ V₀.nonunits ↔ algebraMap K E a.1 ∈ W.nonunits
    rw [p3_nonunits_iff, p3_nonunits_iff, ← map_inv₀, map_eq_zero_iff _ (algebraMap K E).injective]
    exact or_congr_right (not_congr (ValuationSubring.ext_iff.mp hW a.1⁻¹).symm)⟩
  have _ := hlo W₁ hW₁; have _ := hlo W₂ hW₂
  have _ : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension V₀ K E B
  let _ : MulSemiringAction (E ≃ₐ[K] E) B := IsIntegralClosure.MulSemiringAction V₀ K E B
  have _ : IsGaloisGroup (E ≃ₐ[K] E) V₀ B := IsGaloisGroup.of_isFractionRing (E ≃ₐ[K] E) V₀ B K E
  rcases Ideal.exists_smul_eq_of_isGaloisGroup (IsLocalRing.maximalIdeal V₀) P₁ P₂ (E ≃ₐ[K] E)
    with ⟨τ, hτ⟩
  let W₂' := W₂.comap τ.toRingHom
  have hW₂' : W₂'.comap (algebraMap K E) = V₀ :=
    ValuationSubring.ext_iff.mpr fun c => by
    change τ (algebraMap K E c) ∈ W₂ ↔ c ∈ V₀; rw [τ.commutes, ← hW₂]; rfl
  have hal : ∀ b : B, b.1 ∈ W₁.nonunits ↔ b.1 ∈ W₂'.nonunits := fun b => by
    have hbP : b ∈ P₁ ↔ τ • b ∈ P₂ := ⟨fun h => hτ ▸ Ideal.mem_map_of_mem _ h, fun h => by
      rw [← hτ] at h; exact (Ideal.ext_iff.mp (Ideal.comap_map_of_bijective
        (MulSemiringAction.toRingHom (E ≃ₐ[K] E) B τ) (MulAction.bijective τ)) b).mp h⟩
    have h1 : b ∈ P₁ ↔ b.1 ∈ W₁.nonunits := p3_maxIdeal_iff W₁ _
    have h2 : τ • b ∈ P₂ ↔ (τ • b).1 ∈ W₂.nonunits := p3_maxIdeal_iff W₂ _
    rw [← h1, hbP, h2, p3_nonunits_iff, p3_nonunits_iff,
      show (τ • b).1 = τ b.1 from algebraMap_galRestrict_apply V₀ τ b,
      map_eq_zero_iff _ τ.injective, ← map_inv₀]; rfl
  have sub : ∀ (U₁ U₂ : ValuationSubring E), U₁.comap (algebraMap K E) = V₀ →
      U₂.comap (algebraMap K E) = V₀ → (∀ b : B, b.1 ∈ U₁.nonunits ↔ b.1 ∈ U₂.nonunits) →
      ∀ x ∈ U₁, x ∈ U₂ := fun U₁ U₂ hU₁ hU₂ ha x hx => by
    let _ : ∀ P : Prop, Decidable P := Classical.dec
    have hn : ∀ n : ℕ, n ≠ 0 → (n : E)⁻¹ ∈ U₁ := fun n h => by
      simpa using (show algebraMap K E (n : K)⁻¹ ∈ U₁ by rw [← U₁.mem_comap, hU₁]; exact hchar n h)
    let S : Finset ℕ := (Finset.range (Fintype.card (E ≃ₐ[K] E) + 2)).erase 0
    have hme : ∃ m ∈ S, ∀ g : E ≃ₐ[K] E, g x ∈ U₁ → 1 + (m : E) * g x ∉ U₁.nonunits := by
      by_contra hall
      have stp : ∀ g : E ≃ₐ[K] E, g x ∈ U₁ → ∀ a b : ℕ, a < b → 1 + (a : E) * g x ∈ U₁.nonunits →
          1 + (b : E) * g x ∈ U₁.nonunits → False := fun g hgx a b hab h1 h2 => by
        have hd : ((b - a : ℕ) : E) * g x ∈ U₁.nonunits :=
          (show ((b - a : ℕ) : E) * g x = 1 + b * g x - (1 + a * g x) by
            push_cast [Nat.cast_sub hab.le]; ring) ▸ U₁.nonunits.sub_mem h2 h1
        have hba := Nat.sub_ne_zero_of_lt hab
        have hgxM : g x ∈ U₁.nonunits := by
          have q := (p3_maxIdeal_iff U₁ _).mp ((IsLocalRing.maximalIdeal U₁).mul_mem_left
            ⟨_, hn _ hba⟩ ((p3_maxIdeal_iff U₁ ⟨_, mul_mem (natCast_mem U₁ _) hgx⟩).mpr hd))
          change ((b - a : ℕ) : E)⁻¹ * _ ∈ _ at q
          rwa [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hba), one_mul] at q
        have h1M : (1 : E) ∈ U₁.nonunits := (by ring : (1 : E) = 1 + a * g x - a * g x) ▸
          U₁.nonunits.sub_mem h1 ((p3_maxIdeal_iff U₁ _).mp
            ((IsLocalRing.maximalIdeal U₁).mul_mem_left ⟨a, natCast_mem U₁ a⟩
              ((p3_maxIdeal_iff U₁ ⟨g x, hgx⟩).mpr hgxM)))
        exact ((p3_nonunits_iff _ _).mp h1M).resolve_left one_ne_zero (by simp [U₁.one_mem])
      let bad : Finset ℕ := Finset.univ.biUnion fun g : E ≃ₐ[K] E =>
        if g x ∈ U₁ then S.filter (fun m : ℕ => 1 + (m : E) * g x ∈ U₁.nonunits) else ∅
      have hs : S ⊆ bad := fun m hm => by
        rcases not_forall.mp (fun h => hall ⟨m, hm, h⟩) with ⟨g, hg⟩
        have hgx : g x ∈ U₁ := Classical.not_not.mp fun h => hg fun c => (h c).elim
        exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, by
          rw [if_pos hgx]; exact Finset.mem_filter.mpr ⟨hm, Classical.not_not.mp fun h =>
            hg fun _ => h⟩⟩
      have hle : bad.card ≤ Fintype.card (E ≃ₐ[K] E) := Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum (s := Finset.univ) (g := fun _ : E ≃ₐ[K] E => 1) fun g _ => by
          by_cases hgx : g x ∈ U₁; swap; · rw [if_neg hgx]; exact Nat.zero_le 1
          rw [if_pos hgx]
          exact Finset.card_le_one.mpr fun a ha b hb => Classical.byContradiction fun ne =>
            (lt_or_gt_of_ne ne).elim
              (fun h => stp g hgx a b h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
              fun h => stp g hgx b a h (Finset.mem_filter.mp hb).2
                (Finset.mem_filter.mp ha).2).trans (by simp))
      have hSc : S.card = Fintype.card (E ≃ₐ[K] E) + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.zero_lt_succ _)),
          Finset.card_range]; rfl
      exact Nat.not_succ_le_self _ (hSc ▸ (Finset.card_le_card hs).trans hle)
    rcases hme with ⟨m, hmS, hmg⟩; have hm0 := (Finset.mem_erase.mp hmS).1
    let b : E := (1 + (m : E) * x)⁻¹
    have hcj : ∀ g : E ≃ₐ[K] E, g b ∈ U₁ ∧ g (b * x) ∈ U₁ := fun g => by
      have hgb : g b = (1 + (m : E) * g x)⁻¹ := by simp [b]
      by_cases hgx : g x ∈ U₁
      · have hi : (1 + (m : E) * g x)⁻¹ ∈ U₁ := Classical.not_not.mp fun h =>
          hmg g hgx ((p3_nonunits_iff _ _).mpr (Or.inr h))
        exact ⟨hgb ▸ hi, by rw [map_mul, hgb]; exact mul_mem hi hgx⟩
      have h0 : g x ≠ 0 := fun h => hgx (h ▸ U₁.zero_mem)
      have hui : ((g x)⁻¹ + (m : E))⁻¹ ∈ U₁ := Classical.byContradiction fun hni =>
        ((p3_nonunits_iff _ _).mp ((by ring : (m : E) = (g x)⁻¹ + m - (g x)⁻¹) ▸
          U₁.nonunits.sub_mem ((p3_nonunits_iff _ _).mpr (Or.inr hni))
            ((p3_nonunits_iff _ _).mpr (Or.inr (by rwa [inv_inv]))))).resolve_left
          (Nat.cast_ne_zero.mpr hm0) (hn m hm0)
      have hf : 1 + (m : E) * g x = g x * ((g x)⁻¹ + m) := by
        rw [mul_add, mul_inv_cancel₀ h0, mul_comm (g x)]
      exact ⟨by rw [hgb, hf, mul_inv_rev]; exact mul_mem hui
                  ((U₁.mem_or_inv_mem _).resolve_left hgx),
        by rw [map_mul, hgb, hf, mul_inv_rev, mul_assoc, inv_mul_cancel₀ h0, mul_one]; exact hui⟩
    have h1n : 1 + (m : E) * x ∉ U₁.nonunits := by simpa using hmg 1 (by simpa using hx)
    have h10 : 1 + (m : E) * x ≠ 0 := fun h => h1n ((p3_nonunits_iff _ _).mpr (Or.inl h))
    have hbn : b ∉ U₁.nonunits := fun h => ((p3_nonunits_iff _ _).mp h).elim (inv_ne_zero h10)
      fun hi => (inv_inv (1 + (m : E) * x) ▸ hi) (add_mem U₁.one_mem
        (mul_mem (natCast_mem U₁ m) hx))
    have hbi : b⁻¹ ∈ U₂ := Classical.not_not.mp fun h =>
      hbn ((ha ⟨b, hint U₁ hU₁ fun g => (hcj g).1⟩).mpr ((p3_nonunits_iff _ _).mpr (Or.inr h)))
    rw [show x = b⁻¹ * (b * x) by rw [← mul_assoc, inv_mul_cancel₀ (inv_ne_zero h10), one_mul] ]
    exact mul_mem hbi (p3_vmem_int V₀ U₂ hU₂ (hint U₁ hU₁ fun g => (hcj g).2))
  exact ⟨τ, ValuationSubring.ext_iff.mpr fun x =>
    ⟨sub W₂' W₁ hW₂' hW₁ (fun b => (hal b).symm) x, sub W₁ W₂' hW₁ hW₂' hal x⟩⟩

private structure p3_ValExt (K L : Type*) [Field K] [Field L] [Algebra K L]
    (V₁ V₂ : ValuationSubring L) where
  field : IntermediateField K L
  hom : field →ₐ[K] L
  align : V₂.comap hom.toRingHom = V₁.comap field.val.toRingHom

private lemma p3_galois_val_trans {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L] (V₁ V₂ : ValuationSubring L)
    (hcomap : V₁.comap (algebraMap K L) = V₂.comap (algebraMap K L))
    (hchar : ∀ n : ℕ, n ≠ 0 → (n : K)⁻¹ ∈ V₁.comap (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, V₂.comap σ.toRingHom = V₁ := by
  let _ : Preorder (p3_ValExt K L V₁ V₂) :=
    { le := fun p q => ∃ h : p.field ≤ q.field, ∀ x : p.field, q.hom ⟨x.1, h x.2⟩ = p.hom x
      le_refl := fun _ => ⟨le_rfl, fun _ => rfl⟩
      le_trans := fun _ _ _ ⟨h1, e1⟩ ⟨h2, e2⟩ =>
        ⟨h1.trans h2, fun x => (e2 ⟨x.1, h1 x.2⟩).trans (e1 x)⟩ }
  let botE : p3_ValExt K L V₁ V₂ :=
    { field := ⊥, hom := (⊥ : IntermediateField K L).val
      align := ValuationSubring.ext_iff.mpr fun x => by
        rcases IntermediateField.mem_bot.mp x.2 with ⟨c, hc⟩
        change x.1 ∈ V₂ ↔ x.1 ∈ V₁; rw [← hc]
        exact (ValuationSubring.ext_iff.mp hcomap c).symm }
  rcases zorn_le_nonempty₀ (Set.univ : Set (p3_ValExt K L V₁ V₂)) (fun c _ hc p₀ hp₀ => by
    have dir : ∀ {x y : L}, x ∈ ⋃ p ∈ c, (p.field : Set L) → y ∈ ⋃ p ∈ c, (p.field : Set L) →
        ∃ r ∈ c, x ∈ r.field ∧ y ∈ r.field := fun hx hy => by
      rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩; rcases Set.mem_iUnion₂.mp hy with ⟨q, hq, hyq⟩
      rcases hc.directedOn p hp q hq with ⟨r, hr, ⟨hpr, _⟩, ⟨hqr, _⟩⟩
      exact ⟨r, hr, hpr hxp, hqr hyq⟩
    let F : IntermediateField K L :=
      { carrier := ⋃ p ∈ c, (p.field : Set L)
        add_mem' := fun {_ _} hx hy => let ⟨r, hr, a, b⟩ := dir hx hy
          Set.mem_iUnion₂.mpr ⟨r, hr, r.field.add_mem a b⟩
        zero_mem' := Set.mem_iUnion₂.mpr ⟨p₀, hp₀, p₀.field.zero_mem⟩
        mul_mem' := fun {_ _} hx hy => let ⟨r, hr, a, b⟩ := dir hx hy
          Set.mem_iUnion₂.mpr ⟨r, hr, r.field.mul_mem a b⟩
        one_mem' := Set.mem_iUnion₂.mpr ⟨p₀, hp₀, p₀.field.one_mem⟩
        algebraMap_mem' := fun k => Set.mem_iUnion₂.mpr ⟨p₀, hp₀, p₀.field.algebraMap_mem k⟩
        inv_mem' := fun {_} hx => let ⟨p, hp, a⟩ := Set.mem_iUnion₂.mp hx
          Set.mem_iUnion₂.mpr ⟨p, hp, p.field.inv_mem a⟩ }
    have hex : ∀ x : F, ∃ p, p ∈ c ∧ x.1 ∈ p.field := fun x =>
      let ⟨p, hp, a⟩ := Set.mem_iUnion₂.mp x.2; ⟨p, hp, a⟩
    let fn (x : F) : L := (hex x).choose.hom ⟨x.1, (hex x).choose_spec.2⟩
    have hfn : ∀ p ∈ c, ∀ (x : F) (hx : x.1 ∈ p.field), fn x = p.hom ⟨x.1, hx⟩ := fun p hp x hx =>
      let ⟨_, _, ⟨_, e1⟩, ⟨_, e2⟩⟩ := hc.directedOn _ (hex x).choose_spec.1 p hp
      (e1 _).symm.trans (e2 ⟨x.1, hx⟩)
    let homF : F →ₐ[K] L :=
      { toFun := fn
        map_one' := (hfn p₀ hp₀ 1 p₀.field.one_mem).trans p₀.hom.map_one
        map_zero' := (hfn p₀ hp₀ 0 p₀.field.zero_mem).trans p₀.hom.map_zero
        map_mul' := fun x y => by
          rcases dir x.2 y.2 with ⟨r, hr, a, b⟩
          rw [hfn r hr x a, hfn r hr y b, hfn r hr (x * y) (r.field.mul_mem a b), ← map_mul]; rfl
        map_add' := fun x y => by
          rcases dir x.2 y.2 with ⟨r, hr, a, b⟩
          rw [hfn r hr x a, hfn r hr y b, hfn r hr (x + y) (r.field.add_mem a b), ← map_add]; rfl
        commutes' := fun k =>
          (hfn p₀ hp₀ _ (p₀.field.algebraMap_mem k)).trans (p₀.hom.commutes k) }
    refine ⟨⟨F, homF, ValuationSubring.ext_iff.mpr fun x => ?_⟩, trivial, fun p hp =>
      ⟨fun _ hx => Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩, fun x => hfn p hp ⟨x.1, _⟩ x.2⟩⟩
    rcases hex x with ⟨p, hp, a⟩; change fn x ∈ V₂ ↔ x.1 ∈ V₁; rw [hfn p hp x a]
    exact ValuationSubring.ext_iff.mp p.align ⟨x.1, a⟩) botE trivial with ⟨M, _, hMmax⟩
  have htop : M.field = ⊤ := eq_top_iff.mpr fun x _ => by
    let F := M.field; let P := minpoly F x
    have hP0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := F) x)
    let EF : IntermediateField F L := IntermediateField.adjoin F (P.rootSet L)
    have _ : FiniteDimensional F EF :=
      IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
    have _ : P.IsSplittingField F EF :=
      IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have _ : Normal F EF := Normal.of_isSplittingField P
    have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have _ : IsGalois F EF := IsGalois.mk
    have ⟨σ₁, hσ₁⟩ : ∃ f : EF →+* L, ∀ y : F, f (algebraMap F EF y) = M.hom y :=
      let _ : Algebra F L := M.hom.toRingHom.toAlgebra
      have _ : Algebra.IsAlgebraic F EF := Algebra.IsAlgebraic.of_finite F EF
      let φ : EF →ₐ[F] L := IsAlgClosed.lift; ⟨φ.toRingHom, φ.commutes⟩
    rcases p3_galois_val_finite (V₁.comap F.val.toRingHom)
      (fun n hn => by have h := hchar n hn; change F.val (n : F)⁻¹ ∈ V₁; simpa using h)
      (V₁.comap EF.val.toRingHom) (V₂.comap σ₁) (by ext; rfl)
      (ValuationSubring.ext_iff.mpr fun y => by
        change σ₁ (algebraMap F EF y) ∈ V₂ ↔ _; rw [hσ₁]
        exact ValuationSubring.ext_iff.mp M.align y) with ⟨τ, hτ⟩
    let EK := EF.restrictScalars K
    let σ₂ : EK →ₐ[K] L :=
      { toFun := fun z => σ₁ (τ ⟨z.1, z.2⟩)
        map_one' := by change σ₁ (τ 1) = 1; simp
        map_zero' := by change σ₁ (τ 0) = 0; simp
        map_mul' := fun a b => by change σ₁ (τ ((⟨a.1, a.2⟩ : EF) * ⟨b.1, b.2⟩)) = _; simp
        map_add' := fun a b => by change σ₁ (τ ((⟨a.1, a.2⟩ : EF) + ⟨b.1, b.2⟩)) = _; simp
        commutes' := fun k => by
          change σ₁ (τ (algebraMap F EF (algebraMap K F k))) = _
          rw [τ.commutes, hσ₁]; exact M.hom.commutes k }
    have hle : M ≤ ⟨EK, σ₂, ValuationSubring.ext_iff.mpr fun z =>
        ValuationSubring.ext_iff.mp hτ ⟨z.1, z.2⟩⟩ := ⟨fun y hy => (algebraMap F EF ⟨y, hy⟩).2,
      fun y => by change σ₁ (τ (algebraMap F EF y)) = _; rw [τ.commutes, hσ₁]⟩
    exact (hMmax.le_of_ge trivial hle).1 (show x ∈ EF from IntermediateField.subset_adjoin F _
      ((Polynomial.mem_rootSet_of_ne hP0).mpr (minpoly.aeval F x)))
  let fL : L →ₐ[K] L := M.hom.comp
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq htop.symm)).toAlgHom
  refine ⟨AlgEquiv.ofBijective fL ⟨fL.injective, fun y => ?_⟩,
    ValuationSubring.ext_iff.mpr fun x =>
    ValuationSubring.ext_iff.mp M.align ⟨x, htop.symm ▸ IntermediateField.mem_top⟩⟩
  let _ := Classical.decEq L; let P := minpoly K y
  have hP0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := K) y)
  let S := (P.aroots L).toFinset
  have he : S.image fL = S := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr
    fun z hz => by rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hz ⊢
                   exact ⟨hP0, by rw [Polynomial.aeval_algHom_apply, hz.2, map_zero]⟩)
    (Finset.card_image_of_injective S fL.injective).ge
  have hyS : y ∈ S.image fL := by
    rw [he]; exact Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hP0, minpoly.aeval K y⟩)
  rcases Finset.mem_image.mp hyS with ⟨x, _, e⟩; exact ⟨x, e⟩

private lemma p3_exists_nsmul_val_base {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (v : L → Γ)
    (hvm : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y) (hv1 : v 1 = 0)
    (hvn : ∀ x, x ≠ 0 → v (-x) = v x)
    (hva : ∀ x y, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (v x) (v y) ≤ v (x + y))
    {x : L} (hx0 : x ≠ 0) (halg : IsAlgebraic K x) :
    ∃ (m : ℕ) (c : K), 0 < m ∧ c ≠ 0 ∧ m • v x = v (algebraMap K L c) := by
  let _ := Classical.decEq K
  have hvp : ∀ n : ℕ, v (x ^ n) = n • v x := fun n => by
    induction n with
    | zero => simp [hv1]
    | succ k ih => rw [pow_succ, hvm _ _ (pow_ne_zero k hx0) hx0, ih, succ_nsmul]
  have hvu : ∀ (s : Finset ℕ) (f : ℕ → L), (∀ i ∈ s, f i ≠ 0) → ∀ γ, (∀ i ∈ s, γ < v (f i)) →
      ∑ i ∈ s, f i = 0 ∨ γ < v (∑ i ∈ s, f i) := fun s f =>
    Finset.induction_on s (fun _ _ _ => Or.inl rfl) fun a s has ih hf γ hγ => by
      rw [Finset.sum_insert has]
      have ha0 := hf a (Finset.mem_insert_self a s); have hla := hγ a (Finset.mem_insert_self a s)
      rcases ih (fun i h => hf i (Finset.mem_insert_of_mem h)) γ
        (fun i h => hγ i (Finset.mem_insert_of_mem h)) with h0 | hl
      · rw [h0, add_zero]; exact Or.inr hla
      · by_cases hsz : ∑ i ∈ s, f i = 0; · rw [hsz, add_zero]; exact Or.inr hla
        exact (em _).imp_right fun h => (lt_min hla hl).trans_le (hva _ _ ha0 hsz h)
  rcases halg with ⟨P, hP0, hPe⟩
  let tm (i : ℕ) : L := algebraMap K L (P.coeff i) * x ^ i
  let I := (Finset.range (P.natDegree + 1)).filter fun i => P.coeff i ≠ 0
  have hnz : ∀ i ∈ I, tm i ≠ 0 := fun i hi =>
    mul_ne_zero ((map_ne_zero _).mpr (Finset.mem_filter.mp hi).2) (pow_ne_zero i hx0)
  have hs0 : ∑ i ∈ I, tm i = 0 := by
    rw [← hPe, Finset.sum_filter, Polynomial.aeval_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases h : P.coeff i = 0 <;> simp [tm, Algebra.smul_def, h]
  rcases Finset.exists_min_image I (v ∘ tm) ⟨P.natDegree, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), Polynomial.leadingCoeff_ne_zero.mpr hP0⟩⟩
    with ⟨i₀, hi₀, hmin⟩
  have hr : ∑ j ∈ I.erase i₀, tm j = -tm i₀ :=
    eq_neg_of_add_eq_zero_right (Finset.add_sum_erase I tm hi₀ ▸ hs0)
  have ⟨j, hj, heq⟩ : ∃ j ∈ I.erase i₀, v (tm i₀) = v (tm j) := Classical.byContradiction fun h =>
    (hvu (I.erase i₀) tm (fun j hj => hnz j (Finset.mem_of_mem_erase hj)) (v (tm i₀)) fun j hj =>
      lt_of_le_of_ne (hmin j (Finset.mem_of_mem_erase hj)) fun e => h ⟨j, hj, e⟩).elim
      (fun e => neg_ne_zero.mpr (hnz i₀ hi₀) (hr.symm.trans e))
      fun hl => lt_irrefl _ (by rwa [hr, hvn _ (hnz i₀ hi₀)] at hl)
  have htv : ∀ {k}, P.coeff k ≠ 0 → v (tm k) = v (algebraMap K L (P.coeff k)) + k • v x :=
    fun hk => by rw [hvm _ _ ((map_ne_zero _).mpr hk) (pow_ne_zero _ hx0), hvp]
  have hci := (Finset.mem_filter.mp hi₀).2; have hcj := (Finset.mem_filter.mp
    (Finset.mem_of_mem_erase hj)).2
  rw [htv (k := i₀) hci, htv (k := j) hcj] at heq
  have fin : ∀ {a b : ℕ}, a < b → P.coeff a ≠ 0 → P.coeff b ≠ 0 →
      v (algebraMap K L (P.coeff a)) + a • v x = v (algebraMap K L (P.coeff b)) + b • v x →
      ∃ (m : ℕ) (c : K), 0 < m ∧ c ≠ 0 ∧ m • v x = v (algebraMap K L c) :=
    fun {a b} hab ha hb he => ⟨b - a, P.coeff a * (P.coeff b)⁻¹, Nat.sub_pos_of_lt hab,
      mul_ne_zero ha (inv_ne_zero hb), by
      have hbi : v (algebraMap K L (P.coeff b)⁻¹) = -v (algebraMap K L (P.coeff b)) :=
        eq_neg_of_add_eq_zero_left (by
          rw [← hvm _ _ (by simp [hb]) (by simp [hb]), ← map_mul, inv_mul_cancel₀ hb, map_one, hv1])
      rw [map_mul, hvm _ _ (by simp [ha]) (by simp [hb]), hbi]
      rw [show b • v x = a • v x + (b - a) • v x by rw [← add_nsmul, Nat.add_sub_of_le hab.le] ]
        at he
      have h1 : (b - a) • v x + v (algebraMap K L (P.coeff b)) =
          v (algebraMap K L (P.coeff a)) :=
        add_left_cancel (a := a • v x) (by
          calc a • v x + ((b - a) • v x + v (algebraMap K L (P.coeff b)))
              = v (algebraMap K L (P.coeff b)) + (a • v x + (b - a) • v x) := by abel
            _ = a • v x + v (algebraMap K L (P.coeff a)) := by rw [← he]; abel)
      rw [← h1]; abel⟩
  exact (lt_or_gt_of_ne (Finset.mem_erase.mp hj).1).elim
    (fun h => fin h hcj hci heq.symm) (fun h => fin h hci hcj heq)

/-- Relational extension of the ring language by valuation divisibility (`false`) and
positive-valuation convex-spine dominance (`true`). -/
def spineExtLang : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Bool
    | _ => Empty

/-- First-order language `L_ring.sum spineExtLang` of convex-spine preordered valued fields. -/
abbrev spineLang : FirstOrder.Language.{0, 0} := FirstOrder.Language.ring.sum spineExtLang

/-- Numeral term `(n : N) * 1` in `spineLang`. -/
def spineNatTerm {α : Type*} : ℕ → spineLang.Term α
  | 0 => Term.func (Sum.inl Ring.zeroFunc) Fin.elim0
  | n + 1 => Functions.apply₂ (Sum.inl Ring.addFunc) (spineNatTerm n)
      (Term.func (Sum.inl Ring.oneFunc) Fin.elim0)

/-- Atomic valuation-divisibility bounded formula `vdiv(t1, t2)` in `spineLang`. -/
def spineVdivFml {n : ℕ} (t₁ t₂ : spineLang.Term (Empty ⊕ Fin n)) :
    spineLang.BoundedFormula Empty n :=
  Relations.boundedFormula₂ (Sum.inr (false : spineExtLang.Relations 2)) t₁ t₂

/-- Strict valuation inequality bounded formula `vdiv(t1, t2) /\ ~vdiv(t2, t1)` in `spineLang`. -/
def spineVltFml {n : ℕ} (t₁ t₂ : spineLang.Term (Empty ⊕ Fin n)) :
    spineLang.BoundedFormula Empty n := spineVdivFml t₁ t₂ ⊓ (spineVdivFml t₂ t₁).not

/-- Atomic positive-valuation convex-spine dominance formula `cdom(t1, t2)` in `spineLang`. -/
def spineCdomFml {n : ℕ} (t₁ t₂ : spineLang.Term (Empty ⊕ Fin n)) :
    spineLang.BoundedFormula Empty n :=
  Relations.boundedFormula₂ (Sum.inr (true : spineExtLang.Relations 2)) t₁ t₂

/-- Bounded formula asserting that `t` is nonzero of strictly positive finite valuation. -/
def spinePosValFml {n : ℕ} (t : spineLang.Term (Empty ⊕ Fin n)) :
    spineLang.BoundedFormula Empty n :=
  (t.bdEqual (Term.func (Sum.inl Ring.zeroFunc) Fin.elim0)).not ⊓
    spineVltFml (Term.func (Sum.inl Ring.oneFunc) Fin.elim0) t

/-- Finite core of valuation and DLO-without-endpoints convex-spine sentences in `spineLang`. -/
def spineCoreAxioms : spineLang.Theory :=
  let z0 {n} : spineLang.Term (Empty ⊕ Fin n) := Term.func (Sum.inl Ring.zeroFunc) Fin.elim0
  let o1 {n} : spineLang.Term (Empty ⊕ Fin n) := Term.func (Sum.inl Ring.oneFunc) Fin.elim0
  let ad {n} : spineLang.Term (Empty ⊕ Fin n) → _ → _ := Functions.apply₂ (Sum.inl Ring.addFunc)
  let ml {n} : spineLang.Term (Empty ⊕ Fin n) → _ → _ := Functions.apply₂ (Sum.inl Ring.mulFunc)
  let ng {n} : spineLang.Term (Empty ⊕ Fin n) → _ := Functions.apply₁ (Sum.inl Ring.negFunc)
  let v (n : ℕ) (i : Fin n) : spineLang.Term (Empty ⊕ Fin n) := Term.var (Sum.inr i)
  { (spineVdivFml (v 2 0) (v 2 1) ⊔ spineVdivFml (v 2 1) (v 2 0)).alls,
    ((spineVdivFml (v 3 0) (v 3 1)).imp
      ((spineVdivFml (v 3 1) (v 3 2)).imp (spineVdivFml (v 3 0) (v 3 2)))).alls,
    (spineVdivFml (v 1 0) z0).alls, (spineVdivFml z0 o1).not,
    ((spineVdivFml (v 3 0) (v 3 1)).imp
      (spineVdivFml (ml (v 3 0) (v 3 2)) (ml (v 3 1) (v 3 2)))).alls,
    (((v 3 0).bdEqual z0).not.imp
      ((spineVdivFml (ml (v 3 0) (v 3 1)) (ml (v 3 0) (v 3 2))).imp
        (spineVdivFml (v 3 1) (v 3 2)))).alls,
    ((spineVdivFml (v 3 0) (v 3 1)).imp
      ((spineVdivFml (v 3 0) (v 3 2)).imp (spineVdivFml (v 3 0) (ad (v 3 1) (v 3 2))))).alls,
    spineVdivFml o1 (ng o1), (spinePosValFml (v 1 0)).ex,
    ((spineCdomFml (v 2 0) (v 2 1)).imp (spinePosValFml (v 2 0) ⊓ spinePosValFml (v 2 1))).alls,
    ((spinePosValFml (v 2 0)).imp ((spinePosValFml (v 2 1)).imp
      (spineCdomFml (v 2 0) (v 2 1) ⊔ spineCdomFml (v 2 1) (v 2 0)))).alls,
    ((spineCdomFml (v 3 0) (v 3 1)).imp
      ((spineCdomFml (v 3 1) (v 3 2)).imp (spineCdomFml (v 3 0) (v 3 2)))).alls,
    ((spinePosValFml (v 2 0)).imp (((v 2 1).bdEqual z0).not.imp
      ((spineVdivFml (v 2 0) (v 2 1)).imp (spineCdomFml (v 2 0) (v 2 1))))).alls,
    ((spineCdomFml (v 3 0) (v 3 2)).imp
      ((spineCdomFml (v 3 1) (v 3 2)).imp (spineCdomFml (ml (v 3 0) (v 3 1)) (v 3 2)))).alls,
    ((spinePosValFml (v 1 0)).imp
      (spinePosValFml (v 2 1) ⊓ (spineCdomFml (v 2 0) (v 2 1)).not).ex).alls,
    ((spinePosValFml (v 1 0)).imp
      (spinePosValFml (v 2 1) ⊓ (spineCdomFml (v 2 1) (v 2 0)).not).ex).alls,
    ((spinePosValFml (v 2 0)).imp ((spinePosValFml (v 2 1)).imp
      ((spineCdomFml (v 2 1) (v 2 0)).not.imp (spinePosValFml (v 3 2) ⊓
        (spineCdomFml (v 3 2) (v 3 0)).not ⊓ (spineCdomFml (v 3 1) (v 3 2)).not).ex))).alls }

/-- First-order theory `T_sp` of nontrivially valued equicharacteristic-`(0, 0)` algebraically
closed fields with a DLO-without-endpoints total convex-subgroup preorder on the value group. -/
noncomputable def spineACVFTheory : spineLang.Theory :=
  LHom.sumInl.onTheory (Theory.ACF 0) ∪ spineCoreAxioms ∪ Set.range fun n : ℕ =>
    spineVdivFml (spineNatTerm (n + 1)) (Term.func (Sum.inl Ring.oneFunc) Fin.elim0)

/-- Interpretation of valuation divisibility `vdiv(x, y)` in a `spineLang`-structure. -/
def spineVdiv {M : Type*} [spineLang.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := spineLang) (n := 2) (Sum.inr (false : spineExtLang.Relations 2)) ![x, y]

/-- Interpretation of positive convex-spine dominance `cdom(x, y)` in a `spineLang`-structure. -/
def spineCdom {M : Type*} [spineLang.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := spineLang) (n := 2) (Sum.inr (true : spineExtLang.Relations 2)) ![x, y]

/-- Predicate asserting that `x` is nonzero of strictly positive finite valuation. -/
def spineIsPosVal {M : Type*} [spineLang.Structure M] [Field M] (x : M) : Prop :=
  x ≠ 0 ∧ spineVdiv 1 x ∧ ¬ spineVdiv x 1

private def p3_RingCompat (M : Type*) [spineLang.Structure M] [Field M] : Prop :=
  (∀ x : Fin 2 → M, Structure.funMap (L := spineLang) (Sum.inl Ring.addFunc) x = x 0 + x 1) ∧
  (∀ x : Fin 2 → M, Structure.funMap (L := spineLang) (Sum.inl Ring.mulFunc) x = x 0 * x 1) ∧
  (∀ x : Fin 1 → M, Structure.funMap (L := spineLang) (Sum.inl Ring.negFunc) x = -x 0) ∧
  (∀ x : Fin 0 → M, Structure.funMap (L := spineLang) (Sum.inl Ring.zeroFunc) x = 0) ∧
  (∀ x : Fin 0 → M, Structure.funMap (L := spineLang) (Sum.inl Ring.oneFunc) x = 1)

private lemma p3_field_of_model (M : Type*) [spineLang.Structure M] (hM : spineACVFTheory.Model M) :
    ∃ hF : Field M, @p3_RingCompat M _ hF ∧ @CharZero M hF.toAddMonoidWithOne ∧
      @IsAlgClosed M hF := by
  let _ : Language.ring.Structure M := (LHom.sumInl : Language.ring →ᴸ spineLang).reduct M
  have ha : (Theory.ACF 0).Model M :=
    (LHom.onTheory_model _ _).mp (hM.mono (Set.subset_union_of_subset_left Set.subset_union_left _))
  have _ : Theory.field.Model M := Field.modelField_of_modelACF 0 M
  let hF : Field M := Field.fieldOfModelACF 0 M
  let cr : Ring.CompatibleRing M := Field.compatibleRingOfModelField M
  have cp := @Field.charP_of_model_fieldOfChar 0 M hF cr (ha.mono Set.subset_union_left)
  exact ⟨hF, ⟨cr.funMap_add, cr.funMap_mul, cr.funMap_neg, cr.funMap_zero, cr.funMap_one⟩,
    @CharP.charP_to_charZero M _ cp, @Field.isAlgClosed_of_model_ACF 0 M hF cr ha⟩

private structure p3_SpineAx (M : Type*) [spineLang.Structure M] [Field M] : Prop where
  compat : p3_RingCompat M
  charZero : CharZero M
  algClosed : IsAlgClosed M
  vdiv_total : ∀ x y : M, spineVdiv x y ∨ spineVdiv y x
  vdiv_trans : ∀ {x y z : M}, spineVdiv x y → spineVdiv y z → spineVdiv x z
  vdiv_zero : ∀ x : M, spineVdiv x 0
  not_zero_vdiv_one : ¬ spineVdiv (0 : M) 1
  vdiv_mul_r : ∀ {x y : M}, spineVdiv x y → ∀ z : M, spineVdiv (x * z) (y * z)
  vdiv_cancel : ∀ {x y z : M}, x ≠ 0 → spineVdiv (x * y) (x * z) → spineVdiv y z
  vdiv_add : ∀ {z x y : M}, spineVdiv z x → spineVdiv z y → spineVdiv z (x + y)
  vdiv_neg_one : spineVdiv (1 : M) (-1)
  vdiv_nat_succ : ∀ n : ℕ, spineVdiv ((n + 1 : ℕ) : M) 1
  exists_pos : ∃ x : M, spineIsPosVal x
  cdom_dom : ∀ {x y : M}, spineCdom x y → spineIsPosVal x ∧ spineIsPosVal y
  cdom_total : ∀ {x y : M}, spineIsPosVal x → spineIsPosVal y → spineCdom x y ∨ spineCdom y x
  cdom_trans : ∀ {x y z : M}, spineCdom x y → spineCdom y z → spineCdom x z
  cdom_of_vdiv : ∀ {x y : M}, spineIsPosVal x → y ≠ 0 → spineVdiv x y → spineCdom x y
  cdom_mul : ∀ {x y z : M}, spineCdom x z → spineCdom y z → spineCdom (x * y) z
  cdom_no_min : ∀ {x : M}, spineIsPosVal x → ∃ y : M, spineIsPosVal y ∧ ¬ spineCdom x y
  cdom_no_max : ∀ {x : M}, spineIsPosVal x → ∃ y : M, spineIsPosVal y ∧ ¬ spineCdom y x
  cdom_dense : ∀ {x y : M}, spineIsPosVal x → spineIsPosVal y → ¬ spineCdom y x →
    ∃ z : M, spineIsPosVal z ∧ ¬ spineCdom z x ∧ ¬ spineCdom y z

private lemma p3_zeroTerm_realize {M : Type*} [spineLang.Structure M] [Field M]
    (hc : p3_RingCompat M) {α : Type*} (v : α → M) :
    (Term.func (L := spineLang) (Sum.inl Ring.zeroFunc) Fin.elim0).realize v = 0 := hc.2.2.2.1 _

private lemma p3_oneTerm_realize {M : Type*} [spineLang.Structure M] [Field M]
    (hc : p3_RingCompat M) {α : Type*} (v : α → M) :
    (Term.func (L := spineLang) (Sum.inl Ring.oneFunc) Fin.elim0).realize v = 1 := hc.2.2.2.2 _

private lemma p3_natR {M : Type*} [spineLang.Structure M] [Field M] (hc : p3_RingCompat M)
    {α : Type*} (v : α → M) : ∀ n : ℕ, (spineNatTerm n).realize v = (n : M)
  | 0 => (hc.2.2.2.1 _).trans Nat.cast_zero.symm
  | n + 1 => by
    change Structure.funMap (L := spineLang) (Sum.inl Ring.addFunc) _ = _
    rw [hc.1, Nat.cast_succ]; dsimp; rw [p3_natR hc v n, p3_oneTerm_realize hc]

private lemma p3_fmlR {M : Type*} [spineLang.Structure M] [Field M] (hc : p3_RingCompat M) :
    (∀ {n} (a b : spineLang.Term (Empty ⊕ Fin n)) (xs : Fin n → M),
      (spineVdivFml a b).Realize default xs ↔
        spineVdiv (a.realize (Sum.elim default xs)) (b.realize (Sum.elim default xs))) ∧
    (∀ {n} (a b : spineLang.Term (Empty ⊕ Fin n)) (xs : Fin n → M),
      (spineCdomFml a b).Realize default xs ↔
        spineCdom (a.realize (Sum.elim default xs)) (b.realize (Sum.elim default xs))) ∧
    (∀ {n} (t : spineLang.Term (Empty ⊕ Fin n)) (xs : Fin n → M),
      (spinePosValFml t).Realize default xs ↔ spineIsPosVal (t.realize (Sum.elim default xs))) := by
  have rl (r : Bool) {n} (a b : spineLang.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
      (Relations.boundedFormula₂ (L := spineLang) (Sum.inr r) a b).Realize default xs ↔
        Structure.RelMap (L := spineLang) (n := 2) (Sum.inr r)
          ![a.realize (Sum.elim default xs), b.realize (Sum.elim default xs)] :=
    iff_of_eq (congr_arg (Structure.RelMap (L := spineLang) (n := 2) (Sum.inr r))
      (funext fun i => by fin_cases i <;> rfl))
  exact ⟨rl false, rl true, fun t xs => by simp [spinePosValFml, spineVltFml, spineVdivFml,
    rl false, spineIsPosVal, spineVdiv, p3_zeroTerm_realize hc, p3_oneTerm_realize hc]⟩

private lemma p3_spineAx_of_model {M : Type*} [spineLang.Structure M] [Field M]
    (hc : p3_RingCompat M) (hM : spineACVFTheory.Model M) : p3_SpineAx M := by
  let rs : Language.ring.Structure M := (LHom.sumInl : Language.ring →ᴸ spineLang).reduct M
  let cr : Ring.CompatibleRing M :=
    { toStructure := rs
      funMap_add := hc.1
      funMap_mul := hc.2.1
      funMap_neg := hc.2.2.1
      funMap_zero := hc.2.2.2.1
      funMap_one := hc.2.2.2.2 }
  have ha : (Theory.ACF 0).Model M :=
    (LHom.onTheory_model _ _).mp (hM.mono (Set.subset_union_of_subset_left Set.subset_union_left _))
  rcases p3_fmlR hc with ⟨hrV, hrC, hrP⟩
  have hrm : ∀ {k} (a b : spineLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M),
      (Functions.apply₂ (L := spineLang) (Sum.inl Ring.mulFunc) a b).realize
        (Sum.elim default xs) = a.realize (Sum.elim default xs) *
        b.realize (Sum.elim default xs) := fun _ _ _ => hc.2.1 _
  have hra : ∀ {k} (a b : spineLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M),
      (Functions.apply₂ (L := spineLang) (Sum.inl Ring.addFunc) a b).realize
        (Sum.elim default xs) = a.realize (Sum.elim default xs) +
        b.realize (Sum.elim default xs) := fun _ _ _ => hc.1 _
  have hrn : ∀ {k} (a : spineLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M),
      (Functions.apply₁ (L := spineLang) (Sum.inl Ring.negFunc) a).realize
        (Sum.elim default xs) = -a.realize (Sum.elim default xs) := fun _ _ => hc.2.2.1 _
  have m : ∀ {φ : spineLang.Sentence}, φ ∈ spineCoreAxioms → φ.Realize M := fun h =>
    hM.realize_of_mem _ (Or.inl (Or.inr h))
  have nx : ∀ {a : spineLang.Sentence} {S}, (∀ {φ : spineLang.Sentence}, φ ∈ insert a S →
      φ.Realize M) → a.Realize M ∧ ∀ {φ : spineLang.Sentence}, φ ∈ S → φ.Realize M := fun f =>
    ⟨f (Set.mem_insert _ _), fun h => f (Set.mem_insert_of_mem _ h)⟩
  rcases nx m with ⟨a1, r⟩; rcases nx r with ⟨a2, r⟩; rcases nx r with ⟨a3, r⟩
  rcases nx r with ⟨a4, r⟩; rcases nx r with ⟨a5, r⟩; rcases nx r with ⟨a6, r⟩
  rcases nx r with ⟨a7, r⟩; rcases nx r with ⟨a8, r⟩; rcases nx r with ⟨a9, r⟩
  rcases nx r with ⟨a10, r⟩; rcases nx r with ⟨a11, r⟩; rcases nx r with ⟨a12, r⟩
  rcases nx r with ⟨a13, r⟩; rcases nx r with ⟨a14, r⟩; rcases nx r with ⟨a15, r⟩
  rcases nx r with ⟨a16, r⟩; have a17 := r (Set.mem_singleton _)
  dsimp only [Sentence.Realize] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  simp only [BoundedFormula.realize_alls] at a1 a2 a3 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17
  dsimp only [Formula.Realize] at a4 a8 a9
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    hrP, hrV, hrC, hrm, hra, hrn, Term.realize_var, Sum.elim_inr, p3_zeroTerm_realize hc,
    p3_oneTerm_realize hc] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  exact ⟨hc, @CharP.charP_to_charZero M _
      (@Field.charP_of_model_fieldOfChar 0 M _ cr (ha.mono Set.subset_union_left)),
    @Field.isAlgClosed_of_model_ACF 0 M _ cr ha,
    fun x y => a1 ![x, y], fun {x y z} => a2 ![x, y, z], fun x => a3 ![x], a4,
    fun {x y} h z => a5 ![x, y, z] h, fun {x y z} => a6 ![x, y, z], fun {z x y} => a7 ![z, x, y],
    a8, fun n => by simpa [Sentence.Realize, Formula.Realize, hrV, p3_natR hc,
      p3_oneTerm_realize hc] using hM.realize_of_mem _ (Or.inr ⟨n, rfl⟩),
    a9, fun {x y} => a10 ![x, y], fun {x y} => a11 ![x, y], fun {x y z} => a12 ![x, y, z],
    fun {x y} => a13 ![x, y], fun {x y z} => a14 ![x, y, z],
    fun {x} hx => by simpa using a15 ![x] hx, fun {x} hx => by simpa using a16 ![x] hx,
    fun {x y} hx hy hn => by rcases a17 ![x, y] hx hy hn with ⟨z, ⟨u, w⟩, q⟩; exact ⟨z, u, w, q⟩⟩

private lemma p3_model_of_spineAx {M : Type*} [spineLang.Structure M] [Field M]
    (A : p3_SpineAx M) : spineACVFTheory.Model M := by
  have hc := A.compat; have _ := A.charZero; have _ := CharP.ofCharZero M; have _ := A.algClosed
  let rs : Language.ring.Structure M := (LHom.sumInl : Language.ring →ᴸ spineLang).reduct M
  let _ : Ring.CompatibleRing M :=
    { toStructure := rs
      funMap_add := hc.1
      funMap_mul := hc.2.1
      funMap_neg := hc.2.2.1
      funMap_zero := hc.2.2.2.1
      funMap_one := hc.2.2.2.2 }
  have _ : (Theory.fieldOfChar 0).Model M := @Field.model_fieldOfChar_of_charP 0 M _ _ _
  have hACF : (LHom.sumInl.onTheory (Theory.ACF 0)).Model M :=
    (LHom.onTheory_model (LHom.sumInl : Language.ring →ᴸ spineLang) _).mpr
      (Theory.model_union_iff.mpr ⟨inferInstance, ⟨by
        rintro _ ⟨n, hn : 0 < n, rfl⟩; rw [Field.realize_genericMonicPolyHasRoot]
        rintro ⟨p, hp, rfl⟩; exact IsAlgClosed.exists_root p (by
          rw [p.degree_eq_natDegree hp.ne_zero]; exact Nat.cast_ne_zero.mpr hn.ne')⟩⟩)
  rcases p3_fmlR hc with ⟨hrV, hrC, hrP⟩
  have hrm : ∀ {k} (a b : spineLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M),
      (Functions.apply₂ (L := spineLang) (Sum.inl Ring.mulFunc) a b).realize
        (Sum.elim default xs) = a.realize (Sum.elim default xs) *
        b.realize (Sum.elim default xs) := fun _ _ _ => hc.2.1 _
  have hra : ∀ {k} (a b : spineLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M),
      (Functions.apply₂ (L := spineLang) (Sum.inl Ring.addFunc) a b).realize
        (Sum.elim default xs) = a.realize (Sum.elim default xs) +
        b.realize (Sum.elim default xs) := fun _ _ _ => hc.1 _
  have hrn : ∀ {k} (a : spineLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M),
      (Functions.apply₁ (L := spineLang) (Sum.inl Ring.negFunc) a).realize
        (Sum.elim default xs) = -a.realize (Sum.elim default xs) := fun _ _ => hc.2.2.1 _
  refine ⟨fun φ hφ => ?_⟩; rcases hφ with (h1 | h2) | ⟨n, rfl⟩
  · exact hACF.realize_of_mem _ h1
  · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | h2
    · exact BoundedFormula.realize_alls.mpr fun _ =>
        BoundedFormula.realize_sup.mpr (by rw [hrV, hrV]; exact A.vdiv_total _ _)
    · exact BoundedFormula.realize_alls.mpr fun _ a b => by
        rw [hrV] at a b ⊢; exact A.vdiv_trans a b
    · exact BoundedFormula.realize_alls.mpr fun _ => by
        rw [hrV, p3_zeroTerm_realize hc]; exact A.vdiv_zero _
    · change ¬ _; rw [hrV, p3_zeroTerm_realize hc, p3_oneTerm_realize hc]
      exact A.not_zero_vdiv_one
    · exact BoundedFormula.realize_alls.mpr fun _ h => by
        rw [hrV] at h ⊢; rw [hrm, hrm]; exact A.vdiv_mul_r h _
    · exact BoundedFormula.realize_alls.mpr fun _ hx h => by
        rw [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
          p3_zeroTerm_realize hc] at hx
        rw [hrV, hrm, hrm] at h; rw [hrV]; exact A.vdiv_cancel hx h
    · exact BoundedFormula.realize_alls.mpr fun _ a b => by
        rw [hrV] at a b ⊢; rw [hra]; exact A.vdiv_add a b
    · change (spineVdivFml _ _).Realize _ _; rw [hrV, hrn, p3_oneTerm_realize hc]
      exact A.vdiv_neg_one
    · exact let ⟨x, hx⟩ := A.exists_pos; BoundedFormula.realize_ex.mpr ⟨x, (hrP _ _).mpr hx⟩
    · exact BoundedFormula.realize_alls.mpr fun _ h =>
        BoundedFormula.realize_inf.mpr (by rw [hrC] at h; rw [hrP, hrP]; exact A.cdom_dom h)
    · exact BoundedFormula.realize_alls.mpr fun _ a b => BoundedFormula.realize_sup.mpr
        (by rw [hrP] at a b; rw [hrC, hrC]; exact A.cdom_total a b)
    · exact BoundedFormula.realize_alls.mpr fun _ a b => by
        rw [hrC] at a b ⊢; exact A.cdom_trans a b
    · exact BoundedFormula.realize_alls.mpr fun _ a b c => by
        rw [hrP] at a; rw [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
          p3_zeroTerm_realize hc] at b; rw [hrV] at c; rw [hrC]; exact A.cdom_of_vdiv a b c
    · exact BoundedFormula.realize_alls.mpr fun _ a b => by
        rw [hrC] at a b ⊢; rw [hrm]; exact A.cdom_mul a b
    · exact BoundedFormula.realize_alls.mpr fun _ h => by
        rcases A.cdom_no_min ((hrP _ _).mp h) with ⟨y, a, b⟩
        exact BoundedFormula.realize_ex.mpr ⟨y, BoundedFormula.realize_inf.mpr
          ⟨(hrP _ _).mpr a, mt (hrC _ _ _).mp b⟩⟩
    · exact BoundedFormula.realize_alls.mpr fun _ h => by
        rcases A.cdom_no_max ((hrP _ _).mp h) with ⟨y, a, b⟩
        exact BoundedFormula.realize_ex.mpr ⟨y, BoundedFormula.realize_inf.mpr
          ⟨(hrP _ _).mpr a, mt (hrC _ _ _).mp b⟩⟩
    · rw [Set.mem_singleton_iff.mp h2]; exact BoundedFormula.realize_alls.mpr fun _ a b c => by
        rcases A.cdom_dense ((hrP _ _).mp a) ((hrP _ _).mp b) (mt (hrC _ _ _).mpr c) with
          ⟨z, u, w, q⟩
        exact BoundedFormula.realize_ex.mpr ⟨z, BoundedFormula.realize_inf.mpr
          ⟨BoundedFormula.realize_inf.mpr ⟨(hrP _ _).mpr u, mt (hrC _ _ _).mp w⟩,
            mt (hrC _ _ _).mp q⟩⟩
  · simpa [Sentence.Realize, Formula.Realize, hrV, p3_natR hc, p3_oneTerm_realize hc] using
      A.vdiv_nat_succ n

section
variable {M : Type*} [spineLang.Structure M] [Field M]

private lemma p3_vdiv_refl (A : p3_SpineAx M) (x : M) : spineVdiv x x :=
  (A.vdiv_total x x).elim id id
private lemma p3_vdiv_neg (A : p3_SpineAx M) (x : M) : spineVdiv x (-x) ∧ spineVdiv (-x) x :=
  ⟨by simpa using A.vdiv_mul_r A.vdiv_neg_one x, by simpa using A.vdiv_mul_r A.vdiv_neg_one (-x)⟩
private lemma p3_vdiv_inv_iff (A : p3_SpineAx M) {x : M} (hx : x ≠ 0) :
    spineVdiv 1 x⁻¹ ↔ spineVdiv x 1 :=
  ⟨fun h => by simpa [inv_mul_cancel₀ hx] using A.vdiv_mul_r h x,
   fun h => by simpa [mul_inv_cancel₀ hx] using A.vdiv_mul_r h x⁻¹⟩
private lemma p3_not_zero_vdiv (A : p3_SpineAx M) {x : M} (hx : x ≠ 0) : ¬ spineVdiv 0 x :=
  fun h => A.not_zero_vdiv_one (by simpa [mul_inv_cancel₀ hx] using A.vdiv_mul_r h x⁻¹)
private lemma p3_vdiv_mul2 (A : p3_SpineAx M) {a b c d : M} (h1 : spineVdiv a b)
    (h2 : spineVdiv c d) : spineVdiv (a * c) (b * d) :=
  A.vdiv_trans (A.vdiv_mul_r h1 c) (by simpa [mul_comm] using A.vdiv_mul_r h2 b)

private def p3_valSubring (A : p3_SpineAx M) : ValuationSubring M where
  carrier := {x | spineVdiv 1 x}
  mul_mem' ha hb := by simpa using p3_vdiv_mul2 A ha hb
  one_mem' := p3_vdiv_refl A 1
  add_mem' := A.vdiv_add
  zero_mem' := A.vdiv_zero 1
  neg_mem' ha := A.vdiv_trans ha (p3_vdiv_neg A _).1
  mem_or_inv_mem' x := by
    by_cases hx : x = 0; · exact Or.inl (hx ▸ A.vdiv_zero 1)
    exact (A.vdiv_total 1 x).imp_right (p3_vdiv_inv_iff A hx).mpr

private abbrev p3_VGrp (A : p3_SpineAx M) : Type _ :=
  Additive (OrderDual (p3_valSubring A).ValueGroupˣ)

private noncomputable def p3_val (A : p3_SpineAx M) (x : M) : p3_VGrp A :=
  @dite _ (x = 0) (Classical.propDecidable _) (fun _ => 0) fun hx =>
    Additive.ofMul (OrderDual.toDual
      (Units.mk0 ((p3_valSubring A).valuation x)
        (((p3_valSubring A).valuation.ne_zero_iff).mpr hx)))

private lemma p3_val_le_iff (A : p3_SpineAx M) {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) :
    p3_val A x ≤ p3_val A y ↔ spineVdiv x y := by
  let v := (p3_valSubring A).valuation
  simp only [p3_val, dif_neg hx, dif_neg hy]
  change v y ≤ v x ↔ spineVdiv x y
  rw [← mul_le_mul_iff_left₀ ((v.pos_iff).mpr (inv_ne_zero hx)), ← v.map_mul, ← v.map_mul,
    mul_inv_cancel₀ hx, v.map_one, ValuationSubring.valuation_le_one_iff]
  exact ⟨fun h => by have c := A.vdiv_mul_r h x; rwa [one_mul, inv_mul_cancel_right₀ hx] at c,
    fun h => by have c := A.vdiv_mul_r h x⁻¹; rwa [mul_inv_cancel₀ hx] at c⟩

private lemma p3_val_one (A : p3_SpineAx M) : p3_val A 1 = 0 := by
  simp only [p3_val, dif_neg (one_ne_zero (α := M))]; exact congr_arg
    (Additive.ofMul ∘ OrderDual.toDual) (Units.ext (map_one _))

private lemma p3_val_mul (A : p3_SpineAx M) {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) :
    p3_val A (x * y) = p3_val A x + p3_val A y := by
  simp only [p3_val, dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy), ← ofMul_mul,
    ← toDual_mul]; exact congr_arg (Additive.ofMul ∘ OrderDual.toDual) (Units.ext (map_mul _ x y))

private lemma p3_val_inv (A : p3_SpineAx M) {x : M} (hx : x ≠ 0) : p3_val A x⁻¹ = -p3_val A x :=
  eq_neg_of_add_eq_zero_left
    (by rw [← p3_val_mul A (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, p3_val_one])

private lemma p3_val_neg (A : p3_SpineAx M) (x : M) : p3_val A (-x) = p3_val A x := by
  by_cases hx : x = 0; · simp [hx]
  exact le_antisymm ((p3_val_le_iff A (neg_ne_zero.mpr hx) hx).mpr (p3_vdiv_neg A x).2)
    ((p3_val_le_iff A hx (neg_ne_zero.mpr hx)).mpr (p3_vdiv_neg A x).1)

private lemma p3_val_add (A : p3_SpineAx M) {x y : M} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y ≠ 0) : min (p3_val A x) (p3_val A y) ≤ p3_val A (x + y) :=
  (A.vdiv_total x y).elim
    (fun h => by rw [min_eq_left ((p3_val_le_iff A hx hy).mpr h), p3_val_le_iff A hx hxy]
                 exact A.vdiv_add (p3_vdiv_refl A x) h)
    (fun h => by rw [min_eq_right ((p3_val_le_iff A hy hx).mpr h), p3_val_le_iff A hy hxy]
                 exact A.vdiv_add h (p3_vdiv_refl A y))

private lemma p3_val_add_lt (A : p3_SpineAx M) {x y : M} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : p3_val A x < p3_val A y) : x + y ≠ 0 ∧ p3_val A (x + y) = p3_val A x := by
  have hne : x + y ≠ 0 := fun h => lt_irrefl _ (by rwa [eq_neg_of_add_eq_zero_right h,
    p3_val_neg] at hlt)
  refine ⟨hne, le_antisymm (Classical.byContradiction fun h => ?_)
    (by simpa [min_eq_left hlt.le] using p3_val_add A hx hy hne)⟩
  have h3 := p3_val_add A hne (neg_ne_zero.mpr hy) (show x + y + -y ≠ 0 by simpa using hx)
  rw [p3_val_neg, add_neg_cancel_right] at h3; exact h3.not_gt (lt_min (not_le.mp h) hlt)

private lemma p3_val_surj (A : p3_SpineAx M) (g : p3_VGrp A) : ∃ x : M, x ≠ 0 ∧ p3_val A x = g := by
  rcases (p3_valSubring A).valuation_surjective (OrderDual.ofDual (Additive.toMul g)).1 with ⟨x, e⟩
  have hx : x ≠ 0 := fun h =>
    (OrderDual.ofDual (Additive.toMul g)).ne_zero (by simpa [h] using e.symm)
  exact ⟨x, hx, by simp only [p3_val, dif_neg hx]
                   exact congr_arg (Additive.ofMul ∘ OrderDual.toDual) (Units.ext e)⟩

private lemma p3_val_pos_iff (A : p3_SpineAx M) (x : M) :
    (x ≠ 0 ∧ 0 < p3_val A x) ↔ spineIsPosVal x := by
  by_cases hx : x = 0; · simp [hx, spineIsPosVal]
  simp only [hx, ne_eq, not_false_eq_true, true_and, spineIsPosVal, lt_iff_le_not_ge,
    ← p3_val_one A, p3_val_le_iff A one_ne_zero hx, p3_val_le_iff A hx one_ne_zero]

private lemma p3_val_nat (A : p3_SpineAx M) {n : ℕ} (hn : n ≠ 0) : p3_val A (n : M) = 0 := by
  have _ := A.charZero; have hnz : (n : M) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← p3_val_one A]; refine le_antisymm ((p3_val_le_iff A hnz one_ne_zero).mpr ?_)
    ((p3_val_le_iff A one_ne_zero hnz).mpr ?_)
  · rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩; simpa using A.vdiv_nat_succ k
  · have go : ∀ m : ℕ, m ≠ 0 → spineVdiv (1 : M) m := fun m hm => by
      induction m with
      | zero => exact (hm rfl).elim
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk; · simpa using p3_vdiv_refl A 1
        rw [Nat.cast_succ]; exact A.vdiv_add (ih hk.ne') (p3_vdiv_refl A 1)
    exact go n hn

private lemma p3_val_rat (A : p3_SpineAx M) {q : ℚ} (hq : q ≠ 0) : p3_val A (q : M) = 0 := by
  have _ := A.charZero
  have hz : ∀ {z : ℤ}, z ≠ 0 → p3_val A (z : M) = 0 := fun {z} hz => (Int.natAbs_eq z).elim
    (fun e => by rw [e, Int.cast_natCast]; exact p3_val_nat A (Int.natAbs_pos.mpr hz).ne')
    (fun e => by rw [e, Int.cast_neg, Int.cast_natCast, p3_val_neg]
                 exact p3_val_nat A (Int.natAbs_pos.mpr hz).ne')
  have hn := Rat.num_ne_zero.mpr hq; have hd := q.den_nz
  rw [← Rat.num_div_den q, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_mul_inv,
    p3_val_mul A (Int.cast_ne_zero.mpr hn) (inv_ne_zero (Nat.cast_ne_zero.mpr hd)),
    p3_val_inv A (Nat.cast_ne_zero.mpr hd), hz hn, p3_val_nat A hd, add_neg_cancel]

private lemma p3_cd_cgr (A : p3_SpineAx M) {x x' y y' : M} (hx : x ≠ 0) (hx' : x' ≠ 0)
    (hy : y ≠ 0) (hy' : y' ≠ 0) (ex : p3_val A x = p3_val A x') (ey : p3_val A y = p3_val A y')
    (h : spineCdom x y) : spineCdom x' y' :=
  A.cdom_trans (A.cdom_of_vdiv ((p3_val_pos_iff A x').mp ⟨hx', ex ▸
    ((p3_val_pos_iff A x).mpr (A.cdom_dom h).1).2⟩) hx ((p3_val_le_iff A hx' hx).mp ex.ge))
    (A.cdom_trans h (A.cdom_of_vdiv (A.cdom_dom h).2 hy' ((p3_val_le_iff A hy hy').mp ey.le)))

private noncomputable def p3_valDOAG (A : p3_SpineAx M) : ConvexPreorderedDOAG (p3_VGrp A) where
  divisible g n hn := by
    have _ := A.algClosed; rcases p3_val_surj A g with ⟨a, ha, rfl⟩
    rcases IsAlgClosed.exists_pow_nat_eq a hn with ⟨b, hbn⟩
    have hb : b ≠ 0 := fun h => ha (by rw [← hbn, h, zero_pow hn.ne'])
    have hp : ∀ m : ℕ, m • p3_val A b = p3_val A (b ^ m) := fun m => by
      induction m with
      | zero => simp [p3_val_one]
      | succ k ih => rw [succ_nsmul, ih, pow_succ, p3_val_mul A (pow_ne_zero k hb) hb]
    exact ⟨p3_val A b, (hp n).trans (congr_arg _ hbn)⟩
  cpre g h := g = 0 ∨ ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ p3_val A x = |g| ∧ p3_val A y = |h| ∧ spineCdom x y
  cpre_abs _ _ := by simp [abs_eq_zero]
  cpre_zero _ := Or.inl rfl
  not_cpre_zero g hg := by
    rintro (rfl | ⟨_, y, _, _, _, ey, hc⟩); · exact hg rfl
    rw [abs_zero] at ey
    exact lt_irrefl (0 : p3_VGrp A) (ey ▸ ((p3_val_pos_iff A y).mpr (A.cdom_dom hc).2).2)
  cpre_total g h := by
    by_cases hg : g = 0; · exact Or.inl (Or.inl hg)
    by_cases hh : h = 0; · exact Or.inr (Or.inl hh)
    rcases p3_val_surj A |g| with ⟨x, hx, ex⟩; rcases p3_val_surj A |h| with ⟨y, hy, ey⟩
    exact (A.cdom_total ((p3_val_pos_iff A x).mp ⟨hx, ex.symm ▸ abs_pos.mpr hg⟩)
      ((p3_val_pos_iff A y).mp ⟨hy, ey.symm ▸ abs_pos.mpr hh⟩)).imp
      (fun c => Or.inr ⟨x, y, hx, hy, ex, ey, c⟩) (fun c => Or.inr ⟨y, x, hy, hx, ey, ex, c⟩)
  cpre_trans h1 h2 := by
    rcases h1 with rfl | ⟨x₁, y₁, hx₁, hy₁, ex₁, ey₁, c₁⟩; · exact Or.inl rfl
    rcases h2 with rfl | ⟨x₂, y₂, hx₂, hy₂, ex₂, ey₂, c₂⟩
    · rw [abs_zero] at ey₁
      exact (lt_irrefl (0 : p3_VGrp A)
        (ey₁ ▸ ((p3_val_pos_iff A y₁).mpr (A.cdom_dom c₁).2).2)).elim
    exact Or.inr ⟨x₁, y₂, hx₁, hy₂, ex₁, ey₂,
      A.cdom_trans c₁ (p3_cd_cgr A hx₂ hy₁ hy₂ hy₂ (ex₂.trans ey₁.symm) rfl c₂)⟩
  cpre_of_le {g h} hg hgh := (eq_or_lt_of_le hg).elim (fun e => Or.inl e.symm) fun hp => by
    rcases p3_val_surj A g with ⟨x, hx, ex⟩; rcases p3_val_surj A h with ⟨y, hy, ey⟩
    exact Or.inr ⟨x, y, hx, hy, by rw [ex, abs_of_pos hp], by rw [ey, abs_of_pos (hp.trans_le hgh)],
      A.cdom_of_vdiv ((p3_val_pos_iff A x).mp ⟨hx, ex.symm ▸ hp⟩) hy
        ((p3_val_le_iff A hx hy).mp (by rwa [ex, ey]))⟩
  cpre_add {g h z} hg hh h1 h2 := by
    rcases eq_or_lt_of_le hg with rfl | gp; · simpa using h2
    rcases eq_or_lt_of_le hh with rfl | hp; · simpa using h1
    rcases h1 with rfl | ⟨x₁, w₁, hx₁, hw₁, ex₁, ew₁, c₁⟩; · exact (gp.ne' rfl).elim
    rcases h2 with rfl | ⟨x₂, w₂, hx₂, hw₂, ex₂, ew₂, c₂⟩; · exact (hp.ne' rfl).elim
    exact Or.inr ⟨x₁ * x₂, w₁, mul_ne_zero hx₁ hx₂, hw₁, by
      rw [p3_val_mul A hx₁ hx₂, ex₁, ex₂, abs_of_pos gp, abs_of_pos hp,
        abs_of_pos (add_pos gp hp)], ew₁,
      A.cdom_mul c₁ (p3_cd_cgr A hx₂ hx₂ hw₂ hw₁ rfl (ew₂.trans ew₁.symm) c₂)⟩
  exists_pos := let ⟨x, hx⟩ := A.exists_pos; ⟨p3_val A x, ((p3_val_pos_iff A x).mpr hx).2⟩
  spine_no_min g hg := by
    rcases p3_val_surj A g with ⟨x, hx, rfl⟩
    rcases A.cdom_no_min ((p3_val_pos_iff A x).mp ⟨hx, hg⟩) with ⟨y, hy, hn⟩
    rcases (p3_val_pos_iff A y).mpr hy with ⟨hy0, hvy⟩
    exact ⟨p3_val A y, hvy, by
      rintro (h0 | ⟨a, b, ha, hb, ea, eb, c⟩); · exact hg.ne' h0
      exact hn (p3_cd_cgr A ha hx hb hy0 (ea.trans (abs_of_pos hg)) (eb.trans (abs_of_pos hvy)) c)⟩
  spine_no_max g hg := by
    rcases p3_val_surj A g with ⟨x, hx, rfl⟩
    rcases A.cdom_no_max ((p3_val_pos_iff A x).mp ⟨hx, hg⟩) with ⟨y, hy, hn⟩
    rcases (p3_val_pos_iff A y).mpr hy with ⟨hy0, hvy⟩
    exact ⟨p3_val A y, hvy, by
      rintro (h0 | ⟨a, b, ha, hb, ea, eb, c⟩); · exact hvy.ne' h0
      exact hn (p3_cd_cgr A ha hy0 hb hx (ea.trans (abs_of_pos hvy)) (eb.trans (abs_of_pos hg)) c)⟩
  spine_dense g h hg hh hng := by
    rcases p3_val_surj A g with ⟨x, hx, rfl⟩; rcases p3_val_surj A h with ⟨y, hy, rfl⟩
    rcases A.cdom_dense ((p3_val_pos_iff A x).mp ⟨hx, hg⟩) ((p3_val_pos_iff A y).mp ⟨hy, hh⟩)
      (fun c => hng (Or.inr ⟨y, x, hy, hx, (abs_of_pos hh).symm, (abs_of_pos hg).symm, c⟩))
      with ⟨z, hz, n1, n2⟩
    rcases (p3_val_pos_iff A z).mpr hz with ⟨hz0, hvz⟩
    refine ⟨p3_val A z, hvz, ?_, ?_⟩ <;> rintro (h0 | ⟨a, b, ha, hb, ea, eb, c⟩)
    · exact hvz.ne' h0
    · exact n1 (p3_cd_cgr A ha hz0 hb hx (ea.trans (abs_of_pos hvz)) (eb.trans (abs_of_pos hg)) c)
    · exact hh.ne' h0
    · exact n2 (p3_cd_cgr A ha hy hb hz0 (ea.trans (abs_of_pos hh)) (eb.trans (abs_of_pos hvz)) c)

private lemma p3_cpre_val_iff (A : p3_SpineAx M) {x y : M} (hx : spineIsPosVal x)
    (hy : spineIsPosVal y) : (p3_valDOAG A).cpre (p3_val A x) (p3_val A y) ↔ spineCdom x y := by
  rcases (p3_val_pos_iff A x).mpr hx with ⟨hx0, hvx⟩
  rcases (p3_val_pos_iff A y).mpr hy with ⟨hy0, hvy⟩
  exact ⟨by rintro (h0 | ⟨a, b, ha, hb, ea, eb, c⟩); · exact (hvx.ne' h0).elim
            exact p3_cd_cgr A ha hx0 hb hy0 (ea.trans (abs_of_pos hvx))
              (eb.trans (abs_of_pos hvy)) c,
    fun c => show _ ∨ _ from Or.inr ⟨x, y, hx0, hy0, (abs_of_pos hvx).symm,
      (abs_of_pos hvy).symm, c⟩⟩

private noncomputable def p3_coarseSubring (A : p3_SpineAx M) {s : M} (hs : spineIsPosVal s) :
    ValuationSubring M := by
  let D := p3_valDOAG A; let G := convexPreBall D true 0 (p3_val A s)
  have h0G : (0 : p3_VGrp A) ∈ G := by
    dsimp [G, convexPreBall]; rw [sub_zero]
    exact D.not_cpre_zero _ ((p3_val_pos_iff A s).mpr hs).2.ne'
  have hm : ∀ {x : M}, x ≠ 0 → ((x = 0 ∨ spineVdiv 1 x ∨ ¬ spineCdom s x⁻¹) ↔
      0 ≤ p3_val A x ∨ p3_val A x ∈ G) := fun {x} hx => by
    have hG : p3_val A x ∈ G ↔ ¬ D.cpre (p3_val A s) (p3_val A x) := by
      dsimp [G, convexPreBall]; rw [sub_zero]
    rw [hG]; simp only [hx, false_or, ← p3_val_le_iff A one_ne_zero hx, p3_val_one]
    by_cases h0 : 0 ≤ p3_val A x; · simp [h0]
    simp only [h0, false_or]
    rw [← p3_cpre_val_iff A hs ((p3_val_pos_iff A x⁻¹).mp ⟨inv_ne_zero hx,
      (p3_val_inv A hx).symm ▸ neg_pos.mpr (not_le.mp h0)⟩), p3_val_inv A hx, p3_cpre_neg_r D]
  refine
    { carrier := {x | x = 0 ∨ spineVdiv 1 x ∨ ¬ spineCdom s x⁻¹}
      mul_mem' := ?_
      one_mem' := Or.inr (Or.inl (p3_vdiv_refl A 1))
      add_mem' := ?_
      zero_mem' := Or.inl rfl
      neg_mem' := ?_
      mem_or_inv_mem' := fun x => by
        by_cases h : x = 0; · exact Or.inl (Or.inl h)
        exact (A.vdiv_total 1 x).imp (Or.inr ∘ Or.inl)
          (Or.inr ∘ Or.inl ∘ (p3_vdiv_inv_iff A h).mpr) }
  · intro x y hx hy; by_cases hxy : x * y = 0; · exact Or.inl hxy
    rcases mul_ne_zero_iff.mp hxy with ⟨hx0, hy0⟩
    change x * y = 0 ∨ _; rw [hm hxy, p3_val_mul A hx0 hy0]
    rcases (hm hx0).mp hx with a | a <;> rcases (hm hy0).mp hy with b | b
    · exact Or.inl (add_nonneg a b)
    · exact (le_or_gt 0 _).imp_right fun h =>
        p3_ball_convex D true 0 _ b h0G (le_add_of_nonneg_left a) h.le
    · exact (le_or_gt 0 _).imp_right fun h =>
        p3_ball_convex D true 0 _ a h0G (le_add_of_nonneg_right b) h.le
    · exact Or.inr (p3_ball_add D true _ _ _ a b)
  · intro x y hx hy; by_cases hx0 : x = 0; · simpa [hx0] using hy
    by_cases hy0 : y = 0; · simpa [hy0] using hx
    by_cases hxy : x + y = 0; · exact Or.inl hxy
    have step : ∀ {u}, u ≠ 0 → (u = 0 ∨ spineVdiv 1 u ∨ ¬ spineCdom s u⁻¹) →
        p3_val A u ≤ p3_val A (x + y) → 0 ≤ p3_val A (x + y) ∨ p3_val A (x + y) ∈ G :=
      fun hu um hl => ((hm hu).mp um).elim (fun h => Or.inl (h.trans hl)) fun h =>
        (le_or_gt 0 _).imp_right fun hn => p3_ball_convex D true 0 _ h h0G hl hn.le
    change x + y = 0 ∨ _; rw [hm hxy]; have hv := p3_val_add A hx0 hy0 hxy
    exact (le_total (p3_val A x) (p3_val A y)).elim
      (fun h => step hx0 hx (min_eq_left h ▸ hv)) (fun h => step hy0 hy (min_eq_right h ▸ hv))
  · intro x hx; by_cases h : x = 0; · simp [h]
    change -x = 0 ∨ _; rw [hm (neg_ne_zero.mpr h), p3_val_neg]; exact (hm h).mp hx

private lemma p3_coarse_nonunits_iff (A : p3_SpineAx M) {s x : M} (hs : spineIsPosVal s) :
    x ∈ (p3_coarseSubring A hs).nonunits ↔ x = 0 ∨ spineCdom s x := by
  rw [p3_nonunits_iff]; by_cases hx : x = 0; · simp [hx]
  change x = 0 ∨ ¬ (x⁻¹ = 0 ∨ spineVdiv 1 x⁻¹ ∨ ¬ spineCdom s x⁻¹⁻¹) ↔ _
  simp only [hx, inv_ne_zero hx, inv_inv, p3_vdiv_inv_iff A hx, false_or, not_or, not_not]
  exact ⟨fun h => h.2, fun h => ⟨(A.cdom_dom h).2.2.2, h⟩⟩

end

/-- Every model `M` of `spineACVFTheory` carries a ring-compatible algebraically closed field
structure of characteristic zero with a `ConvexPreorderedDOAG` additive value group, a nontrivial
valuation subring `O_M` having all nonzero rationals as units, and at each `s` of positive
valuation a coarsened valuation subring `O_{[s]}` with exact maximal ideal and unit group. -/
theorem spineACVFTheory_model_valuation_structure (M : Type) [spineLang.Structure M]
    (hM : spineACVFTheory.Model M) :
    ∃ (hF : Field M), @IsRingCompatible spineExtLang M _ hF ∧ @CharZero M hF.toAddMonoidWithOne ∧
      @IsAlgClosed M hF ∧
      (∃ (Γ : Type) (hG : AddCommGroup Γ) (hL : LinearOrder Γ)
          (hO : @IsOrderedAddMonoid Γ hG.toAddCommMonoid hL.toPartialOrder.toPreorder)
          (D : @ConvexPreorderedDOAG Γ hG hL hO) (v : M → Γ),
          Function.Surjective (fun u : @Units M hF.toMonoid => v u.1) ∧
          (∀ x y : M, x ≠ hF.toZero.zero → y ≠ hF.toZero.zero → (v x ≤ v y ↔ spineVdiv x y) ∧
            v (@HMul.hMul M M M (@instHMul M hF.toMul) x y) = v x + v y) ∧
          (∀ x y : M, @spineIsPosVal M _ hF x → @spineIsPosVal M _ hF y →
            (D.cpre (v x) (v y) ↔ spineCdom x y))) ∧
      (∃ O : @ValuationSubring M hF, (∀ x : M, x ∈ O ↔ spineVdiv hF.toOne.one x) ∧
          (∃ x : M, x ∈ O ∧ x ≠ hF.toZero.zero ∧ x ∈ O.nonunits) ∧
          (∀ q : ℚ, q ≠ 0 →
            @Rat.cast M hF.toRatCast q ∈ O ∧ @Rat.cast M hF.toRatCast q ∉ O.nonunits)) ∧
      (∀ s : M, @spineIsPosVal M _ hF s → ∃ Os : @ValuationSubring M hF,
          (∀ x : M, x ∈ Os ↔ x = hF.toZero.zero ∨ spineVdiv hF.toOne.one x ∨
            ¬ spineCdom s (@Inv.inv M hF.toInv x)) ∧
          (∀ x : Os, x ∈ IsLocalRing.maximalIdeal Os ↔
            x.1 = hF.toZero.zero ∨ spineCdom s x.1) ∧
          (∀ x : M, (x ∈ Os ∧ x ∉ Os.nonunits) ↔ x ≠ hF.toZero.zero ∧
              ((spineVdiv hF.toOne.one x ∧ spineVdiv x hF.toOne.one) ∨
               (@spineIsPosVal M _ hF x ∧ ¬ spineCdom s x) ∨
               (¬ spineVdiv hF.toOne.one x ∧ ¬ spineCdom s (@Inv.inv M hF.toInv x))))) := by
  rcases p3_field_of_model M hM with ⟨hF, hc, hcz, hac⟩
  let _ : Field M := hF; have A := p3_spineAx_of_model hc hM
  refine ⟨hF, hc, hcz, hac, ⟨p3_VGrp A, inferInstance, inferInstance, inferInstance, p3_valDOAG A,
    p3_val A, fun g => let ⟨x, hx, e⟩ := p3_val_surj A g; ⟨Units.mk0 x hx, e⟩,
    fun _ _ hx hy => ⟨p3_val_le_iff A hx hy, p3_val_mul A hx hy⟩,
    fun _ _ => p3_cpre_val_iff A⟩, ⟨p3_valSubring A, fun _ => Iff.rfl,
    let ⟨x, hx, h1, hn⟩ := A.exists_pos; ⟨x, h1, hx, (p3_nonunits_iff _ _).mpr
      (Or.inr (mt (p3_vdiv_inv_iff A hx).mp hn))⟩, fun q hq => by
      have h0 : (q : M) ≠ 0 := Rat.cast_ne_zero.mpr hq
      have h1 : spineVdiv 1 (q : M) := (p3_val_le_iff A one_ne_zero h0).mp
        (by rw [p3_val_one, p3_val_rat A hq])
      have h2 : spineVdiv (q : M) 1 := (p3_val_le_iff A h0 one_ne_zero).mp
        (by rw [p3_val_one, p3_val_rat A hq])
      exact ⟨h1, fun h => ((p3_nonunits_iff _ _).mp h).elim h0 fun hi =>
        hi ((p3_vdiv_inv_iff A h0).mpr h2)⟩⟩, fun s hs => ⟨p3_coarseSubring A hs, fun _ => Iff.rfl,
      fun x => (p3_maxIdeal_iff _ x).trans (p3_coarse_nonunits_iff A hs), fun x => by
        rw [p3_coarse_nonunits_iff A hs]
        change (x = 0 ∨ spineVdiv 1 x ∨ ¬ spineCdom s x⁻¹) ∧ ¬ (x = 0 ∨ spineCdom s x) ↔
          x ≠ 0 ∧ ((spineVdiv 1 x ∧ spineVdiv x 1) ∨ (spineIsPosVal x ∧ ¬ spineCdom s x) ∨
            (¬ spineVdiv 1 x ∧ ¬ spineCdom s x⁻¹))
        by_cases hx : x = 0; · simp [hx]
        by_cases h1 : spineVdiv 1 x <;> by_cases h2 : spineVdiv x 1
        · exact ⟨fun _ => ⟨hx, Or.inl ⟨h1, h2⟩⟩,
            fun _ => ⟨Or.inr (Or.inl h1), fun h => (A.cdom_dom (h.resolve_left hx)).2.2.2 h2⟩⟩
        · exact ⟨fun h => ⟨hx, Or.inr (Or.inl ⟨⟨hx, h1, h2⟩, fun c => h.2 (Or.inr c)⟩)⟩,
            fun ⟨_, h⟩ => ⟨Or.inr (Or.inl h1), fun o => o.elim hx
              (h.elim (fun u => (h2 u.2).elim) fun u => u.elim (·.2) fun u => (u.1 h1).elim)⟩⟩
        · exact ⟨fun h => ⟨hx, Or.inr (Or.inr ⟨h1, (h.1.resolve_left hx).resolve_left h1⟩)⟩,
            fun ⟨_, h⟩ => ⟨Or.inr (Or.inr ((h.resolve_left fun u => h1 u.1).resolve_left
              fun u => h1 u.1.2.1).2), fun o => o.elim hx fun c => h1 (A.cdom_dom c).2.2.1⟩⟩
        · exact (h2 ((A.vdiv_total 1 x).resolve_left h1)).elim⟩⟩

private lemma p3_val_pow {M : Type*} [spineLang.Structure M] [Field M] (A : p3_SpineAx M)
    {x : M} (hx : x ≠ 0) : ∀ n : ℕ, p3_val A (x ^ n) = n • p3_val A x
  | 0 => by simp [p3_val_one]
  | n + 1 => by rw [pow_succ, p3_val_mul A (pow_ne_zero n hx) hx, p3_val_pow A hx n, succ_nsmul]

private lemma p3_cpre_val_sign {M : Type*} [spineLang.Structure M] [Field M] (A : p3_SpineAx M)
    {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) :
    (p3_valDOAG A).cpre (p3_val A x) (p3_val A y) ↔ p3_val A x = 0 ∨
      (0 < p3_val A x ∧ ((0 < p3_val A y ∧ spineCdom x y) ∨
        (p3_val A y < 0 ∧ spineCdom x y⁻¹))) ∨
      (p3_val A x < 0 ∧ ((0 < p3_val A y ∧ spineCdom x⁻¹ y) ∨
        (p3_val A y < 0 ∧ spineCdom x⁻¹ y⁻¹))) := by
  have hp : ∀ {z : M} (hz : z ≠ 0), 0 < p3_val A z → spineIsPosVal z :=
    fun hz h => (p3_val_pos_iff A _).mp ⟨hz, h⟩
  have hn : ∀ {z : M} (hz : z ≠ 0), p3_val A z < 0 → spineIsPosVal z⁻¹ :=
    fun hz h => hp (inv_ne_zero hz) (by rw [p3_val_inv A hz]; exact neg_pos.mpr h)
  rcases lt_trichotomy (p3_val A x) 0 with xl | x0 | xg
  · rcases lt_trichotomy (p3_val A y) 0 with yl | y0 | yg
    · rw [← p3_cpre_neg_l (p3_valDOAG A), ← p3_cpre_neg_r (p3_valDOAG A), ← p3_val_inv A hx,
        ← p3_val_inv A hy, p3_cpre_val_iff A (hn hx xl) (hn hy yl)]
      simp [xl.ne, xl, not_lt.mpr xl.le, yl, not_lt.mpr yl.le]
    · simp [y0, (p3_valDOAG A).not_cpre_zero _ xl.ne, xl.ne]
    · rw [← p3_cpre_neg_l (p3_valDOAG A), ← p3_val_inv A hx,
        p3_cpre_val_iff A (hn hx xl) (hp hy yg)]
      simp [xl.ne, xl, not_lt.mpr xl.le, yg, not_lt.mpr yg.le]
  · simp [x0, (p3_valDOAG A).cpre_zero]
  · rcases lt_trichotomy (p3_val A y) 0 with yl | y0 | yg
    · rw [← p3_cpre_neg_r (p3_valDOAG A), ← p3_val_inv A hy,
        p3_cpre_val_iff A (hp hx xg) (hn hy yl)]
      simp [xg.ne', xg, not_lt.mpr xg.le, yl, not_lt.mpr yl.le]
    · simp [y0, (p3_valDOAG A).not_cpre_zero _ xg.ne', xg.ne']
    · rw [p3_cpre_val_iff A (hp hx xg) (hp hy yg)]
      simp [xg.ne', xg, not_lt.mpr xg.le, yg, not_lt.mpr yg.le]

private lemma p3_val_mprod {M : Type*} [spineLang.Structure M] [Field M] (A : p3_SpineAx M)
    (s : Multiset M) : (∀ z ∈ s, z ≠ 0) → s.prod ≠ 0 ∧ p3_val A s.prod = (s.map (p3_val A)).sum :=
  Multiset.induction_on s (fun _ => ⟨one_ne_zero, by simp [p3_val_one]⟩) fun a s ih h => by
    rcases ih fun z hz => h z (Multiset.mem_cons_of_mem hz) with ⟨hp, hv⟩
    have ha := h a (Multiset.mem_cons_self a s)
    exact ⟨by simpa using mul_ne_zero ha hp, by simpa [p3_val_mul A ha hp] using hv⟩

private lemma p3_rat_type_transfer {L M N : Type} [Field L] [IsAlgClosed L]
    [spineLang.Structure M] [Field M] (AM : p3_SpineAx M)
    [spineLang.Structure N] [Field N] (AN : p3_SpineAx N) (i₁ : L →+* M) (i₂ : L →+* N)
    (hvdiv : ∀ a b : L, spineVdiv (i₁ a) (i₁ b) ↔ spineVdiv (i₂ a) (i₂ b))
    (hcdom : ∀ a b : L, spineCdom (i₁ a) (i₁ b) ↔ spineCdom (i₂ a) (i₂ b))
    (ps : List (Polynomial L)) (x₁ : M) :
    ∃ x₂ : N, (∀ P ∈ ps, (P.map i₁).eval x₁ = 0 ↔ (P.map i₂).eval x₂ = 0) ∧
      ∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, ∀ d ∈ ps, (b.map i₁).eval x₁ ≠ 0 → (d.map i₁).eval x₁ ≠ 0 →
        (spineVdiv ((a.map i₁).eval x₁ * ((b.map i₁).eval x₁)⁻¹)
            ((c.map i₁).eval x₁ * ((d.map i₁).eval x₁)⁻¹) ↔
          spineVdiv ((a.map i₂).eval x₂ * ((b.map i₂).eval x₂)⁻¹)
            ((c.map i₂).eval x₂ * ((d.map i₂).eval x₂)⁻¹)) ∧
        (spineCdom ((a.map i₁).eval x₁ * ((b.map i₁).eval x₁)⁻¹)
            ((c.map i₁).eval x₁ * ((d.map i₁).eval x₁)⁻¹) ↔
          spineCdom ((a.map i₂).eval x₂ * ((b.map i₂).eval x₂)⁻¹)
            ((c.map i₂).eval x₂ * ((d.map i₂).eval x₂)⁻¹)) := by
  let _ := Classical.decEq L; let _ := Classical.decEq (Polynomial L)
  have _ := AM.charZero; have _ := i₁.charZero
  have h1z : ∀ {a : L}, a ≠ 0 → i₁ a ≠ 0 := (map_ne_zero i₁).mpr
  have h2z : ∀ {a : L}, a ≠ 0 → i₂ a ≠ 0 := (map_ne_zero i₂).mpr
  have hvle : ∀ {a b : L}, a ≠ 0 → b ≠ 0 →
      (p3_val AM (i₁ a) ≤ p3_val AM (i₁ b) ↔ p3_val AN (i₂ a) ≤ p3_val AN (i₂ b)) := fun ha hb => by
    rw [p3_val_le_iff AM (h1z ha) (h1z hb), p3_val_le_iff AN (h2z ha) (h2z hb), hvdiv]
  have hvlt : ∀ {a b : L}, a ≠ 0 → b ≠ 0 →
      (p3_val AM (i₁ a) < p3_val AM (i₁ b) ↔ p3_val AN (i₂ a) < p3_val AN (i₂ b)) := fun ha hb => by
    simp only [lt_iff_le_not_ge, hvle ha hb, hvle hb ha]
  have hcpL : ∀ {a b : L}, a ≠ 0 → b ≠ 0 →
      ((p3_valDOAG AM).cpre (p3_val AM (i₁ a)) (p3_val AM (i₁ b)) ↔
        (p3_valDOAG AN).cpre (p3_val AN (i₂ a)) (p3_val AN (i₂ b))) := fun {a b} ha hb => by
    have h0a : p3_val AM (i₁ a) = 0 ↔ p3_val AN (i₂ a) = 0 := by
      simpa only [le_antisymm_iff, map_one, p3_val_one] using
        and_congr (hvle ha one_ne_zero) (hvle one_ne_zero ha)
    rw [p3_cpre_val_sign AM (h1z ha) (h1z hb), p3_cpre_val_sign AN (h2z ha) (h2z hb), h0a]
    simp only [← p3_val_one AM, ← p3_val_one AN, ← map_one i₁, ← map_one i₂, ← map_inv₀,
      hvlt one_ne_zero ha, hvlt ha one_ne_zero, hvlt one_ne_zero hb, hvlt hb one_ne_zero, hcdom]
  let qs : List (Polynomial L) := 1 :: ps
  let Good (x₂ : N) : Prop := (∀ P ∈ qs, (P.map i₁).eval x₁ = 0 ↔ (P.map i₂).eval x₂ = 0) ∧
    ∀ a ∈ qs, ∀ b ∈ qs, ∀ c ∈ qs, ∀ d ∈ qs,
      (a.map i₁).eval x₁ ≠ 0 → (b.map i₁).eval x₁ ≠ 0 →
      (c.map i₁).eval x₁ ≠ 0 → (d.map i₁).eval x₁ ≠ 0 →
      (p3_val AM ((a.map i₁).eval x₁) - p3_val AM ((b.map i₁).eval x₁) ≤
          p3_val AM ((c.map i₁).eval x₁) - p3_val AM ((d.map i₁).eval x₁) ↔
        p3_val AN ((a.map i₂).eval x₂) - p3_val AN ((b.map i₂).eval x₂) ≤
          p3_val AN ((c.map i₂).eval x₂) - p3_val AN ((d.map i₂).eval x₂)) ∧
      ((p3_valDOAG AM).cpre (p3_val AM ((a.map i₁).eval x₁) - p3_val AM ((b.map i₁).eval x₁))
          (p3_val AM ((c.map i₁).eval x₁) - p3_val AM ((d.map i₁).eval x₁)) ↔
        (p3_valDOAG AN).cpre (p3_val AN ((a.map i₂).eval x₂) - p3_val AN ((b.map i₂).eval x₂))
          (p3_val AN ((c.map i₂).eval x₂) - p3_val AN ((d.map i₂).eval x₂)))
  suffices hm0 : ∃ x₂ : N, Good x₂ by
    rcases hm0 with ⟨x₂, hz, hv⟩
    have hm : ∀ {P}, P ∈ ps → P ∈ qs := List.mem_cons_of_mem 1
    have h1m : (1 : Polynomial L) ∈ qs := List.mem_cons_self
    have h1e : ((1 : Polynomial L).map i₁).eval x₁ ≠ 0 := by simp
    have hvr : ∀ {K : Type} [spineLang.Structure K] [Field K] (A : p3_SpineAx K) {u w : K},
        u ≠ 0 → w ≠ 0 → p3_val A (u * w⁻¹) = p3_val A u - p3_val A w :=
      fun {_ _ _} A {_ _} hu hw => by
      rw [p3_val_mul A hu (inv_ne_zero hw), p3_val_inv A hw, sub_eq_add_neg]
    refine ⟨x₂, fun P hP => hz P (hm hP), fun a ha b hb c hc d hd hb1 hd1 => ?_⟩
    have hb2 := mt (hz b (hm hb)).mpr hb1; have hd2 := mt (hz d (hm hd)).mpr hd1
    by_cases hc1 : (c.map i₁).eval x₁ = 0
    · simp [hc1, (hz c (hm hc)).mp hc1, AM.vdiv_zero, AN.vdiv_zero,
        show ¬ spineCdom _ (0 : M) from fun h => (AM.cdom_dom h).2.1 rfl,
        show ¬ spineCdom _ (0 : N) from fun h => (AN.cdom_dom h).2.1 rfl]
    have hc2 := mt (hz c (hm hc)).mpr hc1
    by_cases ha1 : (a.map i₁).eval x₁ = 0
    · simp [ha1, (hz a (hm ha)).mp ha1, p3_not_zero_vdiv AM (mul_ne_zero hc1 (inv_ne_zero hd1)),
        p3_not_zero_vdiv AN (mul_ne_zero hc2 (inv_ne_zero hd2)),
        show ¬ spineCdom (0 : M) _ from fun h => (AM.cdom_dom h).1.1 rfl,
        show ¬ spineCdom (0 : N) _ from fun h => (AN.cdom_dom h).1.1 rfl]
    have ha2 := mt (hz a (hm ha)).mpr ha1
    have hq := hv a (hm ha) b (hm hb) c (hm hc) d (hm hd) ha1 hb1 hc1 hd1
    have hpos : ∀ {u w}, u ∈ qs → w ∈ qs → (u.map i₁).eval x₁ ≠ 0 → (w.map i₁).eval x₁ ≠ 0 →
        (spineIsPosVal ((u.map i₁).eval x₁ * ((w.map i₁).eval x₁)⁻¹) ↔
          spineIsPosVal ((u.map i₂).eval x₂ * ((w.map i₂).eval x₂)⁻¹)) :=
      fun {_ _} hu hw hu1 hw1 => by
        have hu2 := mt (hz _ hu).mpr hu1; have hw2 := mt (hz _ hw).mpr hw1
        rw [← p3_val_pos_iff AM, ← p3_val_pos_iff AN, hvr AM hu1 hw1, hvr AN hu2 hw2]
        have ho := (hv _ hu _ hw 1 h1m 1 h1m hu1 hw1 h1e h1e).1
        simp only [sub_self, ← not_le] at ho ⊢
        exact ⟨fun h => ⟨mul_ne_zero hu2 (inv_ne_zero hw2), mt ho.mpr h.2⟩,
          fun h => ⟨mul_ne_zero hu1 (inv_ne_zero hw1), mt ho.mp h.2⟩⟩
    refine ⟨by rw [← p3_val_le_iff AM (mul_ne_zero ha1 (inv_ne_zero hb1))
        (mul_ne_zero hc1 (inv_ne_zero hd1)), ← p3_val_le_iff AN (mul_ne_zero ha2 (inv_ne_zero hb2))
        (mul_ne_zero hc2 (inv_ne_zero hd2)), hvr AM ha1 hb1, hvr AM hc1 hd1, hvr AN ha2 hb2,
        hvr AN hc2 hd2]; exact hq.1, ?_⟩
    by_cases hpa : spineIsPosVal ((a.map i₁).eval x₁ * ((b.map i₁).eval x₁)⁻¹) <;>
      by_cases hpc : spineIsPosVal ((c.map i₁).eval x₁ * ((d.map i₁).eval x₁)⁻¹)
    · rw [← p3_cpre_val_iff AM hpa hpc, ← p3_cpre_val_iff AN ((hpos (hm ha) (hm hb) ha1 hb1).mp hpa)
        ((hpos (hm hc) (hm hd) hc1 hd1).mp hpc), hvr AM ha1 hb1, hvr AM hc1 hd1, hvr AN ha2 hb2,
        hvr AN hc2 hd2]; exact hq.2
    · exact iff_of_false (fun h => hpc (AM.cdom_dom h).2)
        fun h => hpc ((hpos (hm hc) (hm hd) hc1 hd1).mpr (AN.cdom_dom h).2)
    · exact iff_of_false (fun h => hpa (AM.cdom_dom h).1)
        fun h => hpa ((hpos (hm ha) (hm hb) ha1 hb1).mpr (AN.cdom_dom h).1)
    · exact iff_of_false (fun h => hpa (AM.cdom_dom h).1)
        fun h => hpa ((hpos (hm ha) (hm hb) ha1 hb1).mpr (AN.cdom_dom h).1)
  have hfromL : ∀ y : L, (∀ P ∈ qs, (P.map i₁).eval x₁ = 0 ↔ P.eval y = 0) →
      (∀ P ∈ qs, (P.map i₁).eval x₁ ≠ 0 →
        p3_val AM ((P.map i₁).eval x₁) = p3_val AM (i₁ (P.eval y))) → ∃ x₂, Good x₂ :=
    fun y hzy hvy => ⟨i₂ y, fun P hP => by
        rw [hzy P hP, Polynomial.eval_map_apply, map_eq_zero_iff i₂ i₂.injective],
      fun a ha b hb c hc d hd ha1 hb1 hc1 hd1 => by
        have ev2 : ∀ P : Polynomial L, (P.map i₂).eval (i₂ y) = i₂ (P.eval y) :=
          fun _ => Polynomial.eval_map_apply i₂ y
        have hnz : ∀ {P}, P ∈ qs → (P.map i₁).eval x₁ ≠ 0 → P.eval y ≠ 0 :=
          fun {_} hP => mt (hzy _ hP).mpr
        have hsb : ∀ {K : Type} [spineLang.Structure K] [Field K] (A : p3_SpineAx K)
            (i : L →+* K) {u w : L}, u ≠ 0 → w ≠ 0 →
            p3_val A (i u) - p3_val A (i w) = p3_val A (i (u * w⁻¹)) :=
          fun {_ _ _} A i {_ _} hu hw => by
          rw [map_mul, map_inv₀, p3_val_mul A ((map_ne_zero i).mpr hu)
            (inv_ne_zero ((map_ne_zero i).mpr hw)), p3_val_inv A ((map_ne_zero i).mpr hw),
            sub_eq_add_neg]
        simp only [hvy a ha ha1, hvy b hb hb1, hvy c hc hc1, hvy d hd hd1, ev2,
          hsb AM i₁ (hnz ha ha1) (hnz hb hb1), hsb AM i₁ (hnz hc hc1) (hnz hd hd1),
          hsb AN i₂ (hnz ha ha1) (hnz hb hb1), hsb AN i₂ (hnz hc hc1) (hnz hd hd1)]
        exact ⟨hvle (mul_ne_zero (hnz ha ha1) (inv_ne_zero (hnz hb hb1)))
            (mul_ne_zero (hnz hc hc1) (inv_ne_zero (hnz hd hd1))),
          hcpL (mul_ne_zero (hnz ha ha1) (inv_ne_zero (hnz hb hb1)))
            (mul_ne_zero (hnz hc hc1) (inv_ne_zero (hnz hd hd1)))⟩⟩
  let R : Finset L := insert 0 (qs.toFinset.biUnion fun P => P.roots.toFinset)
  have hfac : ∀ {K : Type} [Field K] (i : L →+* K) (x : K) (P : Polynomial L),
      (P.map i).eval x = i P.leadingCoeff * (P.roots.map fun r => x - i r).prod :=
    fun {_ _} i x P => by
      conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
      simp [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map]
  have hmemR : ∀ {P : Polynomial L}, P ∈ qs → ∀ r ∈ P.roots, r ∈ R := fun {_} hP r hr =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨_, List.mem_toFinset.mpr hP, Multiset.mem_toFinset.mpr hr⟩)
  by_cases hhit : ∃ r ∈ R, x₁ = i₁ r
  · rcases hhit with ⟨r, _, rfl⟩
    have ev1 : ∀ P : Polynomial L, (P.map i₁).eval (i₁ r) = i₁ (P.eval r) :=
      fun _ => Polynomial.eval_map_apply i₁ r
    exact hfromL r (fun P _ => by rw [ev1, map_eq_zero_iff i₁ i₁.injective])
      fun P _ _ => by rw [ev1]
  have hmiss : ∀ r ∈ R, x₁ - i₁ r ≠ 0 := fun r hr h => hhit ⟨r, hr, sub_eq_zero.mp h⟩
  have hP0 : ∀ {P}, P ∈ qs → ((P.map i₁).eval x₁ = 0 ↔ P = 0) := fun {P} hP =>
    ⟨fun he => Classical.byContradiction fun hn => mul_ne_zero
      (h1z (Polynomial.leadingCoeff_ne_zero.mpr hn)) ((p3_val_mprod AM _ fun z hz => by
        rcases Multiset.mem_map.mp hz with ⟨r, hr, rfl⟩
        exact hmiss r (hmemR hP r hr)).1) (hfac i₁ x₁ P ▸ he), fun h => by simp [h]⟩
  rcases Finset.exists_max_image R (fun r => p3_val AM (x₁ - i₁ r)) ⟨0, Finset.mem_insert_self _ _⟩
    with ⟨r₀, hr₀, hmax⟩
  by_cases htie : ∃ r₁ ∈ R, r₁ ≠ r₀ ∧ p3_val AM (x₁ - i₁ r₀) = p3_val AM (i₁ (r₁ - r₀))
  · rcases htie with ⟨r₁, _, hr₁ne, hve⟩
    let d : L := r₁ - r₀; have hd0 : d ≠ 0 := sub_ne_zero.mpr hr₁ne
    let c (n : ℕ) : L := r₀ + d * n
    have hgood : ∀ r ∈ R, ∀ {n₁ n₂ : ℕ}, 0 < n₁ → n₁ < n₂ →
        ¬ (c n₁ = r ∨ p3_val AM (i₁ (c n₁ - r)) ≠ p3_val AM (x₁ - i₁ r)) ∨
        ¬ (c n₂ = r ∨ p3_val AM (i₁ (c n₂ - r)) ≠ p3_val AM (x₁ - i₁ r)) :=
      fun r hr {n₁ n₂} hn₁ hlt => by
        have hdn : ∀ {n : ℕ}, 0 < n → c n - r = (r₀ - r) + d * n ∧
            p3_val AM (i₁ (d * n)) = p3_val AM (i₁ d) := fun {n} hn => ⟨by dsimp [c]; ring, by
          rw [map_mul, map_natCast, p3_val_mul AM (h1z hd0) (Nat.cast_ne_zero.mpr hn.ne'),
            p3_val_nat AM hn.ne', add_zero]⟩
        have hok : ∀ {n : ℕ}, 0 < n → c n ≠ r → p3_val AM (i₁ (c n - r)) ≤ p3_val AM (i₁ d) →
            p3_val AM (i₁ (c n - r)) = p3_val AM (x₁ - i₁ r) := fun {n} hn hne hle => by
          by_cases hrr : r = r₀
          · subst hrr; simpa only [c, add_sub_cancel_left, (hdn hn).2] using hve.symm
          have hrr0 := sub_ne_zero.mpr (Ne.symm hrr); have hcn := sub_ne_zero.mpr hne
          by_cases hl0 : p3_val AM (i₁ (r₀ - r)) < p3_val AM (i₁ d)
          · have h1 : p3_val AM (i₁ (c n - r)) = p3_val AM (i₁ (r₀ - r)) := by
              rw [(hdn hn).1, map_add]; exact (p3_val_add_lt AM (h1z hrr0)
                (h1z (mul_ne_zero hd0 (Nat.cast_ne_zero.mpr hn.ne'))) (by rwa [(hdn hn).2])).2
            have h2 : p3_val AM (x₁ - i₁ r) = p3_val AM (i₁ (r₀ - r)) := by
              rw [show x₁ - i₁ r = i₁ (r₀ - r) + (x₁ - i₁ r₀) by rw [map_sub]; ring]
              exact (p3_val_add_lt AM (h1z hrr0) (hmiss r₀ hr₀) (by rwa [hve])).2
            exact h1.trans h2.symm
          · have hge := le_of_not_gt hl0
            have he : (x₁ - i₁ r₀) + i₁ (r₀ - r) = x₁ - i₁ r := by rw [map_sub]; ring
            have hvc : p3_val AM (i₁ d) ≤ p3_val AM (i₁ (c n - r)) := by
              rw [(hdn hn).1, map_add]; exact (le_min hge (hdn hn).2.ge).trans
                (p3_val_add AM (h1z hrr0) (h1z (mul_ne_zero hd0 (Nat.cast_ne_zero.mpr hn.ne')))
                  (by rw [← map_add, ← (hdn hn).1]; exact h1z hcn))
            exact (le_antisymm hle hvc).trans (le_antisymm (hve ▸ hmax r hr) (by
              rw [← he]; exact (le_min hve.ge hge).trans
                (p3_val_add AM (hmiss r₀ hr₀) (h1z hrr0) (he.symm ▸ hmiss r hr)))).symm
        by_contra hb; have hb : _ ∧ _ := ⟨Classical.not_not.mp (not_or.mp hb).1,
          Classical.not_not.mp (not_or.mp hb).2⟩
        have hbd : ∀ {n : ℕ}, 0 < n → (c n = r ∨ p3_val AM (i₁ (c n - r)) ≠ p3_val AM (x₁ - i₁ r)) →
            c n = r ∨ p3_val AM (i₁ d) < p3_val AM (i₁ (c n - r)) := fun {n} hn h =>
          (eq_or_ne (c n) r).imp_right fun hne =>
            lt_of_not_ge fun hle => h.resolve_left hne (hok hn hne hle)
        have hsb := Nat.sub_ne_zero_of_lt hlt
        have hdf : i₁ (c n₂ - r) - i₁ (c n₁ - r) = i₁ (d * ((n₂ - n₁ : ℕ) : L)) := by
          rw [← map_sub, Nat.cast_sub hlt.le]; congr 1; dsimp [c]; ring
        have hvd : p3_val AM (i₁ (c n₂ - r) - i₁ (c n₁ - r)) = p3_val AM (i₁ d) := by
          rw [hdf, map_mul, map_natCast, p3_val_mul AM (h1z hd0) (Nat.cast_ne_zero.mpr hsb),
            p3_val_nat AM hsb, add_zero]
        have hnz : i₁ (c n₂ - r) - i₁ (c n₁ - r) ≠ 0 :=
          hdf ▸ h1z (mul_ne_zero hd0 (Nat.cast_ne_zero.mpr hsb))
        rcases hbd hn₁ hb.1 with e1 | g1 <;> rcases hbd (hn₁.trans hlt) hb.2 with e2 | g2
        · exact hnz (by simp [e1, e2])
        · exact g2.not_ge (by simpa [e1] using hvd.le)
        · rw [e2, sub_self, map_zero, zero_sub, p3_val_neg] at hvd; exact g1.not_ge hvd.le
        · have hc1 : i₁ (c n₁ - r) ≠ 0 := fun h => g2.ne' (by simpa [h] using hvd)
          have hc2 : i₁ (c n₂ - r) ≠ 0 := fun h =>
            g1.ne' (by rw [h, zero_sub, p3_val_neg] at hvd; exact hvd)
          have hle : min (p3_val AM (i₁ (c n₂ - r))) (p3_val AM (i₁ (c n₁ - r))) ≤
              p3_val AM (i₁ (c n₂ - r) - i₁ (c n₁ - r)) := by
            rw [sub_eq_add_neg (i₁ (c n₂ - r)), ← p3_val_neg AM (i₁ (c n₁ - r))]
            exact p3_val_add AM hc2 (neg_ne_zero.mpr hc1) (by rwa [← sub_eq_add_neg])
          exact (lt_min g2 g1).not_ge (hle.trans hvd.le)
    let S := Finset.Ico 1 (R.card + 2)
    have hexn : ∃ n ∈ S, ∀ r ∈ R, c n ≠ r ∧ p3_val AM (i₁ (c n - r)) = p3_val AM (x₁ - i₁ r) := by
      by_contra hall
      have hbad : ∀ n ∈ S, ∃ r ∈ R, c n = r ∨ p3_val AM (i₁ (c n - r)) ≠ p3_val AM (x₁ - i₁ r) :=
        fun n hn => Classical.byContradiction fun h => hall ⟨n, hn, fun r hr =>
          ⟨fun e => h ⟨r, hr, Or.inl e⟩, Classical.not_not.mp fun ne => h ⟨r, hr, Or.inr ne⟩⟩⟩
      let f (n : ℕ) : L := if h : n ∈ S then (hbad n h).choose else 0
      have hfR : Set.MapsTo f S R := fun n hn => by
        have hn' : n ∈ S := hn; change f n ∈ R; dsimp only [f]
        rw [dif_pos hn']; exact (hbad n hn').choose_spec.1
      have hsp : ∀ {n} (hn : n ∈ S),
          c n = f n ∨ p3_val AM (i₁ (c n - f n)) ≠ p3_val AM (x₁ - i₁ (f n)) := fun {_} hn => by
        simp only [f, dif_pos hn]; exact (hbad _ hn).choose_spec.2
      have hle := Finset.card_le_card_of_injOn f hfR fun n₁ h₁ n₂ h₂ he =>
        Classical.byContradiction fun hne => (lt_or_gt_of_ne hne).elim
          (fun h => (hgood _ (hfR h₁) (Finset.mem_Ico.mp h₁).1 h).elim
            (· (hsp h₁)) (· (he ▸ hsp h₂)))
          (fun h => (hgood _ (hfR h₂) (Finset.mem_Ico.mp h₂).1 h).elim
            (· (hsp h₂)) (· (he.symm ▸ hsp h₁)))
      simp [S] at hle
    rcases hexn with ⟨n, _, hn⟩
    refine hfromL (c n) (fun P hP => ⟨fun h => by simp [(hP0 hP).mp h], fun h => (hP0 hP).mpr
      (Classical.byContradiction fun hp => mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)
        (Multiset.prod_ne_zero fun hm => by
          rcases Multiset.mem_map.mp hm with ⟨r, hr, he⟩
          exact (hn r (hmemR hP r hr)).1 (sub_eq_zero.mp he))
        (by have hf := hfac (RingHom.id L) (c n) P
            simp only [Polynomial.map_id, RingHom.id_apply] at hf; rwa [← hf]))⟩)
      fun P hP hne => by
        have hp := mt (hP0 hP).mpr hne; have hlc := h1z (Polynomial.leadingCoeff_ne_zero.mpr hp)
        have p1 := p3_val_mprod AM (P.roots.map fun r => x₁ - i₁ r) fun z hz => by
          rcases Multiset.mem_map.mp hz with ⟨r, hr, rfl⟩; exact hmiss r (hmemR hP r hr)
        have p2 := p3_val_mprod AM (P.roots.map fun r => i₁ (c n - r)) fun z hz => by
          rcases Multiset.mem_map.mp hz with ⟨r, hr, rfl⟩
          exact h1z (sub_ne_zero.mpr (hn r (hmemR hP r hr)).1)
        have e2 : i₁ (P.eval (c n)) =
            i₁ P.leadingCoeff * (P.roots.map fun r => i₁ (c n - r)).prod :=
          by simpa [Polynomial.map_id, map_multiset_prod, Multiset.map_map] using
            congr_arg i₁ (hfac (RingHom.id L) (c n) P)
        rw [hfac i₁ x₁ P, e2, p3_val_mul AM hlc p1.1, p3_val_mul AM hlc p2.1, p1.2, p2.2,
          Multiset.map_map, Multiset.map_map]
        exact congr_arg _ (congr_arg Multiset.sum (Multiset.map_congr rfl fun r hr =>
          ((hn r (hmemR hP r hr)).2).symm))
  · let Γ₀ : AddSubgroup (p3_VGrp AM) :=
      { carrier := {g | ∃ a : L, a ≠ 0 ∧ p3_val AM (i₁ a) = g}
        zero_mem' := ⟨1, one_ne_zero, by rw [map_one, p3_val_one]⟩
        add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, mul_ne_zero ha hb, by
          rw [map_mul, p3_val_mul AM (h1z ha) (h1z hb)]⟩
        neg_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, inv_ne_zero ha, by
          rw [map_inv₀, p3_val_inv AM (h1z ha)]⟩ }
    have hdiv₀ : ∀ (g : Γ₀) (n : ℕ), 0 < n → ∃ h : Γ₀, n • h = g := fun g n hn => by
      rcases g.2 with ⟨a, ha, hg⟩; rcases IsAlgClosed.exists_pow_nat_eq a hn with ⟨b, rfl⟩
      have hb : b ≠ 0 := fun h => ha (by simp [h, hn.ne'])
      exact ⟨⟨_, b, hb, rfl⟩, Subtype.ext (by
        change n • p3_val AM (i₁ b) = g; rw [← hg, map_pow, p3_val_pow AM (h1z hb)])⟩
    let j₁ : Γ₀ →+ p3_VGrp AM := Γ₀.subtype
    let j₂ : Γ₀ →+ p3_VGrp AN :=
      { toFun := fun g => p3_val AN (i₂ g.2.choose)
        map_zero' := by
          rcases (0 : Γ₀).2.choose_spec with ⟨ha, h0⟩
          have h1 := hvle ha one_ne_zero; have h2 := hvle one_ne_zero ha
          simp only [map_one, p3_val_one] at h1 h2
          exact le_antisymm (h1.mp h0.le) (h2.mp h0.ge)
        map_add' := fun g h => by
          rcases g.2.choose_spec with ⟨ha, ea⟩; rcases h.2.choose_spec with ⟨hb, eb⟩
          rcases (g + h).2.choose_spec with ⟨hc, ec⟩
          have he : p3_val AM (i₁ (g + h).2.choose) = p3_val AM (i₁ (g.2.choose * h.2.choose)) := by
            rw [map_mul, p3_val_mul AM (h1z ha) (h1z hb), ea, eb, ec]; rfl
          rw [← p3_val_mul AN (h2z ha) (h2z hb), ← map_mul]
          exact le_antisymm ((hvle hc (mul_ne_zero ha hb)).mp he.le)
            ((hvle (mul_ne_zero ha hb) hc).mp he.ge) }
    have hjord : ∀ g h : Γ₀, j₁ g < j₁ h ↔ j₂ g < j₂ h := fun g h => by
      rcases g.2.choose_spec with ⟨ha, ea⟩; rcases h.2.choose_spec with ⟨hb, eb⟩
      change g.1 < h.1 ↔ _; rw [← ea, ← eb]; exact hvlt ha hb
    have hjcp : ∀ g h : Γ₀, (p3_valDOAG AM).cpre (j₁ g) (j₁ h) ↔
        (p3_valDOAG AN).cpre (j₂ g) (j₂ h) := fun g h => by
      rcases g.2.choose_spec with ⟨ha, ea⟩; rcases h.2.choose_spec with ⟨hb, eb⟩
      change (p3_valDOAG AM).cpre g.1 h.1 ↔ _; rw [← ea, ← eb]; exact hcpL ha hb
    let mkG (a : L) (ha : a ≠ 0) : Γ₀ := ⟨p3_val AM (i₁ a), a, ha, rfl⟩
    have hj2m : ∀ (a : L) (ha : a ≠ 0), j₂ (mkG a ha) = p3_val AN (i₂ a) := fun a ha => by
      rcases (mkG a ha).2.choose_spec with ⟨hb, eb⟩
      exact le_antisymm ((hvle hb ha).mp eb.le) ((hvle ha hb).mp eb.ge)
    let γ₁ := p3_val AM (x₁ - i₁ r₀)
    let isLo (r : L) : Prop := r ≠ r₀ ∧ p3_val AM (i₁ (r - r₀)) < γ₁
    let _ : DecidablePred isLo := fun _ => Classical.propDecidable _
    have hsp : ∀ r ∈ R, isLo r ∨ r = r₀ ∨ γ₁ < p3_val AM (i₁ (r - r₀)) := fun r hr =>
      (eq_or_ne r r₀).elim (fun e => Or.inr (Or.inl e)) fun ne =>
        (lt_or_gt_of_ne fun he => htie ⟨r, hr, ne, he.symm⟩).imp (⟨ne, ·⟩) Or.inr
    let cst (P : Polynomial L) : L :=
      if P = 0 then 1 else P.leadingCoeff * ((P.roots.filter isLo).map fun r => r₀ - r).prod
    have hcst : ∀ P, cst P ≠ 0 := fun P => by
      by_cases hP : P = 0; · simp [cst, hP]
      simp only [cst, if_neg hP]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (Multiset.prod_ne_zero fun hm => by
        rcases Multiset.mem_map.mp hm with ⟨r, hr, he⟩
        exact (Multiset.mem_filter.mp hr).2.1 (sub_eq_zero.mp he).symm)
    let lin (P : Polynomial L) : ℤ × Γ₀ :=
      (((P.roots.filter (¬ isLo ·)).card : ℤ), mkG (cst P) (hcst P))
    have hlin : ∀ {K : Type} [spineLang.Structure K] [Field K] (A : p3_SpineAx K)
        (i : L →+* K) (j : Γ₀ →+ p3_VGrp A),
        (∀ (a : L) (ha : a ≠ 0), j (mkG a ha) = p3_val A (i a)) → ∀ d : K, d ≠ 0 →
        (∀ r ∈ R, isLo r → p3_val A (i (r - r₀)) < p3_val A d) →
        (∀ r ∈ R, ¬ isLo r → r ≠ r₀ → p3_val A d < p3_val A (i (r - r₀))) →
        ∀ {P}, P ∈ qs → P ≠ 0 → (P.map i).eval (i r₀ + d) ≠ 0 ∧
          p3_val A ((P.map i).eval (i r₀ + d)) = (lin P).1 • p3_val A d + j (lin P).2 :=
      fun {_ _ _} A i j hjm d hd hlo hhi {P} hP hP0 => by
        have hrf : ∀ r ∈ P.roots, i r₀ + d - i r ≠ 0 ∧ p3_val A (i r₀ + d - i r) =
            if isLo r then p3_val A (i (r₀ - r)) else p3_val A d := fun r hr => by
          by_cases hl : isLo r
          · rw [if_pos hl, show i r₀ + d - i r = i (r₀ - r) + d by rw [map_sub]; ring]
            exact p3_val_add_lt A ((map_ne_zero i).mpr (sub_ne_zero.mpr hl.1.symm)) hd (by
              rw [show r₀ - r = -(r - r₀) by ring, map_neg, p3_val_neg]
              exact hlo r (hmemR hP r hr) hl)
          · rw [if_neg hl]; by_cases hrr : r = r₀; · subst hrr; simp [hd]
            rw [show i r₀ + d - i r = d + i (r₀ - r) by rw [map_sub]; ring]
            exact p3_val_add_lt A hd ((map_ne_zero i).mpr (sub_ne_zero.mpr (Ne.symm hrr))) (by
              rw [show r₀ - r = -(r - r₀) by ring, map_neg, p3_val_neg]
              exact hhi r (hmemR hP r hr) hl hrr)
        have mp := p3_val_mprod A (P.roots.map fun r => i r₀ + d - i r) fun z hz => by
          rcases Multiset.mem_map.mp hz with ⟨r, hr, rfl⟩; exact (hrf r hr).1
        have hlc := (map_ne_zero i).mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
        refine ⟨hfac i (i r₀ + d) P ▸ mul_ne_zero hlc mp.1, ?_⟩
        rw [hfac i (i r₀ + d) P, p3_val_mul A hlc mp.1, mp.2, Multiset.map_map]
        have hsum : (P.roots.map fun r => p3_val A (i r₀ + d - i r)).sum =
            (((P.roots.filter isLo).map fun r => i (r₀ - r)).map (p3_val A)).sum +
            (P.roots.filter (¬ isLo ·)).card • p3_val A d := by
          conv_lhs => rw [(Multiset.filter_add_not isLo P.roots).symm,
            Multiset.map_add, Multiset.sum_add]
          refine congr_arg₂ _ ?_ ?_
          · rw [Multiset.map_map]; exact congr_arg Multiset.sum (Multiset.map_congr rfl fun r hr =>
              by dsimp; rw [(hrf r (Multiset.mem_of_mem_filter hr)).2,
                   if_pos (Multiset.mem_filter.mp hr).2])
          · rw [Multiset.map_congr rfl fun r hr => by
              rw [(hrf r (Multiset.mem_of_mem_filter hr)).2, if_neg (Multiset.mem_filter.mp hr).2],
              Multiset.map_const', Multiset.sum_replicate]
        have mp2 := p3_val_mprod A ((P.roots.filter isLo).map fun r => i (r₀ - r)) fun z hz => by
          rcases Multiset.mem_map.mp hz with ⟨r, hr, rfl⟩
          exact (map_ne_zero i).mpr (sub_ne_zero.mpr (Multiset.mem_filter.mp hr).2.1.symm)
        simp only [lin, hjm, cst, if_neg hP0, map_mul, map_multiset_prod, natCast_zsmul,
          Function.comp_def]
        rw [hsum, p3_val_mul A hlc (by simpa [Multiset.map_map] using mp2.1)]
        have em := mp2.2; simp only [Multiset.map_map, Function.comp_def] at em ⊢; rw [em]; abel
    have h1lo : ∀ r ∈ R, isLo r → p3_val AM (i₁ (r - r₀)) < γ₁ := fun _ _ h => h.2
    have h1hi : ∀ r ∈ R, ¬ isLo r → r ≠ r₀ → γ₁ < p3_val AM (i₁ (r - r₀)) := fun r hr hl ne =>
      ((hsp r hr).resolve_left hl).resolve_left ne
    let evA {Γ : Type} [AddCommGroup Γ] (j : Γ₀ →+ Γ) (γ : Γ) (u : ℤ × Γ₀) : Γ := u.1 • γ + j u.2
    let subA (u w : ℤ × Γ₀) : ℤ × Γ₀ := (u.1 - w.1, u.2 - w.2)
    have hsbA : ∀ {Γ : Type} [AddCommGroup Γ] (j : Γ₀ →+ Γ) (γ : Γ) (u w : ℤ × Γ₀),
        evA j γ (subA u w) = evA j γ u - evA j γ w := fun {_ _} _ _ _ _ => by
      dsimp only [evA, subA]; rw [sub_zsmul, map_sub]; abel
    let nz := qs.filter (· ≠ 0)
    let prs := nz.flatMap fun a => nz.map fun b => subA (lin a) (lin b)
    let al2 := prs.flatMap fun u => prs.map fun w => (u, w)
    let dEq : DecidablePred (fun q : (ℤ × Γ₀) × (ℤ × Γ₀) => evA j₁ γ₁ q.1 = evA j₁ γ₁ q.2) :=
      fun _ => Classical.propDecidable _
    let dLt : DecidablePred (fun q : (ℤ × Γ₀) × (ℤ × Γ₀) => evA j₁ γ₁ q.1 < evA j₁ γ₁ q.2) :=
      fun _ => Classical.propDecidable _
    let dCp (q : (ℤ × Γ₀) × (ℤ × Γ₀)) :=
      Classical.propDecidable ((p3_valDOAG AM).cpre (evA j₁ γ₁ q.1) (evA j₁ γ₁ q.2))
    have hcpB : ∃ f : (ℤ × Γ₀) × (ℤ × Γ₀) → Bool, ∀ q, f q = true ↔
        (p3_valDOAG AM).cpre (evA j₁ γ₁ q.1) (evA j₁ γ₁ q.2) :=
      ⟨fun q => @ite _ _ (dCp q) true false,
        fun q => by cases dCp q with | isTrue h => simp [h] | isFalse h => simp [h]⟩
    rcases hcpB with ⟨cpB, hcpB⟩
    let posL : List (ℤ × Γ₀) := (R.filter isLo).toList.pmap
      (fun r hr => (1, -mkG (r - r₀) (sub_ne_zero.mpr hr)))
      fun _ hr => (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).2.1
    let hiL : List (ℤ × Γ₀) := ((R.erase r₀).filter (¬ isLo ·)).toList.pmap
      (fun r hr => (1, -mkG (r - r₀) (sub_ne_zero.mpr hr)))
      fun _ hr => (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).1).1
    rcases p3_doagPre_system_transfer hdiv₀ (p3_valDOAG AM) (p3_valDOAG AN) j₁ j₂ hjord hjcp
      ((al2.filter fun q => evA j₁ γ₁ q.1 = evA j₁ γ₁ q.2).map fun q => subA q.1 q.2)
      (hiL ++ (al2.filter fun q => evA j₁ γ₁ q.1 < evA j₁ γ₁ q.2).map fun q => subA q.1 q.2) posL
      (al2.filter cpB) (al2.filter fun q => !cpB q) γ₁
      (by intro _ h; rcases List.mem_map.mp h with ⟨q, hq, rfl⟩
          change evA j₁ γ₁ (subA q.1 q.2) = 0; rw [hsbA, sub_eq_zero]
          exact of_decide_eq_true (List.mem_filter.mp hq).2)
      (by intro _ h; rcases List.mem_append.mp h with h | h
          · rcases List.mem_pmap.mp h with ⟨r, hr, rfl⟩
            rcases Finset.mem_filter.mp (Finset.mem_toList.mp hr) with ⟨hre, hnl⟩
            rcases Finset.mem_erase.mp hre with ⟨ne, hrR⟩
            simp only [one_zsmul, map_neg]; exact sub_neg.mpr (h1hi r hrR hnl ne)
          · rcases List.mem_map.mp h with ⟨q, hq, rfl⟩
            change evA j₁ γ₁ (subA q.1 q.2) < 0; rw [hsbA, sub_lt_zero]
            exact of_decide_eq_true (List.mem_filter.mp hq).2)
      (by intro _ h; rcases List.mem_pmap.mp h with ⟨r, hr, rfl⟩
          simp only [one_zsmul, map_neg]
          exact sub_pos.mpr (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).2.2)
      (fun q h => (hcpB q).mp (List.mem_filter.mp h).2)
      (fun q h hc => by have e := (List.mem_filter.mp h).2; rw [(hcpB q).mpr hc] at e; cases e)
      with ⟨γ₂, he2, hl2, hp2, hc2, hnc2⟩
    rcases p3_val_surj AN γ₂ with ⟨d₂, hd₂, rfl⟩
    have h2lo : ∀ r ∈ R, isLo r → p3_val AN (i₂ (r - r₀)) < p3_val AN d₂ := fun r hr hl => by
      have := hp2 _ (List.mem_pmap.mpr
        ⟨r, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hr, hl⟩), rfl⟩)
      simp only [one_zsmul, map_neg, hj2m] at this; exact sub_pos.mp this
    have h2hi : ∀ r ∈ R, ¬ isLo r → r ≠ r₀ → p3_val AN d₂ < p3_val AN (i₂ (r - r₀)) :=
      fun r hr hl ne => by
        have := hl2 _ (List.mem_append_left _ (List.mem_pmap.mpr ⟨r, Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne, hr⟩, hl⟩), rfl⟩))
        simp only [one_zsmul, map_neg, hj2m] at this; exact sub_neg.mp this
    have h2l : ∀ {P}, P ∈ qs → P ≠ 0 → p3_val AN ((P.map i₂).eval (i₂ r₀ + d₂)) =
        evA j₂ (p3_val AN d₂) (lin P) := fun {_} hP hn =>
      (hlin AN i₂ j₂ hj2m d₂ hd₂ h2lo h2hi hP hn).2
    refine ⟨i₂ r₀ + d₂, fun P hP => ⟨fun h => by simp [(hP0 hP).mp h], fun h => (hP0 hP).mpr
        (Classical.byContradiction fun hn => (hlin AN i₂ j₂ hj2m d₂ hd₂ h2lo h2hi hP hn).1 h)⟩,
      fun a ha b hb c hc d hd ha1 hb1 hc1 hd1 => ?_⟩
    have hna := mt (hP0 ha).mpr ha1; have hnb := mt (hP0 hb).mpr hb1
    have hnc := mt (hP0 hc).mpr hc1; have hnd := mt (hP0 hd).mpr hd1
    have h1l : ∀ {P}, P ∈ qs → P ≠ 0 → p3_val AM ((P.map i₁).eval x₁) = evA j₁ γ₁ (lin P) :=
      fun {_} hP hn => by simpa using
        (hlin AM i₁ j₁ (fun _ _ => rfl) (x₁ - i₁ r₀) (hmiss r₀ hr₀) h1lo h1hi hP hn).2
    have hmp : ∀ {P Q}, P ∈ qs → Q ∈ qs → P ≠ 0 → Q ≠ 0 → subA (lin P) (lin Q) ∈ prs :=
      fun {_ _} hP hQ h1 h2 => List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hP, by simp [h1]⟩,
        List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hQ, by simp [h2]⟩, rfl⟩⟩
    let u := subA (lin a) (lin b); let w := subA (lin c) (lin d)
    have hma : (u, w) ∈ al2 := List.mem_flatMap.mpr
      ⟨u, hmp ha hb hna hnb, List.mem_map.mpr ⟨w, hmp hc hd hnc hnd, rfl⟩⟩
    have hma' : (w, u) ∈ al2 := List.mem_flatMap.mpr
      ⟨w, hmp hc hd hnc hnd, List.mem_map.mpr ⟨u, hmp ha hb hna hnb, rfl⟩⟩
    rw [h1l ha hna, h1l hb hnb, h1l hc hnc, h1l hd hnd,
      h2l ha hna, h2l hb hnb, h2l hc hnc, h2l hd hnd]
    change (evA j₁ γ₁ _ - evA j₁ γ₁ _ ≤ evA j₁ γ₁ _ - evA j₁ γ₁ _ ↔
      evA j₂ _ _ - evA j₂ _ _ ≤ evA j₂ _ _ - evA j₂ _ _) ∧ _
    simp only [← hsbA]; refine ⟨?_, ?_⟩
    · rcases lt_trichotomy (evA j₁ γ₁ u) (evA j₁ γ₁ w) with h | h | h
      · have h' : evA j₂ _ (subA u w) < 0 := hl2 _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨hma, @decide_eq_true _ (dLt (u, w)) h⟩)))
        rw [hsbA] at h'; exact iff_of_true h.le (sub_lt_zero.mp h').le
      · have h' : evA j₂ _ (subA u w) = 0 := he2 _
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨hma, @decide_eq_true _ (dEq (u, w)) h⟩))
        rw [hsbA] at h'; exact iff_of_true h.le (sub_eq_zero.mp h').le
      · have h' : evA j₂ _ (subA w u) < 0 := hl2 _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨hma', @decide_eq_true _ (dLt (w, u)) h⟩)))
        rw [hsbA] at h'; exact iff_of_false h.not_ge (sub_lt_zero.mp h').not_ge
    · have hcM : cpB (u, w) = true ∨ cpB (u, w) = false := (cpB (u, w)).eq_false_or_eq_true
      refine hcM.elim (fun e => iff_of_true ((hcpB (u, w)).mp e)
        (hc2 (u, w) (List.mem_filter.mpr ⟨hma, e⟩))) fun e =>
        iff_of_false (fun h => by rw [(hcpB (u, w)).mpr h] at e; cases e)
          (hnc2 (u, w) (List.mem_filter.mpr ⟨hma, by rw [e]; rfl⟩))

private def p3_invLang : Language.{0, 0} where
  Functions | 1 => Unit | _ => Empty
  Relations _ := Empty

private abbrev p3_spInvLang : Language.{0, 0} := spineLang.sum p3_invLang
private def p3_spInvInl : spineLang →ᴸ p3_spInvLang := LHom.sumInl

private def p3_invAxioms : p3_spInvLang.Theory :=
  let z0 : ∀ {n}, p3_spInvLang.Term (Empty ⊕ Fin n) :=
    Term.func (Sum.inl (Sum.inl Ring.zeroFunc)) Fin.elim0
  let o1 : ∀ {n}, p3_spInvLang.Term (Empty ⊕ Fin n) :=
    Term.func (Sum.inl (Sum.inl Ring.oneFunc)) Fin.elim0
  let invT : ∀ {n}, p3_spInvLang.Term (Empty ⊕ Fin n) → p3_spInvLang.Term (Empty ⊕ Fin n) :=
    Functions.apply₁ (Sum.inr ())
  let v0 : p3_spInvLang.Term (Empty ⊕ Fin 1) := Term.var (Sum.inr 0)
  {(invT z0).bdEqual z0, ((v0.bdEqual z0).not.imp
    ((Functions.apply₂ (Sum.inl (Sum.inl Ring.mulFunc)) v0 (invT v0)).bdEqual o1)).alls}

private noncomputable def p3_spInvTheory : p3_spInvLang.Theory :=
  p3_spInvInl.onTheory spineACVFTheory ∪ p3_invAxioms

private def p3_IsQF : ∀ {n : ℕ}, p3_spInvLang.BoundedFormula Empty n → Prop
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => True
  | _, .imp f₁ f₂ => p3_IsQF f₁ ∧ p3_IsQF f₂
  | _, .all _ => False

private noncomputable abbrev p3_invStruct (M : Type*) [Field M] : p3_invLang.Structure M where
  funMap {k} f xs := match k, f with | 1, () => (xs 0)⁻¹ | 0, e | _ + 2, e => e.elim
  RelMap {_} r _ := r.elim

private lemma p3_spInv_unpack (M : Type*) [p3_spInvLang.Structure M]
    (hM : p3_spInvTheory.Model M) :
    let _ : spineLang.Structure M := p3_spInvInl.reduct M
    ∃ (hF : Field M), @p3_SpineAx M _ hF ∧ ∀ x : M,
      Structure.funMap (L := p3_spInvLang) (n := 1) (Sum.inr ()) ![x] = @Inv.inv M hF.toInv x := by
  let _ : spineLang.Structure M := p3_spInvInl.reduct M
  have hsp := (LHom.onTheory_model p3_spInvInl spineACVFTheory).mp (hM.mono Set.subset_union_left)
  rcases p3_field_of_model M hsp with ⟨hF, hc, _, _⟩; let _ : Field M := hF
  have hz := hM.realize_of_mem _ (Set.mem_union_right _ (Set.mem_insert _ _))
  have hm := hM.realize_of_mem _ (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl))
  refine ⟨hF, p3_spineAx_of_model hc hsp, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; change Structure.funMap (L := p3_spInvLang) (n := 1) (Sum.inr ()) _ =
      Structure.funMap (L := spineLang) (Sum.inl Ring.zeroFunc) _ at hz
    rw [hc.2.2.2.1, show (fun i : Fin 1 => _) = ![(0 : M)] from
      funext fun i => by fin_cases i; exact hc.2.2.2.1 _] at hz; rw [hz, inv_zero]
  · have hmx := (BoundedFormula.realize_alls.mp hm) ![x] (by
      change x ≠ Structure.funMap (L := spineLang) (Sum.inl Ring.zeroFunc) _; rwa [hc.2.2.2.1])
    change Structure.funMap (L := spineLang) (Sum.inl Ring.mulFunc) _ =
      Structure.funMap (L := spineLang) (Sum.inl Ring.oneFunc) _ at hmx
    rw [hc.2.1, hc.2.2.2.2] at hmx
    exact mul_left_cancel₀ hx (((congr_arg (x * ·) (congr_arg _
      (funext fun j => by fin_cases j; rfl))).symm.trans hmx).trans (mul_inv_cancel₀ hx).symm)

private lemma p3_spInv_hull {n : ℕ} {M N : Type} [p3_spInvLang.Structure M]
    [p3_spInvLang.Structure N] [Field M] [Field N]
    (AM : @p3_SpineAx M (p3_spInvInl.reduct M) _) (AN : @p3_SpineAx N (p3_spInvInl.reduct N) _)
    (hinvM : ∀ x : M, Structure.funMap (L := p3_spInvLang) (n := 1) (Sum.inr ()) ![x] = x⁻¹)
    (xs : Fin n → M) (ys : Fin n → N)
    (hqf : ∀ α : p3_spInvLang.BoundedFormula Empty n, p3_IsQF α →
      (α.Realize default xs ↔ α.Realize default ys)) :
    let _ : spineLang.Structure M := p3_spInvInl.reduct M
    let _ : spineLang.Structure N := p3_spInvInl.reduct N
    ∃ (L : Type) (hFL : Field L), @IsAlgClosed L hFL ∧
      ∃ (i₁ : @RingHom L M hFL.toNonAssocSemiring _) (i₂ : @RingHom L N hFL.toNonAssocSemiring _),
        (∀ j : Fin n, ∃ c : L, i₁ c = xs j ∧ i₂ c = ys j) ∧
        (∀ a b : L, spineVdiv (i₁ a) (i₁ b) ↔ spineVdiv (i₂ a) (i₂ b)) ∧
        (∀ a b : L, spineCdom (i₁ a) (i₁ b) ↔ spineCdom (i₂ a) (i₂ b)) := by
  let _ : spineLang.Structure M := p3_spInvInl.reduct M
  let _ : spineLang.Structure N := p3_spInvInl.reduct N
  let evM (t : p3_spInvLang.Term (Empty ⊕ Fin n)) : M := t.realize (Sum.elim default xs)
  let evN (t : p3_spInvLang.Term (Empty ⊕ Fin n)) : N := t.realize (Sum.elim default ys)
  have heqT : ∀ a b, evM a = evM b ↔ evN a = evN b := fun a b => hqf (a.bdEqual b) trivial
  have hrelT : ∀ (b : Bool) (t₁ t₂ : p3_spInvLang.Term (Empty ⊕ Fin n)),
      Structure.RelMap (L := spineLang) (n := 2) (Sum.inr b) ![evM t₁, evM t₂] ↔
      Structure.RelMap (L := spineLang) (n := 2) (Sum.inr b) ![evN t₁, evN t₂] := fun b t₁ t₂ => by
    have h := hqf (Relations.boundedFormula₂
      (Sum.inl (Sum.inr (b : spineExtLang.Relations 2))) t₁ t₂) trivial
    change Structure.RelMap (L := p3_spInvLang) (n := 2) (Sum.inl (Sum.inr b)) _ ↔
      Structure.RelMap (L := p3_spInvLang) (n := 2) (Sum.inl (Sum.inr b)) _ at h
    rwa [show (fun i : Fin 2 => (![t₁, t₂] i).realize (Sum.elim default xs)) = ![evM t₁, evM t₂]
        from funext fun i => by fin_cases i <;> rfl,
      show (fun i : Fin 2 => (![t₁, t₂] i).realize (Sum.elim default ys)) = ![evN t₁, evN t₂]
        from funext fun i => by fin_cases i <;> rfl] at h
  let zT : p3_spInvLang.Term (Empty ⊕ Fin n) :=
    Term.func (Sum.inl (Sum.inl Ring.zeroFunc)) Fin.elim0
  let oT : p3_spInvLang.Term (Empty ⊕ Fin n) :=
    Term.func (Sum.inl (Sum.inl Ring.oneFunc)) Fin.elim0
  let addT := Functions.apply₂ (L := p3_spInvLang) (α := Empty ⊕ Fin n)
    (Sum.inl (Sum.inl Ring.addFunc))
  let mulT := Functions.apply₂ (L := p3_spInvLang) (α := Empty ⊕ Fin n)
    (Sum.inl (Sum.inl Ring.mulFunc))
  let KM : Subfield M :=
    { carrier := Set.range evM, zero_mem' := ⟨zT, AM.compat.2.2.2.1 _⟩
      one_mem' := ⟨oT, AM.compat.2.2.2.2 _⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨addT a b, AM.compat.1 _⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨mulT a b, AM.compat.2.1 _⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact
        ⟨Functions.apply₁ (Sum.inl (Sum.inl Ring.negFunc)) a, AM.compat.2.2.1 _⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact
        ⟨Functions.apply₁ (Sum.inr (() : p3_invLang.Functions 1)) a,
          (congr_arg _ (funext fun i => by fin_cases i; rfl)).trans (hinvM _)⟩ }
  let σ₀ : KM →+* N :=
    { toFun := fun k => evN k.2.choose
      map_zero' := ((heqT _ zT).mp ((0 : KM).2.choose_spec.trans
        (AM.compat.2.2.2.1 _).symm)).trans (AN.compat.2.2.2.1 _)
      map_one' := ((heqT _ oT).mp ((1 : KM).2.choose_spec.trans
        (AM.compat.2.2.2.2 _).symm)).trans (AN.compat.2.2.2.2 _)
      map_add' := fun a b => ((heqT _ (addT a.2.choose b.2.choose)).mp (by
        rw [(a + b).2.choose_spec, show evM (addT a.2.choose b.2.choose) =
          evM a.2.choose + evM b.2.choose from AM.compat.1 _, a.2.choose_spec, b.2.choose_spec]
        rfl)).trans (AN.compat.1 _)
      map_mul' := fun a b => ((heqT _ (mulT a.2.choose b.2.choose)).mp (by
        rw [(a * b).2.choose_spec, show evM (mulT a.2.choose b.2.choose) =
          evM a.2.choose * evM b.2.choose from AM.compat.2.1 _, a.2.choose_spec, b.2.choose_spec]
        rfl)).trans (AN.compat.2.1 _) }
  have _ := AM.charZero; have _ := AM.algClosed; have _ := AN.algClosed
  have _ := KM.subtype.charZero
  let L := AlgebraicClosure KM
  let i₁ : L →+* M := (IsAlgClosed.lift (R := KM) (S := L) (M := M)).toRingHom
  have hi₁ : ∀ k : KM, i₁ (algebraMap KM L k) = k.1 :=
    (IsAlgClosed.lift (R := KM) (S := L) (M := M)).commutes
  let _ : Algebra KM N := σ₀.toAlgebra
  let i₂₀ : L →+* N := (IsAlgClosed.lift (R := KM) (S := L) (M := N)).toRingHom
  have hi₂₀ : ∀ k : KM, i₂₀ (algebraMap KM L k) = σ₀ k :=
    (IsAlgClosed.lift (R := KM) (S := L) (M := N)).commutes
  rcases p3_galois_val_trans ((p3_valSubring AM).comap i₁) ((p3_valSubring AN).comap i₂₀)
    (ValuationSubring.ext_iff.mpr fun k => by
      change spineVdiv 1 (i₁ _) ↔ spineVdiv 1 (i₂₀ _)
      rw [hi₁, hi₂₀, ← σ₀.map_one]; change spineVdiv (1 : KM).1 k.1 ↔ _
      rw [← (1 : KM).2.choose_spec, ← k.2.choose_spec]; exact hrelT false _ _)
    (fun m hm => by
      change spineVdiv 1 (i₁ (algebraMap KM L (m : KM)⁻¹)); rw [hi₁]
      change spineVdiv (1 : M) (m : M)⁻¹
      rw [← p3_val_le_iff AM one_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hm)), p3_val_one,
        p3_val_inv AM (Nat.cast_ne_zero.mpr hm), p3_val_nat AM hm, neg_zero]) with ⟨τ, hτ⟩
  let i₂ : L →+* N := i₂₀.comp τ.toRingEquiv.toRingHom
  have hi₂ : ∀ k : KM, i₂ (algebraMap KM L k) = σ₀ k := fun k => by
    change i₂₀ (τ _) = _; rw [τ.commutes, hi₂₀]
  have hvdiv : ∀ a b : L, spineVdiv (i₁ a) (i₁ b) ↔ spineVdiv (i₂ a) (i₂ b) := fun a b => by
    by_cases hb : b = 0; · simp [hb, AM.vdiv_zero, AN.vdiv_zero]
    by_cases ha : a = 0
    · simp [ha, p3_not_zero_vdiv AM ((map_ne_zero i₁).mpr hb),
        p3_not_zero_vdiv AN ((map_ne_zero i₂).mpr hb)]
    have hiff : ∀ {K : Type} [spineLang.Structure K] [Field K] (A : p3_SpineAx K) (i : L →+* K),
        spineVdiv (i a) (i b) ↔ spineVdiv 1 (i (b * a⁻¹)) := fun {_ _ _} A i => by
      have hia := (map_ne_zero i).mpr ha; rw [map_mul, map_inv₀]
      exact ⟨fun h => by simpa [mul_inv_cancel₀ hia] using A.vdiv_mul_r h (i a)⁻¹,
        fun h => by simpa [mul_assoc, inv_mul_cancel₀ hia] using A.vdiv_mul_r h (i a)⟩
    exact (hiff AM i₁).trans ((SetLike.ext_iff.mp hτ.symm (b * a⁻¹)).trans (hiff AN i₂).symm)
  have hpos : ∀ a : L, spineIsPosVal (i₁ a) ↔ spineIsPosVal (i₂ a) := fun a => by
    simp only [spineIsPosVal, ne_eq, map_eq_zero_iff i₁ i₁.injective,
      map_eq_zero_iff i₂ i₂.injective, ← i₁.map_one, ← i₂.map_one, hvdiv]
  have hpow : ∀ {a : L}, spineIsPosVal (i₁ a) → ∃ (m : ℕ) (c : KM), 0 < m ∧ spineIsPosVal c.1 ∧
      spineIsPosVal (σ₀ c) ∧ m • p3_val AM (i₁ a) = p3_val AM c.1 ∧
      m • p3_val AN (i₂ a) = p3_val AN (σ₀ c) := fun {a} hpa => by
    have ha0 : a ≠ 0 := fun h => hpa.1 (by simp [h])
    rcases p3_exists_nsmul_val_base (K := KM) (L := L) (fun z => p3_val AM (i₁ z))
      (fun x y hx hy => by
        rw [map_mul, p3_val_mul AM ((map_ne_zero i₁).mpr hx) ((map_ne_zero i₁).mpr hy)])
      (by rw [map_one, p3_val_one]) (fun _ _ => by rw [map_neg, p3_val_neg])
      (fun x y hx hy hxy => by
        have := p3_val_add AM ((map_ne_zero i₁).mpr hx) ((map_ne_zero i₁).mpr hy)
          (by rw [← map_add]; exact (map_ne_zero i₁).mpr hxy)
        rwa [← map_add] at this)
      ha0 (Algebra.IsAlgebraic.isAlgebraic a) with ⟨m, c, hm, hc0, hmc⟩
    rw [hi₁] at hmc
    have hvl : ∀ {u w : L}, u ≠ 0 → w ≠ 0 →
        (p3_val AM (i₁ u) ≤ p3_val AM (i₁ w) ↔ p3_val AN (i₂ u) ≤ p3_val AN (i₂ w)) :=
      fun {_ _} hu hw => by
        rw [p3_val_le_iff AM ((map_ne_zero i₁).mpr hu) ((map_ne_zero i₁).mpr hw),
        p3_val_le_iff AN ((map_ne_zero i₂).mpr hu) ((map_ne_zero i₂).mpr hw), hvdiv]
    have he1 : p3_val AM (i₁ (a ^ m)) = p3_val AM (i₁ (algebraMap KM L c)) := by
      rw [map_pow, p3_val_pow AM ((map_ne_zero i₁).mpr ha0), hi₁, hmc]
    have hca := (map_ne_zero (algebraMap KM L)).mpr hc0
    have he2 : m • p3_val AN (i₂ a) = p3_val AN (σ₀ c) := by
      have := le_antisymm ((hvl (pow_ne_zero m ha0) hca).mp he1.le)
        ((hvl hca (pow_ne_zero m ha0)).mp he1.ge)
      rwa [map_pow, p3_val_pow AN ((map_ne_zero i₂).mpr ha0), hi₂] at this
    have hc1 : spineIsPosVal c.1 := (p3_val_pos_iff AM _).mp ⟨fun h => hc0 (Subtype.ext h), by
      rw [← hmc]; exact nsmul_pos ((p3_val_pos_iff AM _).mpr hpa).2 hm.ne'⟩
    exact ⟨m, c, hm, hc1,
      by simpa [hi₂] using (hpos (algebraMap KM L c)).mp (by simpa [hi₁] using hc1), hmc, he2⟩
  refine ⟨L, inferInstance, inferInstance, i₁, i₂, fun j => ?_, hvdiv, fun a b => ?_⟩
  · let tj : p3_spInvLang.Term (Empty ⊕ Fin n) := Term.var (Sum.inr j)
    let kj : KM := ⟨xs j, tj, rfl⟩
    exact ⟨algebraMap KM L kj, hi₁ kj, (hi₂ kj).trans ((heqT _ tj).mp kj.2.choose_spec)⟩
  · by_cases hpa : spineIsPosVal (i₁ a) <;> by_cases hpb : spineIsPosVal (i₁ b)
    · rcases hpow hpa with ⟨m₁, c₁, hm₁, hc₁1, hc₁2, e₁1, e₁2⟩
      rcases hpow hpb with ⟨m₂, c₂, hm₂, hc₂1, hc₂2, e₂1, e₂2⟩
      rw [← p3_cpre_val_iff AM hpa hpb, ← p3_cpre_val_iff AN ((hpos a).mp hpa) ((hpos b).mp hpb),
        ← p3_cpre_zsmul_l (p3_valDOAG AM) (Nat.cast_ne_zero.mpr hm₁.ne'),
        ← p3_cpre_zsmul_r (p3_valDOAG AM) (Nat.cast_ne_zero.mpr hm₂.ne'),
        ← p3_cpre_zsmul_l (p3_valDOAG AN) (Nat.cast_ne_zero.mpr hm₁.ne'),
        ← p3_cpre_zsmul_r (p3_valDOAG AN) (Nat.cast_ne_zero.mpr hm₂.ne')]
      simp only [natCast_zsmul, e₁1, e₂1, e₁2, e₂2, p3_cpre_val_iff AM hc₁1 hc₂1,
        p3_cpre_val_iff AN hc₁2 hc₂2]
      exact (show spineCdom c₁.1 c₂.1 ↔ spineCdom (evN c₁.2.choose) (evN c₂.2.choose) by
        conv_lhs => rw [← c₁.2.choose_spec, ← c₂.2.choose_spec]
        exact hrelT true _ _)
    · exact iff_of_false (fun h => hpb (AM.cdom_dom h).2)
        fun h => hpb ((hpos b).mpr (AN.cdom_dom h).2)
    · exact iff_of_false (fun h => hpa (AM.cdom_dom h).1)
        fun h => hpa ((hpos a).mpr (AN.cdom_dom h).1)
    · exact iff_of_false (fun h => hpa (AM.cdom_dom h).1)
        fun h => hpa ((hpos a).mpr (AN.cdom_dom h).1)

private noncomputable def p3_flatTerm {n : ℕ} {L M : Type*} [Field L] [Field M]
    (i₁ : L →+* M) (cs : Fin n → L) (x₁ : M) :
    p3_spInvLang.Term (Empty ⊕ Fin (n + 1)) → Polynomial L × Polynomial L × List (Polynomial L)
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr j) => Fin.lastCases (Polynomial.X, 1, [Polynomial.X, 1])
      (fun k => (Polynomial.C (cs k), 1, [Polynomial.C (cs k), 1])) j
  | .func (Sum.inl (Sum.inl .zero)) _ => (0, 1, [0, 1])
  | .func (Sum.inl (Sum.inl .one)) _ => (1, 1, [1])
  | .func (Sum.inl (Sum.inl .neg)) ts =>
    let r := p3_flatTerm i₁ cs x₁ (ts 0); (-r.1, r.2.1, (-r.1) :: r.2.2)
  | .func (Sum.inl (Sum.inl .add)) ts =>
    let a := p3_flatTerm i₁ cs x₁ (ts 0); let b := p3_flatTerm i₁ cs x₁ (ts 1)
    (a.1 * b.2.1 + b.1 * a.2.1, a.2.1 * b.2.1,
      (a.1 * b.2.1 + b.1 * a.2.1) :: (a.2.1 * b.2.1) :: (a.2.2 ++ b.2.2))
  | .func (Sum.inl (Sum.inl .mul)) ts =>
    let a := p3_flatTerm i₁ cs x₁ (ts 0); let b := p3_flatTerm i₁ cs x₁ (ts 1)
    (a.1 * b.1, a.2.1 * b.2.1, (a.1 * b.1) :: (a.2.1 * b.2.1) :: (a.2.2 ++ b.2.2))
  | .func (Sum.inl (Sum.inr e)) _ | .func (l := 0) (Sum.inr e) _
  | .func (l := _ + 2) (Sum.inr e) _ => e.elim
  | .func (l := 1) (Sum.inr ()) ts =>
    let r := p3_flatTerm i₁ cs x₁ (ts 0)
    @ite _ ((r.1.map i₁).eval x₁ = 0) (Classical.propDecidable _)
      (0, 1, 0 :: 1 :: r.2.2) (r.2.1, r.1, r.2.2)

private lemma p3_flatTerm_eval {n : ℕ} {L M K : Type*} [Field L] [Field M]
    [p3_spInvLang.Structure K] [Field K] (hc : @p3_RingCompat K (p3_spInvInl.reduct K) _)
    (hinv : ∀ z : K, Structure.funMap (L := p3_spInvLang) (n := 1) (Sum.inr ()) ![z] = z⁻¹)
    (i₁ : L →+* M) (cs : Fin n → L) (x₁ : M) (i : L →+* K) (zs : Fin n → K) (x : K)
    (hcs : ∀ k, i (cs k) = zs k) (t : p3_spInvLang.Term (Empty ⊕ Fin (n + 1)))
    (hz : ∀ P ∈ (p3_flatTerm i₁ cs x₁ t).2.2, (P.map i₁).eval x₁ = 0 ↔ (P.map i).eval x = 0) :
    let r := p3_flatTerm i₁ cs x₁ t
    r.1 ∈ r.2.2 ∧ r.2.1 ∈ r.2.2 ∧ (r.2.1.map i₁).eval x₁ ≠ 0 ∧ t.realize
      (Sum.elim default (Fin.snoc zs x)) = (r.1.map i).eval x * ((r.2.1.map i).eval x)⁻¹ := by
  induction t with
  | var v =>
    rcases v with e | j; · exact e.elim
    refine Fin.lastCases ?_ (fun k => ?_) j <;>
      simp [p3_flatTerm, Fin.snoc_last, Fin.snoc_castSucc, hcs]
  | @func k f ts ih =>
    rcases f with (rf | e) | uf
    · cases rf with
      | zero => simp only [p3_flatTerm, List.mem_cons, true_or, or_true, Polynomial.map_one,
          Polynomial.eval_one, ne_eq, one_ne_zero, not_false_eq_true, Polynomial.map_zero,
          Polynomial.eval_zero, zero_mul, true_and]; exact hc.2.2.2.1 _
      | one => simp only [p3_flatTerm, List.mem_singleton, Polynomial.map_one, Polynomial.eval_one,
          ne_eq, one_ne_zero, not_false_eq_true, inv_one, mul_one, true_and]; exact hc.2.2.2.2 _
      | neg =>
        rcases ih 0 fun P hP => hz P (List.mem_cons_of_mem _ hP) with ⟨_, hq, hq1, he⟩
        refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ hq, hq1, ?_⟩
        simp only [p3_flatTerm, Term.realize, Polynomial.map_neg, Polynomial.eval_neg, neg_mul]
        exact (hc.2.2.1 _).trans (congr_arg Neg.neg he)
      | add =>
        rcases ih 0 fun P h => hz P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ h))) with ⟨_, hqa, hqa1, hea⟩
        rcases ih 1 fun P h => hz P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ h))) with ⟨_, hqb, hqb1, heb⟩
        have hqai := mt (hz _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ hqa)))).mpr hqa1
        have hqbi := mt (hz _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ hqb)))).mpr hqb1
        refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
          by change (Polynomial.map i₁ (_ * _)).eval x₁ ≠ 0
             rw [Polynomial.map_mul, Polynomial.eval_mul]; exact mul_ne_zero hqa1 hqb1, ?_⟩
        simp only [p3_flatTerm, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
          Polynomial.eval_mul]; exact (hc.1 _).trans (by rw [hea, heb]; field_simp)
      | mul =>
        rcases ih 0 fun P h => hz P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ h))) with ⟨_, _, hqa1, hea⟩
        rcases ih 1 fun P h => hz P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ h))) with ⟨_, _, hqb1, heb⟩
        refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
          by change (Polynomial.map i₁ (_ * _)).eval x₁ ≠ 0
             rw [Polynomial.map_mul, Polynomial.eval_mul]; exact mul_ne_zero hqa1 hqb1, ?_⟩
        simp only [p3_flatTerm, Polynomial.map_mul, Polynomial.eval_mul]
        exact (hc.2.1 _).trans (by rw [hea, heb, mul_inv]; ring)
    · exact e.elim
    · match k, uf with
      | 0, e | _ + 2, e => exact e.elim
      | 1, () =>
        have hsb : ∀ P ∈ (p3_flatTerm i₁ cs x₁ (ts 0)).2.2,
            P ∈ (p3_flatTerm i₁ cs x₁ (.func (l := 1) (Sum.inr ()) ts)).2.2 := fun P h => by
          dsimp only [p3_flatTerm]; split_ifs
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          · exact h
        rcases ih 0 fun P h => hz P (hsb P h) with ⟨hp, hq, _, he⟩
        have hfn : (Term.func (L := p3_spInvLang) (l := 1) (Sum.inr ()) ts).realize
            (Sum.elim default (Fin.snoc zs x)) =
            ((ts 0).realize (Sum.elim default (Fin.snoc zs x)))⁻¹ :=
          (congr_arg _ (funext fun j => by fin_cases j; rfl)).trans (hinv _)
        dsimp only [p3_flatTerm]; split_ifs with h0
        · refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, by simp, ?_⟩
          rw [hfn, he, (hz _ (hsb _ hp)).mp h0]; simp
        · exact ⟨hq, hp, h0, by rw [hfn, he, mul_inv, inv_inv, mul_comm]⟩

private noncomputable def p3_qfPolys {n : ℕ} {L M : Type*} [Field L] [Field M]
    (i₁ : L →+* M) (cs : Fin n → L) (x₁ : M) :
    p3_spInvLang.BoundedFormula Empty (n + 1) → List (Polynomial L)
  | .falsum | .all _ => []
  | .equal t₁ t₂ =>
    let a := p3_flatTerm i₁ cs x₁ t₁; let b := p3_flatTerm i₁ cs x₁ t₂
    (a.1 * b.2.1 - b.1 * a.2.1) :: (a.2.2 ++ b.2.2)
  | .rel (l := 2) _ ts =>
    (p3_flatTerm i₁ cs x₁ (ts 0)).2.2 ++ (p3_flatTerm i₁ cs x₁ (ts 1)).2.2
  | .rel (l := 0) _ _ | .rel (l := 1) _ _ | .rel (l := _ + 3) _ _ => []
  | .imp f₁ f₂ => p3_qfPolys i₁ cs x₁ f₁ ++ p3_qfPolys i₁ cs x₁ f₂

private lemma p3_spInv_exists_qf_transfer {n : ℕ} {M N : Type}
    [p3_spInvLang.Structure M] [p3_spInvLang.Structure N]
    (hM : p3_spInvTheory.Model M) (hN : p3_spInvTheory.Model N) (xs : Fin n → M) (ys : Fin n → N)
    (hqf : ∀ α : p3_spInvLang.BoundedFormula Empty n, p3_IsQF α →
      (α.Realize default xs ↔ α.Realize default ys))
    (θ : p3_spInvLang.BoundedFormula Empty (n + 1)) (hθ : p3_IsQF θ)
    (hex : θ.ex.Realize default xs) : θ.ex.Realize default ys := by
  let _ : spineLang.Structure M := p3_spInvInl.reduct M
  let _ : spineLang.Structure N := p3_spInvInl.reduct N
  rcases p3_spInv_unpack M hM with ⟨hFM, AM, hinvM⟩
  rcases p3_spInv_unpack N hN with ⟨hFN, AN, hinvN⟩
  let _ : Field M := hFM; let _ : Field N := hFN
  rcases p3_spInv_hull AM AN hinvM xs ys hqf with ⟨L, hFL, hAL, i₁, i₂, hcs, hvd, hcd⟩
  let _ : Field L := hFL; have _ : IsAlgClosed L := hAL
  let cs (k : Fin n) : L := (hcs k).choose
  rcases BoundedFormula.realize_ex.mp hex with ⟨x₁, hx₁⟩
  let ps := p3_qfPolys i₁ cs x₁ θ
  rcases p3_rat_type_transfer AM AN i₁ i₂ hvd hcd ps x₁ with ⟨x₂, hz, hrat⟩
  have h1s := fun t => p3_flatTerm_eval AM.compat hinvM i₁ cs x₁ i₁ xs x₁
    (fun k => (hcs k).choose_spec.1) t fun _ _ => Iff.rfl
  have h2s := fun t (hm : ∀ P ∈ (p3_flatTerm i₁ cs x₁ t).2.2, P ∈ ps) =>
    p3_flatTerm_eval AN.compat hinvN i₁ cs x₁ i₂ ys x₂ (fun k => (hcs k).choose_spec.2) t
      fun P h => hz P (hm P h)
  have hiff : ∀ (ψ : p3_spInvLang.BoundedFormula Empty (n + 1)), p3_IsQF ψ →
      (∀ P ∈ p3_qfPolys i₁ cs x₁ ψ, P ∈ ps) →
      (ψ.Realize default (Fin.snoc xs x₁) ↔ ψ.Realize default (Fin.snoc ys x₂)) := by
    have go : ∀ (sz : ℕ) (ψ : p3_spInvLang.BoundedFormula Empty (n + 1)), sizeOf ψ ≤ sz →
        p3_IsQF ψ → (∀ P ∈ p3_qfPolys i₁ cs x₁ ψ, P ∈ ps) →
        (ψ.Realize default (Fin.snoc xs x₁) ↔ ψ.Realize default (Fin.snoc ys x₂)) := by
      intro sz; induction sz with
      | zero => intro ψ h; cases ψ <;> simp at h
      | succ sz ih =>
        intro ψ hsz hq hs; cases ψ with
        | falsum => rfl
        | all _ => exact hq.elim
        | imp f₁ f₂ =>
          unfold p3_qfPolys at hs; simp only [BoundedFormula.imp.sizeOf_spec] at hsz
          exact imp_congr (ih f₁ (by omega) hq.1 fun P h => hs P (List.mem_append_left _ h))
            (ih f₂ (by omega) hq.2 fun P h => hs P (List.mem_append_right _ h))
        | equal t₁ t₂ =>
          unfold p3_qfPolys at hs
          have hma : ∀ P ∈ (p3_flatTerm i₁ cs x₁ t₁).2.2, P ∈ ps :=
            fun P h => hs P (List.mem_cons_of_mem _ (List.mem_append_left _ h))
          have hmb : ∀ P ∈ (p3_flatTerm i₁ cs x₁ t₂).2.2, P ∈ ps :=
            fun P h => hs P (List.mem_cons_of_mem _ (List.mem_append_right _ h))
          have a1 := h1s t₁; have b1 := h1s t₂
          have qa2 := mt (hz _ (hma _ a1.2.1)).mpr a1.2.2.1
          have qb2 := mt (hz _ (hmb _ b1.2.1)).mpr b1.2.2.1
          change t₁.realize _ = t₂.realize _ ↔ t₁.realize _ = t₂.realize _
          rw [a1.2.2.2, b1.2.2.2, (h2s t₁ hma).2.2.2, (h2s t₂ hmb).2.2.2]
          simp only [← div_eq_mul_inv, div_eq_div_iff a1.2.2.1 b1.2.2.1, div_eq_div_iff qa2 qb2]
          have hd := hz _ (hs _ List.mem_cons_self)
          simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
            Polynomial.eval_mul,
            sub_eq_zero] at hd; exact hd
        | @rel _ k r ts =>
          rcases r with (e | br) | e; · exact e.elim
          swap; · exact e.elim
          match k, br with
          | 0, e | 1, e | _ + 3, e => exact e.elim
          | 2, b =>
            unfold p3_qfPolys at hs
            have hma : ∀ P ∈ (p3_flatTerm i₁ cs x₁ (ts 0)).2.2, P ∈ ps :=
              fun P h => hs P (List.mem_append_left _ h)
            have hmb : ∀ P ∈ (p3_flatTerm i₁ cs x₁ (ts 1)).2.2, P ∈ ps :=
              fun P h => hs P (List.mem_append_right _ h)
            have a1 := h1s (ts 0); have b1 := h1s (ts 1)
            have hr := hrat _ (hma _ a1.1) _ (hma _ a1.2.1) _ (hmb _ b1.1) _ (hmb _ b1.2.1)
              a1.2.2.1 b1.2.2.1
            have e1 : (fun i => (ts i).realize (Sum.elim default (Fin.snoc xs x₁))) = ![_, _] :=
              funext fun i => by fin_cases i; · exact a1.2.2.2
                                 · exact b1.2.2.2
            have e2 : (fun i => (ts i).realize (Sum.elim default (Fin.snoc ys x₂))) = ![_, _] :=
              funext fun i => by fin_cases i; · exact (h2s _ hma).2.2.2
                                 · exact (h2s _ hmb).2.2.2
            cases b
            · exact (iff_of_eq (congr_arg (Structure.RelMap (L := spineLang) (n := 2)
                (Sum.inr false)) e1)).trans (hr.1.trans (iff_of_eq (congr_arg
                (Structure.RelMap (L := spineLang) (n := 2) (Sum.inr false)) e2)).symm)
            · exact (iff_of_eq (congr_arg (Structure.RelMap (L := spineLang) (n := 2)
                (Sum.inr true)) e1)).trans (hr.2.trans (iff_of_eq (congr_arg
                (Structure.RelMap (L := spineLang) (n := 2) (Sum.inr true)) e2)).symm)
    exact fun ψ => go (sizeOf ψ) ψ le_rfl
  exact BoundedFormula.realize_ex.mpr ⟨x₂, (hiff θ hθ fun _ h => h).mp hx₁⟩

private def p3_conjList {n : ℕ} :
    List (p3_spInvLang.BoundedFormula Empty n) → p3_spInvLang.BoundedFormula Empty n
  | [] => ⊤ | a :: s => a ⊓ p3_conjList s

private lemma p3_conjList_spec {n : ℕ} (ls : List (p3_spInvLang.BoundedFormula Empty n)) :
    ((∀ a ∈ ls, p3_IsQF a) → p3_IsQF (p3_conjList ls)) ∧
      ∀ {M : Type*} [p3_spInvLang.Structure M] (xs : Fin n → M),
        (p3_conjList ls).Realize default xs ↔ ∀ a ∈ ls, a.Realize default xs := by
  induction ls with
  | nil => exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => by simp [p3_conjList]⟩
  | cons a s ih => exact ⟨fun h => ⟨⟨h a List.mem_cons_self, ⟨ih.1 fun b hb =>
      h b (List.mem_cons_of_mem _ hb), trivial⟩⟩, trivial⟩,
      fun xs => by simp [p3_conjList, ih.2 xs]⟩

private lemma p3_qf_separation {n : ℕ} (φ : p3_spInvLang.BoundedFormula Empty n)
    (htr : ∀ (M N : Type) [p3_spInvLang.Structure M] [p3_spInvLang.Structure N],
      p3_spInvTheory.Model M → p3_spInvTheory.Model N → ∀ (xs : Fin n → M) (ys : Fin n → N),
      (∀ α : p3_spInvLang.BoundedFormula Empty n, p3_IsQF α →
        (α.Realize default xs ↔ α.Realize default ys)) →
      φ.Realize default xs → φ.Realize default ys) :
    ∃ α : p3_spInvLang.BoundedFormula Empty n, p3_IsQF α ∧ p3_spInvTheory ⊨ᵇ (φ.iff α) := by
  let Lc : Language.{0, 0} := p3_spInvLang.withConstants (Empty ⊕ Fin n)
  let lh : p3_spInvLang →ᴸ Lc := p3_spInvLang.lhomWithConstants (Empty ⊕ Fin n)
  let Tc : Lc.Theory := lh.onTheory p3_spInvTheory
  let sent (ψ : p3_spInvLang.BoundedFormula Empty n) : Lc.Sentence :=
    Formula.equivSentence ψ.toFormula
  let _ := Classical.decEq Lc.Sentence
  have hreal : ∀ (K : Type) [Lc.Structure K] (ψ : p3_spInvLang.BoundedFormula Empty n),
      K ⊨ sent ψ ↔ @BoundedFormula.Realize p3_spInvLang K (lh.reduct K) Empty n ψ default
        fun j => ((p3_spInvLang.con (Sum.inr j) : Lc.Constants) : K) := fun K _ ψ => by
    let _ := lh.reduct K; have _ := LHom.isExpansionOn_reduct lh K
    rw [Formula.realize_equivSentence, BoundedFormula.realize_toFormula]
    exact iff_of_eq (congr_arg₂ _ (Subsingleton.elim _ _) rfl)
  have hpull : ∀ (S : Set (p3_spInvLang.BoundedFormula Empty n)) (T₀ : Finset Lc.Sentence),
      (∀ α ∈ S, p3_IsQF α) → ∃ ls : List (p3_spInvLang.BoundedFormula Empty n),
        p3_IsQF (p3_conjList ls) ∧ (∀ α ∈ ls, α ∈ S) ∧
        ∀ σ ∈ T₀, σ ∈ sent '' S → ∃ α ∈ ls, sent α = σ := fun S T₀ hS => by
    let _ : DecidablePred (· ∈ sent '' S) := fun _ => Classical.propDecidable _
    let s := T₀.filter (· ∈ sent '' S)
    let ls := s.toList.pmap (fun _ (h : ∃ α ∈ S, sent α = _) => h.choose)
      fun _ h => (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
    have hls : ∀ α ∈ ls, α ∈ S := fun α h => by
      rcases List.mem_pmap.mp h with ⟨_, hσ, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hσ)).2.choose_spec.1
    exact ⟨ls, (p3_conjList_spec.{0} ls).1 fun α h => hS α (hls α h), hls, fun σ h1 h2 =>
      let hs : σ ∈ s := Finset.mem_filter.mpr ⟨h1, h2⟩
      ⟨_, List.mem_pmap.mpr ⟨σ, Finset.mem_toList.mpr hs, rfl⟩,
        (Finset.mem_filter.mp hs).2.choose_spec.2⟩⟩
  let Γ := {α : p3_spInvLang.BoundedFormula Empty n |
    p3_IsQF α ∧ ∀ K : (Tc ∪ {sent φ}).ModelType, (K : Type) ⊨ sent α}
  have hunsat : ¬ Theory.IsSatisfiable (Tc ∪ sent '' Γ ∪ {(sent φ).not}) := by
    rintro ⟨N⟩; let _ := lh.reduct N; have hmN := N.is_model
    have hTN := (LHom.onTheory_model lh p3_spInvTheory).mp
      (hmN.mono (Set.subset_union_of_subset_left Set.subset_union_left _))
    let ys : Fin n → N := fun j => ((p3_spInvLang.con (Sum.inr j) : Lc.Constants) : N)
    have hnφ : ¬ φ.Realize default ys := by
      simpa [Sentence.realize_not, hreal N φ] using hmN.realize_of_mem _ (Set.mem_union_right _ rfl)
    let Δ := {β : p3_spInvLang.BoundedFormula Empty n | p3_IsQF β ∧ β.Realize default ys}
    have hfs : Theory.IsFinitelySatisfiable (Tc ∪ {sent φ} ∪ sent '' Δ) := fun T₀ hT₀ => by
      by_contra hns; rcases hpull Δ T₀ (fun _ h => h.1) with ⟨ls, hq, hls, hcov⟩
      have hγG : (p3_conjList ls).not ∈ Γ := ⟨⟨hq, trivial⟩, fun K => by
        have hmK := K.is_model; let _ := lh.reduct K
        rw [hreal K, BoundedFormula.realize_not]; intro hγK; apply hns
        have _ : Theory.Model (T := (↑T₀ : Set Lc.Sentence)) K := ⟨fun σ hσ =>
          (hT₀ hσ).elim (hmK.realize_of_mem σ) fun hδ => by
            rcases hcov σ hσ hδ with ⟨β, hβ, rfl⟩
            exact (hreal K β).mpr (((p3_conjList_spec.{0} ls).2 _).mp hγK β hβ)⟩
        exact ⟨Theory.ModelType.of (↑T₀ : Set Lc.Sentence) K⟩⟩
      exact (hreal N (p3_conjList ls).not).mp (hmN.realize_of_mem _
        (Set.mem_union_left _ (Set.mem_union_right _ ⟨_, hγG, rfl⟩)))
        (((p3_conjList_spec.{0} ls).2 ys).mpr fun β hβ => (hls β hβ).2)
    rcases Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfs with ⟨M⟩
    let _ := lh.reduct M; have hmM := M.is_model
    let xs : Fin n → M := fun j => ((p3_spInvLang.con (Sum.inr j) : Lc.Constants) : M)
    have hΔ : ∀ β ∈ Δ, β.Realize default xs := fun β hβ =>
      (hreal M β).mp (hmM.realize_of_mem _ (Set.mem_union_right _ ⟨β, hβ, rfl⟩))
    exact hnφ (htr M N ((LHom.onTheory_model lh p3_spInvTheory).mp
      (hmM.mono (Set.subset_union_of_subset_left Set.subset_union_left _))) hTN xs ys
      (fun α hα => ⟨fun hx => Classical.byContradiction fun hy => hΔ α.not ⟨⟨hα, trivial⟩, hy⟩ hx,
        fun hy => hΔ α ⟨hα, hy⟩⟩)
      ((hreal M φ).mp (hmM.realize_of_mem _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))))
  have hnfs : ∃ T₀ : Finset Lc.Sentence,
      (↑T₀ : Set Lc.Sentence) ⊆ Tc ∪ sent '' Γ ∪ {(sent φ).not} ∧
      ¬ Theory.IsSatisfiable (↑T₀ : Set Lc.Sentence) := Classical.byContradiction fun h =>
    hunsat (Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr fun T₀ hT =>
      Classical.not_not.mp fun hn => h ⟨T₀, hT, hn⟩)
  rcases hnfs with ⟨T₀, hT₀, hns₀⟩; rcases hpull Γ T₀ (fun _ h => h.1) with ⟨ls, hq, hls, hcov⟩
  refine ⟨p3_conjList ls, hq, Theory.models_toFormula_iff.mp
    (Theory.models_formula_iff.mpr fun M v => ?_)⟩
  let xs : Fin n → M := v ∘ Sum.inr
  rw [BoundedFormula.realize_toFormula, show v ∘ Sum.inl = default from Subsingleton.elim _ _,
    BoundedFormula.realize_iff]
  let _ : (constantsOn (Empty ⊕ Fin n)).Structure M := constantsOn.structure (Sum.elim default xs)
  have _ : lh.IsExpansionOn M := withConstants_expansion _ _
  have hTcM : Tc.Model M := (LHom.onTheory_model lh p3_spInvTheory).mpr M.is_model
  have hsM : ∀ ψ, M ⊨ sent ψ ↔ ψ.Realize default xs := fun ψ => by
    rw [Formula.realize_equivSentence, BoundedFormula.realize_toFormula]
    exact iff_of_eq (congr_arg₂ _ (Subsingleton.elim _ _) rfl)
  refine ⟨fun hφ => ((p3_conjList_spec.{0} ls).2 xs).mpr fun α hα => ?_, fun hα₀ => ?_⟩
  · have _ : (Tc ∪ {sent φ}).Model M := Theory.model_union_iff.mpr
      ⟨hTcM, Theory.model_singleton_iff.mpr ((hsM φ).mpr hφ)⟩
    exact (hsM α).mp ((hls α hα).2 (Theory.ModelType.of (Tc ∪ {sent φ}) M))
  · by_contra hnφ
    have _ : Theory.Model (T := (↑T₀ : Set Lc.Sentence)) M := ⟨fun σ hσ => by
      rcases hT₀ hσ with (htc | hγ) | hn
      · exact hTcM.realize_of_mem σ htc
      · rcases hcov σ hσ hγ with ⟨α, hα, rfl⟩
        exact (hsM α).mpr (((p3_conjList_spec.{0} ls).2 xs).mp hα₀ α hα)
      · rw [Set.mem_singleton_iff.mp hn, Sentence.realize_not, hsM]; exact hnφ⟩
    exact hns₀ ⟨Theory.ModelType.of (↑T₀ : Set Lc.Sentence) M⟩

private lemma p3_spInv_qe : ∀ {n : ℕ} (ψ : p3_spInvLang.BoundedFormula Empty n),
    ∃ α : p3_spInvLang.BoundedFormula Empty n, p3_IsQF α ∧ p3_spInvTheory ⊨ᵇ (ψ.iff α)
  | _, .falsum => ⟨.falsum, trivial, fun _ _ _ => by simp⟩
  | _, .equal a b => ⟨.equal a b, trivial, fun _ _ _ => by simp⟩
  | _, .rel r ts => ⟨.rel r ts, trivial, fun _ _ _ => by simp⟩
  | _, .imp f₁ f₂ => by
    rcases p3_spInv_qe f₁ with ⟨α₁, h₁, m₁⟩; rcases p3_spInv_qe f₂ with ⟨α₂, h₂, m₂⟩
    exact ⟨α₁.imp α₂, ⟨h₁, h₂⟩, fun M v xs => by
      simp [BoundedFormula.realize_iff.mp (m₁ M v xs), BoundedFormula.realize_iff.mp (m₂ M v xs)]⟩
  | _, .all f => by
    rcases p3_spInv_qe f with ⟨α, hα, hm⟩
    rcases p3_qf_separation α.not.ex (fun _ _ _ _ hM hN xs ys hq =>
      p3_spInv_exists_qf_transfer hM hN xs ys hq α.not ⟨hα, trivial⟩) with ⟨β, hβ, hmβ⟩
    refine ⟨β.not, ⟨hβ, trivial⟩, fun M v xs => ?_⟩
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_all, BoundedFormula.realize_not,
      ← BoundedFormula.realize_iff.mp (hmβ M v xs), BoundedFormula.realize_ex, not_exists, not_not]
    exact forall_congr' fun a => BoundedFormula.realize_iff.mp (hm M v (Fin.snoc xs a))

private lemma p3_isQF_map_emb {M N : Type*} [p3_spInvLang.Structure M] [p3_spInvLang.Structure N]
    (ι : p3_spInvLang.Embedding M N) : ∀ {n : ℕ} (α : p3_spInvLang.BoundedFormula Empty n),
      p3_IsQF α → ∀ xs : Fin n → M, α.Realize default (ι ∘ xs) ↔ α.Realize default xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal a b, _, xs => by
    have hc : Sum.elim (default : Empty → N) (ι ∘ xs) = ι ∘ Sum.elim default xs :=
      funext fun z => by cases z with | inl e => exact e.elim | inr _ => rfl
    change Term.realize _ _ = Term.realize _ _ ↔ _
    rw [hc, HomClass.realize_term ι, HomClass.realize_term ι]; exact ι.injective.eq_iff
  | _, .rel r ts, _, xs => by
    have he : (fun i => (ts i).realize (Sum.elim (default : Empty → N) (ι ∘ xs))) =
        ι ∘ fun i => (ts i).realize (Sum.elim default xs) := funext fun i => by
      dsimp; rw [show Sum.elim (default : Empty → N) (ι ∘ xs) = ι ∘ Sum.elim default xs from
        funext fun z => by cases z with | inl e => exact e.elim | inr _ => rfl]
      exact HomClass.realize_term ι
    change Structure.RelMap r _ ↔ _; rw [he]; exact ι.map_rel r _
  | _, .imp a b, h, xs => let ⟨ha, hb⟩ := h; by
    simp only [BoundedFormula.realize_imp, p3_isQF_map_emb ι a ha xs, p3_isQF_map_emb ι b hb xs]
  | _, .all _, h, _ => h.elim

private lemma p3_spine_isModelComplete_univ.{u} (M N : Type u) [spineLang.Structure M]
    [spineLang.Structure N] (hM : spineACVFTheory.Model M) (hN : spineACVFTheory.Model N)
    (ι : spineLang.Embedding M N) (n : ℕ) (φ : spineLang.BoundedFormula Empty n)
    (xs : Fin n → M) : φ.Realize default (ι ∘ xs) ↔ φ.Realize default xs := by
  rcases p3_field_of_model M hM with ⟨hFM, hcM, _, _⟩
  rcases p3_field_of_model N hN with ⟨hFN, hcN, _, _⟩
  let _ : Field M := hFM; let _ : Field N := hFN
  have hmod : ∀ (K : Type u) [spineLang.Structure K] [Field K], p3_RingCompat K →
      spineACVFTheory.Model K → @Theory.Model p3_spInvLang K
        (@sumStructure _ _ K _ (p3_invStruct K)) p3_spInvTheory := fun K _ _ hc hK => by
    let _ := p3_invStruct K; have _ : p3_spInvInl.IsExpansionOn K := LHom.sumInl_isExpansionOn _
    refine Theory.model_union_iff.mpr
      ⟨(LHom.onTheory_model p3_spInvInl _).mpr hK, ⟨fun σ hσ => ?_⟩⟩
    rcases hσ with rfl | hσ
    · change (Structure.funMap (L := spineLang) (Sum.inl Ring.zeroFunc) _)⁻¹ =
        Structure.funMap (L := spineLang) (Sum.inl Ring.zeroFunc) _; simp [hc.2.2.2.1]
    · rw [Set.mem_singleton_iff.mp hσ]; refine BoundedFormula.realize_alls.mpr fun zs hne => ?_
      change Structure.funMap (L := spineLang) (Sum.inl Ring.mulFunc) _ =
        Structure.funMap (L := spineLang) (Sum.inl Ring.oneFunc) _
      rw [hc.2.1, hc.2.2.2.2]; exact mul_inv_cancel₀ fun h0 => hne (by
        change zs 0 = Structure.funMap (L := spineLang) (Sum.inl Ring.zeroFunc) _
        rw [hc.2.2.2.1]; exact h0)
  have h0 : ι 0 = 0 := by
    simpa [hcM.2.2.2.1, hcN.2.2.2.1] using ι.map_fun (Sum.inl Ring.zeroFunc) Fin.elim0
  have h1 : ι 1 = 1 := by
    simpa [hcM.2.2.2.2, hcN.2.2.2.2] using ι.map_fun (Sum.inl Ring.oneFunc) Fin.elim0
  have hinv : ∀ a : M, ι a⁻¹ = (ι a)⁻¹ := fun a => (eq_or_ne a 0).elim
    (by simp +contextual [h0]) fun ha =>
    have hia : ι a ≠ 0 := fun h => ha (ι.injective (h.trans h0.symm))
    mul_left_cancel₀ hia (by
      have hm := ι.map_fun (Sum.inl Ring.mulFunc) ![a, a⁻¹]
      rw [hcM.2.1, hcN.2.1] at hm; dsimp at hm
      rw [← hm, mul_inv_cancel₀ ha, h1, mul_inv_cancel₀ hia])
  let _ := p3_invStruct M; let _ := p3_invStruct N
  have _ : p3_spInvInl.IsExpansionOn M := LHom.sumInl_isExpansionOn _
  have _ : p3_spInvInl.IsExpansionOn N := LHom.sumInl_isExpansionOn _
  have _ := hmod M hcM hM; have _ := hmod N hcN hN
  let ι' : p3_spInvLang.Embedding M N :=
    { toFun := ι, inj' := ι.injective
      map_fun' := fun {k} f zs => by
        rcases f with f | f; · exact ι.map_fun f zs
        match k, f with | 1, () => exact hinv (zs 0) | 0, e | _ + 2, e => exact e.elim
      map_rel' := fun {_} r zs => by rcases r with r | e; · exact ι.map_rel r zs
                                     exact e.elim }
  rcases p3_spInv_qe (p3_spInvInl.onBoundedFormula φ) with ⟨α, hα, hm⟩
  rw [← LHom.realize_onBoundedFormula p3_spInvInl φ,
    BoundedFormula.realize_iff.mp (hm.realize_boundedFormula N),
    ← LHom.realize_onBoundedFormula p3_spInvInl φ,
    BoundedFormula.realize_iff.mp (hm.realize_boundedFormula M)]
  exact p3_isQF_map_emb ι' α hα xs

private def p3_elemEmbOfModelComplete.{u} {M N : Type u} [spineLang.Structure M]
    [spineLang.Structure N] (hM : spineACVFTheory.Model M) (hN : spineACVFTheory.Model N)
    (ι : spineLang.Embedding M N) : spineLang.ElementaryEmbedding M N where
  toFun := ι
  map_formula' {n} φ xs := by
    let ψ : spineLang.BoundedFormula Empty (n + 0) :=
      BoundedFormula.relabel (g := fun i : Fin n => (Sum.inr i : Empty ⊕ Fin n)) (k := 0) φ
    have hr : ∀ {K : Type u} [spineLang.Structure K] (us : Fin n → K),
        ψ.Realize default (us ∘ Fin.castAdd 0) ↔ φ.Realize us := fun {_ _} us => by
      simp only [ψ, BoundedFormula.realize_relabel, Formula.Realize]
      exact iff_of_eq (congr_arg₂ _ rfl (Subsingleton.elim _ _))
    rw [← hr (ι ∘ xs), ← hr xs]
    exact p3_spine_isModelComplete_univ M N hM hN ι (n + 0) ψ (xs ∘ Fin.castAdd 0)

/-- The spine-expanded equicharacteristic-`(0, 0)` valued algebraically closed field theory `T_sp`
is model-complete: every `spineLang`-embedding between models of `spineACVFTheory` is an elementary
embedding. -/
theorem spineACVFTheory_isModelComplete : IsModelComplete spineACVFTheory :=
  fun M N _ _ hM hN ι => p3_spine_isModelComplete_univ M N hM hN ι

/-- Canonical algebraically closed field `M_S = AlgebraicClosure(Frac(AlgCl(Q)[t_s : s in S]))`
carrying the monomial valuation and spine preorder indexed by a linear order `S`. -/
abbrev SpineModel (S : Type) : Type :=
  AlgebraicClosure (FractionRing (MvPolynomial S (AlgebraicClosure ℚ)))

/-- The canonical monomial generator `t_s` of `SpineModel S` corresponding to `s : S`. -/
noncomputable def spineGen (S : Type) (s : S) : SpineModel S :=
  algebraMap (FractionRing (MvPolynomial S (AlgebraicClosure ℚ))) (SpineModel S)
    (algebraMap (MvPolynomial S (AlgebraicClosure ℚ))
      (FractionRing (MvPolynomial S (AlgebraicClosure ℚ))) (MvPolynomial.X s))

/-- Reverse-lexicographic positivity on `S ->_0 Z`: `g` is nonzero and positive at the greatest
element of its support. -/
def IsTopSupportPos {S : Type*} [LinearOrder S] (g : S →₀ ℤ) : Prop :=
  ∃ s ∈ g.support, (∀ t ∈ g.support, t ≤ s) ∧ 0 < g s

/-- Predicate asserting that a valuation subring `V` of `SpineModel S` restricts on rational
functions `p / q` over `MvPolynomial S (AlgebraicClosure Q)` to the reverse-lexicographic monomial
valuation into `S ->_0 Z`. -/
def ExtendsMonomialValuation (S : Type) [LinearOrder S]
    (V : ValuationSubring (SpineModel S)) : Prop :=
  ∀ p q : MvPolynomial S (AlgebraicClosure ℚ), p ≠ 0 → q ≠ 0 →
    (algebraMap (FractionRing (MvPolynomial S (AlgebraicClosure ℚ))) (SpineModel S)
        (algebraMap (MvPolynomial S (AlgebraicClosure ℚ))
          (FractionRing (MvPolynomial S (AlgebraicClosure ℚ))) p) *
      (algebraMap (FractionRing (MvPolynomial S (AlgebraicClosure ℚ))) (SpineModel S)
        (algebraMap (MvPolynomial S (AlgebraicClosure ℚ))
          (FractionRing (MvPolynomial S (AlgebraicClosure ℚ))) q))⁻¹ ∈ V ↔
      ∃ d ∈ q.support, ∀ d' ∈ p.support,
        d = d' ∨ IsTopSupportPos (d'.mapRange Int.ofNat rfl - d.mapRange Int.ofNat rfl))

/-- Chosen valuation subring of `SpineModel S` extending the monomial valuation on `S ->_0 Z`. -/
noncomputable def spineModelValuation (S : Type) [LinearOrder S] :
    ValuationSubring (SpineModel S) :=
  Classical.epsilon (ExtendsMonomialValuation S)

/-- Valuation divisibility `v(x) <= v(y)` on `SpineModel S`. -/
def spineModelVdiv (S : Type) [LinearOrder S] (x y : SpineModel S) : Prop :=
  y = 0 ∨ (x ≠ 0 ∧ y * x⁻¹ ∈ spineModelValuation S)

/-- Positive convex-spine dominance `cdom(x, y)` on `SpineModel S`, comparing the archimedean
convex classes of `v(x) > 0` and `v(y) > 0` against the spine generators `t_s`. -/
def spineModelCdom (S : Type) [LinearOrder S] (x y : SpineModel S) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧
    x ∈ (spineModelValuation S).nonunits ∧ y ∈ (spineModelValuation S).nonunits ∧
    ∀ s : S, (∃ n : ℕ, 0 < n ∧ x ^ n * (spineGen S s)⁻¹ ∈ spineModelValuation S) →
      ∃ m : ℕ, 0 < m ∧ y ^ m * (spineGen S s)⁻¹ ∈ spineModelValuation S

/-- Canonical `spineLang`-structure on `SpineModel S`. -/
noncomputable instance instSpineStructureSpineModel (S : Type) [LinearOrder S] :
    spineLang.Structure (SpineModel S) where
  funMap {k} f xs :=
    match k, f with
    | _, Sum.inl .add => xs 0 + xs 1
    | _, Sum.inl .mul => xs 0 * xs 1
    | _, Sum.inl .neg => -xs 0
    | _, Sum.inl .zero => 0
    | _, Sum.inl .one => 1
    | _, Sum.inr e => e.elim
  RelMap {k} r xs :=
    match k, r with
    | _, Sum.inl e => e.elim
    | 2, Sum.inr b => Bool.rec (spineModelVdiv S (xs 0) (xs 1)) (spineModelCdom S (xs 0) (xs 1)) b
    | 0, Sum.inr e => e.elim
    | 1, Sum.inr e => e.elim
    | _ + 3, Sum.inr e => e.elim

private lemma p3_topPos_zero {S : Type*} [LinearOrder S] : ¬ IsTopSupportPos (0 : S →₀ ℤ) := by
  rintro ⟨_, hs, _⟩; simp at hs

private lemma p3_topPos_add {S : Type*} [LinearOrder S] {g h : S →₀ ℤ}
    (hg : IsTopSupportPos g) (hh : IsTopSupportPos h) : IsTopSupportPos (g + h) := by
  rcases hg with ⟨s₁, hs₁, hm₁, hp₁⟩; rcases hh with ⟨s₂, hs₂, hm₂, hp₂⟩
  have hsup : ∀ t ∈ (g + h).support, t ≤ max s₁ s₂ := fun t ht => by
    rcases Finset.mem_union.mp (Finsupp.support_add ht) with h1 | h2
    · exact (hm₁ t h1).trans (le_max_left _ _)
    · exact (hm₂ t h2).trans (le_max_right _ _)
  have hpos : 0 < (g + h) (max s₁ s₂) := by
    rw [Finsupp.add_apply]
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · rw [max_eq_right hlt.le]
      have hg0 : g s₂ = 0 := Classical.not_not.mp fun h0 =>
        not_lt_of_ge (hm₁ s₂ (Finsupp.mem_support_iff.mpr h0)) hlt
      omega
    · rw [max_self]; omega
    · rw [max_eq_left hgt.le]
      have hh0 : h s₁ = 0 := Classical.not_not.mp fun h0 =>
        not_lt_of_ge (hm₂ s₁ (Finsupp.mem_support_iff.mpr h0)) hgt
      omega
  exact ⟨max s₁ s₂, Finsupp.mem_support_iff.mpr hpos.ne', hsup, hpos⟩

private lemma p3_topPos_trich {S : Type*} [LinearOrder S] (g : S →₀ ℤ) :
    g = 0 ∨ IsTopSupportPos g ∨ IsTopSupportPos (-g) := by
  by_cases hg : g = 0
  · exact Or.inl hg
  · let s := g.support.max' (Finsupp.support_nonempty_iff.mpr hg)
    have hs : s ∈ g.support := Finset.max'_mem _ _
    have hm : ∀ t ∈ g.support, t ≤ s := fun t ht => Finset.le_max' _ t ht
    rcases lt_or_gt_of_ne (Finsupp.mem_support_iff.mp hs) with hlt | hgt
    · exact Or.inr (Or.inr ⟨s, by rwa [Finsupp.support_neg],
        fun t ht => hm t (by rwa [Finsupp.support_neg] at ht), by simp [hlt]⟩)
    · exact Or.inr (Or.inl ⟨s, hs, hm, hgt⟩)

private def p3_zLe {S : Type*} [LinearOrder S] (g h : S →₀ ℤ) : Prop :=
  g = h ∨ IsTopSupportPos (h - g)

private lemma p3_zLe_refl {S : Type*} [LinearOrder S] (g : S →₀ ℤ) : p3_zLe g g := Or.inl rfl

private lemma p3_zLe_trans {S : Type*} [LinearOrder S] {a b c : S →₀ ℤ}
    (h1 : p3_zLe a b) (h2 : p3_zLe b c) : p3_zLe a c := by
  rcases h1 with rfl | p1
  · exact h2
  · rcases h2 with rfl | p2
    · exact Or.inr p1
    · exact Or.inr (by have h := p3_topPos_add p1 p2; rwa [sub_add_sub_cancel'] at h)

private lemma p3_zLe_antisymm {S : Type*} [LinearOrder S] {a b : S →₀ ℤ}
    (h1 : p3_zLe a b) (h2 : p3_zLe b a) : a = b := by
  rcases h1 with rfl | p1
  · rfl
  · rcases h2 with rfl | p2
    · rfl
    · exfalso; have h := p3_topPos_add p1 p2; rw [sub_add_sub_cancel, sub_self] at h
      exact p3_topPos_zero h

private lemma p3_zLe_total {S : Type*} [LinearOrder S] (a b : S →₀ ℤ) :
    p3_zLe a b ∨ p3_zLe b a := by
  rcases p3_topPos_trich (b - a) with h0 | hp | hn
  · exact Or.inl (Or.inl (sub_eq_zero.mp h0).symm)
  · exact Or.inl (Or.inr hp)
  · rw [neg_sub] at hn; exact Or.inr (Or.inr hn)

private lemma p3_zLe_add {S : Type*} [LinearOrder S] {a b c d : S →₀ ℤ}
    (h1 : p3_zLe a b) (h2 : p3_zLe c d) : p3_zLe (a + c) (b + d) := by
  have step : ∀ {x y : S →₀ ℤ} (z : S →₀ ℤ), p3_zLe x y → p3_zLe (x + z) (y + z) := by
    rintro x y z (rfl | hp)
    · exact Or.inl rfl
    · exact Or.inr (by rwa [add_sub_add_right_eq_sub])
  exact p3_zLe_trans (step c h1) (by rw [add_comm b c, add_comm b d]; exact step b h2)

private lemma p3_topPos_iff_lt {S : Type*} [LinearOrder S] {a b : S →₀ ℤ} :
    IsTopSupportPos (b - a) ↔ p3_zLe a b ∧ ¬ p3_zLe b a :=
  ⟨fun h => ⟨Or.inr h, fun h2 => by
      have e := p3_zLe_antisymm (Or.inr h) h2; subst e; rw [sub_self] at h
      exact p3_topPos_zero h⟩,
   fun ⟨h1, h2⟩ => h1.resolve_left fun e => h2 (e ▸ Or.inl rfl)⟩

private noncomputable def p3_toZ {S : Type*} (d : S →₀ ℕ) : S →₀ ℤ := d.mapRange Int.ofNat rfl

private lemma p3_toZ_inj {S : Type*} : Function.Injective (p3_toZ (S := S)) := fun a b h => by
  ext s; exact Int.ofNat.inj (Finsupp.ext_iff.mp h s)

private lemma p3_toZ_add {S : Type*} (a b : S →₀ ℕ) : p3_toZ (a + b) = p3_toZ a + p3_toZ b := by
  ext s; simp [p3_toZ]

private lemma p3_finset_zmin {S : Type*} [LinearOrder S] {α : Type*} (f : α → S →₀ ℤ)
    {s : Finset α} (hs : s.Nonempty) : ∃ a ∈ s, ∀ b ∈ s, p3_zLe (f a) (f b) := by
  let _ := Classical.decEq α
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert x t _ ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨a, ha, hmin⟩
      rcases p3_zLe_total (f x) (f a) with h | h
      · exact ⟨x, Finset.mem_insert_self _ _, fun b hb => (Finset.mem_insert.mp hb).elim
          (fun e => e ▸ Or.inl rfl) fun hb' => p3_zLe_trans h (hmin b hb')⟩
      · exact ⟨a, Finset.mem_insert_of_mem ha, fun b hb => (Finset.mem_insert.mp hb).elim
          (fun e => e ▸ h) (hmin b)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      exact ⟨x, Finset.mem_singleton_self _, fun b hb => by
        rw [Finset.mem_singleton.mp hb]; exact Or.inl rfl⟩

private abbrev p3_Mv (S : Type) := MvPolynomial S (AlgebraicClosure ℚ)
private abbrev p3_Fr (S : Type) := FractionRing (p3_Mv S)

private noncomputable def p3_mvVal {S : Type} [LinearOrder S] (p : p3_Mv S) : S →₀ ℤ :=
  @dite _ (p = 0) (Classical.propDecidable _) (fun _ => 0) fun hp =>
    p3_toZ (Classical.choose (p3_finset_zmin p3_toZ (MvPolynomial.support_nonempty.mpr hp)))

private lemma p3_mvVal_spec {S : Type} [LinearOrder S] {p : p3_Mv S} (hp : p ≠ 0) :
    ∃ d ∈ p.support, p3_mvVal p = p3_toZ d ∧ ∀ d' ∈ p.support, p3_zLe (p3_toZ d) (p3_toZ d') := by
  have h := Classical.choose_spec (p3_finset_zmin p3_toZ (MvPolynomial.support_nonempty.mpr hp))
  refine ⟨_, h.1, ?_, h.2⟩; unfold p3_mvVal; rw [dif_neg hp]

private lemma p3_mvVal_eq_of {S : Type} [LinearOrder S] {p : p3_Mv S} (hp : p ≠ 0) {d : S →₀ ℕ}
    (hd : d ∈ p.support) (hm : ∀ d' ∈ p.support, p3_zLe (p3_toZ d) (p3_toZ d')) :
    p3_mvVal p = p3_toZ d := by
  rcases p3_mvVal_spec hp with ⟨d₀, hd₀, he, hm₀⟩
  exact he.trans (p3_zLe_antisymm (hm₀ d hd) (hm d₀ hd₀))

private lemma p3_mvVal_le_iff {S : Type} [LinearOrder S] {p q : p3_Mv S} (hp : p ≠ 0) (hq : q ≠ 0) :
    p3_zLe (p3_mvVal q) (p3_mvVal p) ↔
      ∃ d ∈ q.support, ∀ d' ∈ p.support, d = d' ∨ IsTopSupportPos (p3_toZ d' - p3_toZ d) := by
  rcases p3_mvVal_spec hp with ⟨dp, hdp, hep, hmp⟩
  rcases p3_mvVal_spec hq with ⟨dq, hdq, heq, hmq⟩
  rw [hep, heq]
  refine ⟨fun h => ⟨dq, hdq, fun d' hd' =>
    (p3_zLe_trans h (hmp d' hd')).imp (fun e => p3_toZ_inj e) id⟩,
    fun ⟨d, hd, hall⟩ => p3_zLe_trans (hmq d hd) ((hall dp hdp).imp (congr_arg p3_toZ) id)⟩

private lemma p3_mvVal_mul {S : Type} [LinearOrder S] {p q : p3_Mv S} (hp : p ≠ 0) (hq : q ≠ 0) :
    p3_mvVal (p * q) = p3_mvVal p + p3_mvVal q := by
  let _ := Classical.decEq S
  rcases p3_mvVal_spec hp with ⟨dp, hdp, hep, hmp⟩
  rcases p3_mvVal_spec hq with ⟨dq, hdq, heq, hmq⟩
  have hmem : dp + dq ∈ (p * q).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (dp, dq)]
    · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hdp) (MvPolynomial.mem_support_iff.mp hdq)
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_contra hnz
      have ha : a ∈ p.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
      have hb : b ∈ q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
      have he : p3_toZ a + p3_toZ b = p3_toZ dp + p3_toZ dq := by
        rw [← p3_toZ_add, ← p3_toZ_add, hab]
      have ea : p3_toZ a = p3_toZ dp := p3_zLe_antisymm (by
        have h := p3_zLe_add (Or.inl rfl : p3_zLe (p3_toZ a) (p3_toZ a)) (hmq b hb)
        have h' : p3_zLe (p3_toZ a + p3_toZ dq) (p3_toZ dp + p3_toZ dq) := by rwa [he] at h
        rcases h' with e | hp'
        · exact Or.inl (add_right_cancel e)
        · rw [add_sub_add_right_eq_sub] at hp'; exact Or.inr hp') (hmp a ha)
      have eb : p3_toZ b = p3_toZ dq := add_left_cancel (ea ▸ he)
      exact hne (Prod.ext (p3_toZ_inj ea) (p3_toZ_inj eb))
    · intro h; exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
  rw [hep, heq, ← p3_toZ_add]
  refine p3_mvVal_eq_of (mul_ne_zero hp hq) hmem fun d hd => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  rcases Finset.exists_ne_zero_of_sum_ne_zero hd with ⟨⟨a, b⟩, hab, hnz⟩
  rw [Finset.mem_antidiagonal] at hab; rw [← hab, p3_toZ_add, p3_toZ_add]
  exact p3_zLe_add (hmp a (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)))
    (hmq b (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)))

private lemma p3_mvVal_add {S : Type} [LinearOrder S] {p q r : p3_Mv S}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0)
    (h1 : p3_zLe (p3_mvVal r) (p3_mvVal p)) (h2 : p3_zLe (p3_mvVal r) (p3_mvVal q)) :
    p3_zLe (p3_mvVal r) (p3_mvVal (p + q)) := by
  let _ := Classical.decEq S
  rcases p3_mvVal_spec hpq with ⟨d, hd, he, _⟩
  rcases p3_mvVal_spec hp with ⟨dp, _, hep, hmp⟩
  rcases p3_mvVal_spec hq with ⟨dq, _, heq, hmq⟩
  rw [he]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact p3_zLe_trans h1 (hep ▸ hmp d h)
  · exact p3_zLe_trans h2 (heq ▸ hmq d h)

private lemma p3_mvVal_C {S : Type} [LinearOrder S] {c : AlgebraicClosure ℚ} (hc : c ≠ 0) :
    p3_mvVal (MvPolynomial.C c : p3_Mv S) = 0 := by
  have h : (MvPolynomial.C c : p3_Mv S).support = {0} := by
    let _ := Classical.decEq S; ext d; simp [MvPolynomial.coeff_C, hc, eq_comm]
  refine (p3_mvVal_eq_of (d := 0) (MvPolynomial.C_ne_zero.mpr hc) (by simp [h])
    (fun d hd => by
      have e : d = 0 := Finset.mem_singleton.mp (h ▸ hd); rw [e]; exact Or.inl rfl)).trans ?_
  ext s; simp [p3_toZ]

private lemma p3_mvVal_one {S : Type} [LinearOrder S] : p3_mvVal (1 : p3_Mv S) = 0 :=
  p3_mvVal_C one_ne_zero

private lemma p3_mvVal_X {S : Type} [LinearOrder S] (s : S) :
    p3_mvVal (MvPolynomial.X s : p3_Mv S) = Finsupp.single s 1 := by
  let _ := Classical.decEq S
  have h : (MvPolynomial.X s : p3_Mv S).support = {Finsupp.single s 1} := by
    ext d; simp [MvPolynomial.coeff_X, eq_comm]
  refine (p3_mvVal_eq_of (d := Finsupp.single s 1) (MvPolynomial.X_ne_zero s) (by simp [h])
    (fun d hd => by
      have e : d = Finsupp.single s 1 := Finset.mem_singleton.mp (h ▸ hd)
      rw [e]; exact Or.inl rfl)).trans ?_
  ext t; simp [p3_toZ, Finsupp.single_apply]

private noncomputable def p3_frValSubring (S : Type) [LinearOrder S] :
    ValuationSubring (p3_Fr S) := by
  let f := algebraMap (p3_Mv S) (p3_Fr S)
  have hf0 : ∀ {p : p3_Mv S}, p ≠ 0 → f p ≠ 0 := fun hp =>
    (map_ne_zero_iff f (IsFractionRing.injective (p3_Mv S) (p3_Fr S))).mpr hp
  refine
    { carrier := {z | z = 0 ∨ ∃ p q : p3_Mv S, p ≠ 0 ∧ q ≠ 0 ∧
        z = f p * (f q)⁻¹ ∧ p3_zLe (p3_mvVal q) (p3_mvVal p)}
      one_mem' := Or.inr ⟨1, 1, one_ne_zero, one_ne_zero, by simp, Or.inl rfl⟩
      zero_mem' := Or.inl rfl
      mul_mem' := ?_
      add_mem' := ?_
      neg_mem' := ?_
      mem_or_inv_mem' := ?_ }
  · rintro _ _ (rfl | ⟨p1, q1, hp1, hq1, rfl, h1⟩) (rfl | ⟨p2, q2, hp2, hq2, rfl, h2⟩)
    · exact Or.inl (zero_mul _)
    · exact Or.inl (zero_mul _)
    · exact Or.inl (mul_zero _)
    · refine Or.inr ⟨p1 * p2, q1 * q2, mul_ne_zero hp1 hp2, mul_ne_zero hq1 hq2,
        by simp only [map_mul, mul_inv_rev]; ring, ?_⟩
      rw [p3_mvVal_mul hp1 hp2, p3_mvVal_mul hq1 hq2]; exact p3_zLe_add h1 h2
  · rintro _ _ (rfl | ⟨p1, q1, hp1, hq1, rfl, h1⟩) (rfl | ⟨p2, q2, hp2, hq2, rfl, h2⟩)
    · exact Or.inl (zero_add _)
    · exact Or.inr ⟨p2, q2, hp2, hq2, zero_add _, h2⟩
    · exact Or.inr ⟨p1, q1, hp1, hq1, add_zero _, h1⟩
    · by_cases hs : p1 * q2 + p2 * q1 = 0
      · refine Or.inl ?_
        have d1 := hf0 hq1; have d2 := hf0 hq2
        have he : f p1 * (f q1)⁻¹ + f p2 * (f q2)⁻¹ =
            f (p1 * q2 + p2 * q1) * (f (q1 * q2))⁻¹ := by
          simp only [map_add, map_mul]; field_simp
        simp [he, hs]
      · refine Or.inr ⟨p1 * q2 + p2 * q1, q1 * q2, hs, mul_ne_zero hq1 hq2, ?_, ?_⟩
        · have d1 := hf0 hq1; have d2 := hf0 hq2
          simp only [map_add, map_mul]; field_simp
        · apply p3_mvVal_add (mul_ne_zero hp1 hq2) (mul_ne_zero hp2 hq1) hs
          · rw [p3_mvVal_mul hq1 hq2, p3_mvVal_mul hp1 hq2]; exact p3_zLe_add h1 (Or.inl rfl)
          · rw [p3_mvVal_mul hq1 hq2, p3_mvVal_mul hp2 hq1, add_comm (p3_mvVal q1)]
            exact p3_zLe_add h2 (Or.inl rfl)
  · rintro _ (rfl | ⟨p, q, hp, hq, rfl, h⟩)
    · exact Or.inl neg_zero
    · refine Or.inr ⟨-p, q, neg_ne_zero.mpr hp, hq, by simp [neg_mul], ?_⟩
      have hn : p3_mvVal (-p) = p3_mvVal p := by
        rw [show -p = MvPolynomial.C (-1) * p by simp,
          p3_mvVal_mul (MvPolynomial.C_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)) hp,
          p3_mvVal_C (neg_ne_zero.mpr one_ne_zero), zero_add]
      rwa [hn]
  · intro z
    by_cases hz : z = 0
    · exact Or.inl (Or.inl hz)
    · rcases IsFractionRing.div_surjective (A := p3_Mv S) z with ⟨p, q, hq, rfl⟩
      have hq' : q ≠ 0 := nonZeroDivisors.ne_zero hq
      have hp : p ≠ 0 := fun h => hz (by simp [h])
      rcases p3_zLe_total (p3_mvVal q) (p3_mvVal p) with h | h
      · exact Or.inl (Or.inr ⟨p, q, hp, hq', div_eq_mul_inv _ _, h⟩)
      · exact Or.inr (Or.inr ⟨q, p, hq', hp, by rw [inv_div, div_eq_mul_inv], h⟩)

private lemma p3_frVal_ratio {S : Type} [LinearOrder S] {p q : p3_Mv S} (hp : p ≠ 0) (hq : q ≠ 0) :
    algebraMap (p3_Mv S) (p3_Fr S) p * (algebraMap (p3_Mv S) (p3_Fr S) q)⁻¹ ∈
      p3_frValSubring S ↔ p3_zLe (p3_mvVal q) (p3_mvVal p) := by
  let f := algebraMap (p3_Mv S) (p3_Fr S)
  have hinj := IsFractionRing.injective (p3_Mv S) (p3_Fr S)
  have hf0 : ∀ {r : p3_Mv S}, r ≠ 0 → f r ≠ 0 := fun hr => (map_ne_zero_iff f hinj).mpr hr
  refine ⟨fun h => ?_, fun h => Or.inr ⟨p, q, hp, hq, rfl, h⟩⟩
  rcases h with h0 | ⟨p', q', hp', hq', he, hle⟩
  · exact False.elim (mul_ne_zero (hf0 hp) (inv_ne_zero (hf0 hq)) h0)
  · have d1 := hf0 hq; have d2 := hf0 hq'
    have hm : p * q' = p' * q := hinj (by
      rw [map_mul, map_mul]; exact (div_eq_div_iff d1 d2).mp
        (by simpa only [div_eq_mul_inv] using he))
    have hv := congr_arg p3_mvVal hm
    rw [p3_mvVal_mul hp hq', p3_mvVal_mul hp' hq] at hv
    have h1 := p3_zLe_add hle (Or.inl rfl : p3_zLe (p3_mvVal q) (p3_mvVal q))
    rw [← hv, add_comm (p3_mvVal q')] at h1
    rcases h1 with e | hp''
    · exact Or.inl (add_right_cancel e)
    · rw [add_sub_add_right_eq_sub] at hp''; exact Or.inr hp''

private lemma p3_spineModelValuation_spec (S : Type) [LinearOrder S] :
    ExtendsMonomialValuation S (spineModelValuation S) := by
  apply Classical.epsilon_spec (p := ExtendsMonomialValuation S)
  let O := p3_frValSubring S
  let g := algebraMap (p3_Fr S) (SpineModel S)
  rcases IsLocalRing.exists_factor_valuationRing (g.comp O.subtype) with ⟨V, hV, hloc⟩
  have hcom : ∀ z : p3_Fr S, g z ∈ V ↔ z ∈ O := fun z => by
    refine ⟨fun hz => Classical.byContradiction fun hnz => ?_, fun hz => hV ⟨z, hz⟩⟩
    have hz0 : z ≠ 0 := fun h => hnz (h ▸ O.zero_mem)
    have hzi : z⁻¹ ∈ O := (O.mem_or_inv_mem z).resolve_left hnz
    have huV : IsUnit ((g.comp O.subtype).codRestrict V.toSubring hV ⟨z⁻¹, hzi⟩) :=
      ⟨⟨⟨g z⁻¹, hV ⟨z⁻¹, hzi⟩⟩, ⟨g z, hz⟩,
        Subtype.ext (by change g z⁻¹ * g z = 1; rw [← map_mul, inv_mul_cancel₀ hz0, map_one]),
        Subtype.ext (by change g z * g z⁻¹ = 1; rw [← map_mul, mul_inv_cancel₀ hz0, map_one])⟩, rfl⟩
    rcases hloc.1 _ huV with ⟨u, hu⟩
    have hmul : (u.inv : p3_Fr S) * z⁻¹ = 1 := by
      have h := congr_arg Subtype.val u.inv_val; rwa [hu] at h
    have heq : (u.inv : p3_Fr S) = z := by
      have h := congr_arg (· * z) hmul; rwa [mul_assoc, inv_mul_cancel₀ hz0, mul_one, one_mul] at h
    exact hnz (heq ▸ u.inv.2)
  refine ⟨V, fun p q hp hq => ?_⟩
  change g (algebraMap _ _ p) * (g (algebraMap _ _ q))⁻¹ ∈ V ↔ _
  rw [← map_inv₀, ← map_mul, hcom, p3_frVal_ratio hp hq, p3_mvVal_le_iff hp hq]; rfl

private lemma p3_topS_iff {S : Type*} [LinearOrder S] {g : S →₀ ℤ} (hg : IsTopSupportPos g) :
    ∃ s₀ : S, ∀ s : S,
      (∃ n : ℕ, 0 < n ∧ p3_zLe (Finsupp.single s 1) (n • g)) ↔ s ≤ s₀ := by
  rcases hg with ⟨s₀, hs₀, hm₀, hp₀⟩
  refine ⟨s₀, fun s => ⟨?_, fun hle => ⟨2, by omega, Or.inr ?_⟩⟩⟩
  · rintro ⟨n, _, hle⟩
    by_contra hns
    have hlt : s₀ < s := lt_of_not_ge hns
    have hgs : g s = 0 := Classical.not_not.mp fun h0 =>
      not_lt_of_ge (hm₀ s (Finsupp.mem_support_iff.mpr h0)) hlt
    have hval : (n • g - Finsupp.single s 1 : S →₀ ℤ) s = -1 := by simp [hgs]
    rcases hle with he | ⟨t, ht, hmt, hpt⟩
    · have h := congr_arg (fun f : S →₀ ℤ => f s) he; simp [hgs] at h
    · have hts : s ≤ t := hmt s (Finsupp.mem_support_iff.mpr (by omega))
      have hle' : t ≤ s := by
        rcases Finset.mem_union.mp (Finsupp.support_sub ht) with h1 | h2
        · exact (hm₀ t (Finsupp.support_smul h1)).trans hlt.le
        · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)).le
      rcases eq_of_le_of_ge hle' hts with rfl; omega
  · have hpos : 0 < (2 • g - Finsupp.single s 1 : S →₀ ℤ) s₀ := by
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, two_nsmul,
        Finsupp.coe_add, Pi.add_apply]
      split_ifs <;> omega
    refine ⟨s₀, Finsupp.mem_support_iff.mpr hpos.ne', fun t ht => ?_, hpos⟩
    rcases Finset.mem_union.mp (Finsupp.support_sub ht) with h1 | h2
    · exact hm₀ t (Finsupp.support_smul h1)
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]; exact hle

private lemma p3_spineModel_pos_top {S : Type} [LinearOrder S] {x : SpineModel S}
    (hx0 : x ≠ 0) (hxnu : x ∈ (spineModelValuation S).nonunits) :
    ∃ s₀ : S, (∀ s : S, (∃ n : ℕ, 0 < n ∧
        x ^ n * (spineGen S s)⁻¹ ∈ spineModelValuation S) ↔ s ≤ s₀) ∧
      ∃ (k : ℕ) (p q : p3_Mv S), 0 < k ∧ p ≠ 0 ∧ q ≠ 0 ∧
        (let r := algebraMap (p3_Fr S) (SpineModel S)
          (algebraMap (p3_Mv S) (p3_Fr S) p * (algebraMap (p3_Mv S) (p3_Fr S) q)⁻¹)
         x ^ k * r⁻¹ ∈ spineModelValuation S ∧ r * (x ^ k)⁻¹ ∈ spineModelValuation S) ∧
        (p3_mvVal p - p3_mvVal q) s₀ > 0 ∧
        ∀ t ∈ (p3_mvVal p - p3_mvVal q).support, t ≤ s₀ := by
  let V := spineModelValuation S
  have hV := p3_spineModelValuation_spec S
  let f : p3_Mv S →+* SpineModel S :=
    (algebraMap (p3_Fr S) (SpineModel S)).comp (algebraMap (p3_Mv S) (p3_Fr S))
  have hratio : ∀ {p q : p3_Mv S}, p ≠ 0 → q ≠ 0 →
      (f p * (f q)⁻¹ ∈ V ↔ p3_zLe (p3_mvVal q) (p3_mvVal p)) := fun hp hq =>
    (hV _ _ hp hq).trans (p3_mvVal_le_iff hp hq).symm
  have _ : IsOrderedAddMonoid (Additive (OrderDual (V.ValueGroup)ˣ)) :=
    { add_le_add_left := fun a b h c => by
        have h' : ((OrderDual.ofDual (Additive.toMul b) : V.ValueGroupˣ) : V.ValueGroup) ≤
            ((OrderDual.ofDual (Additive.toMul a) : V.ValueGroupˣ) : V.ValueGroup) := h
        exact mul_le_mul_left h'
          ((OrderDual.ofDual (Additive.toMul c) : V.ValueGroupˣ) : V.ValueGroup)
      add_le_add_right := fun a b h c => by
        have h' : ((OrderDual.ofDual (Additive.toMul b) : V.ValueGroupˣ) : V.ValueGroup) ≤
            ((OrderDual.ofDual (Additive.toMul a) : V.ValueGroupˣ) : V.ValueGroup) := h
        exact mul_le_mul_right h'
          ((OrderDual.ofDual (Additive.toMul c) : V.ValueGroupˣ) : V.ValueGroup) }
  let _ := Classical.decEq (SpineModel S)
  let mkV : ∀ z : SpineModel S, z ≠ 0 → Additive (OrderDual (V.ValueGroup)ˣ) := fun z hz =>
    Additive.ofMul (OrderDual.toDual (Units.mk0 (V.valuation z) ((Valuation.ne_zero_iff _).mpr hz)))
  rcases p3_exists_nsmul_val_base (K := p3_Fr S) (L := SpineModel S)
    (Γ := Additive (OrderDual (V.ValueGroup)ˣ))
    (fun z => if hz : z = 0 then 0 else mkV z hz)
    (fun a b ha hb => by
      simp only [ha, hb, mul_ne_zero ha hb, ↓reduceDIte]
      exact congr_arg (Additive.ofMul ∘ OrderDual.toDual) (Units.ext (map_mul V.valuation a b)))
    (by simp only [one_ne_zero, ↓reduceDIte]
        exact congr_arg (Additive.ofMul ∘ OrderDual.toDual) (Units.ext (map_one V.valuation)))
    (fun a ha => by
      rw [dif_neg (neg_ne_zero.mpr ha), dif_neg ha]
      exact congr_arg (Additive.ofMul ∘ OrderDual.toDual)
        (Units.ext (Valuation.map_neg V.valuation a)))
    (fun a b ha hb hab => by
      simp only [ha, hb, hab, ↓reduceDIte]
      rcases le_total (mkV a ha) (mkV b hb) with hle | hle
      · rw [min_eq_left hle]
        exact show V.valuation (a + b) ≤ V.valuation a from
          le_trans (V.valuation.map_add a b) (max_le le_rfl hle)
      · rw [min_eq_right hle]
        exact show V.valuation (a + b) ≤ V.valuation b from
          le_trans (V.valuation.map_add a b) (max_le hle le_rfl))
    hx0 (Algebra.IsAlgebraic.isAlgebraic x) with ⟨k, c, hk, hc0, hkc⟩
  have hxk0 : x ^ k ≠ 0 := pow_ne_zero k hx0
  have hg_inj : Function.Injective (algebraMap (p3_Fr S) (SpineModel S)) :=
    RingHom.injective (algebraMap (p3_Fr S) (SpineModel S))
  have hf_inj : Function.Injective f := hg_inj.comp (IsFractionRing.injective (p3_Mv S) (p3_Fr S))
  have hgc0 : algebraMap (p3_Fr S) (SpineModel S) c ≠ 0 := fun h =>
    hc0 (hg_inj (h.trans (map_zero _).symm))
  have hveq : V.valuation (x ^ k) = V.valuation (algebraMap (p3_Fr S) (SpineModel S) c) := by
    have hpow : ∀ m : ℕ, ((OrderDual.ofDual (Additive.toMul (m • mkV x hx0)) : V.ValueGroupˣ) :
        V.ValueGroup) = V.valuation (x ^ m) := fun m => by
      induction m with
      | zero => rw [zero_nsmul, pow_zero, map_one]; rfl
      | succ m ih =>
        rw [succ_nsmul, pow_succ, map_mul, ← ih]; rfl
    rw [dif_neg hx0, dif_neg hgc0] at hkc
    exact (hpow k).symm.trans (congr_arg (fun u => ((OrderDual.ofDual (Additive.toMul u) :
      V.ValueGroupˣ) : V.ValueGroup)) hkc)
  have hassoc : x ^ k * (algebraMap (p3_Fr S) (SpineModel S) c)⁻¹ ∈ V ∧
      algebraMap (p3_Fr S) (SpineModel S) c * (x ^ k)⁻¹ ∈ V := by
    have hvnz : V.valuation ((algebraMap (p3_Fr S) (SpineModel S)) c) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hgc0
    have h1 : x ^ k * ((algebraMap (p3_Fr S) (SpineModel S)) c)⁻¹ ∈ V := by
      rw [← V.valuation_le_one_iff, map_mul, map_inv₀, hveq, mul_inv_cancel₀ hvnz]
    have h2 : (algebraMap (p3_Fr S) (SpineModel S)) c * (x ^ k)⁻¹ ∈ V := by
      rw [← V.valuation_le_one_iff, map_mul, map_inv₀, hveq, mul_inv_cancel₀ hvnz]
    exact ⟨h1, h2⟩
  rcases IsFractionRing.div_surjective (A := p3_Mv S) c with ⟨p, q, hq, rfl⟩
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hp0 : p ≠ 0 := fun h => hc0 (by simp [h])
  have hrc : algebraMap (p3_Fr S) (SpineModel S)
      (algebraMap (p3_Mv S) (p3_Fr S) p / algebraMap (p3_Mv S) (p3_Fr S) q) =
      f p * (f q)⁻¹ := by simp [f, div_eq_mul_inv]
  have hpos : IsTopSupportPos (p3_mvVal p - p3_mvVal q) := by
    rw [p3_topPos_iff_lt, ← hratio hp0 hq0, ← hratio hq0 hp0]
    have hxV : x ∈ V := Classical.byContradiction fun hnx => by
      have hi : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hnx
      exact ((p3_nonunits_iff V x).mp hxnu).resolve_left hx0 hi
    have hxni : x⁻¹ ∉ V := ((p3_nonunits_iff V x).mp hxnu).resolve_left hx0
    have h1 : f p * (f q)⁻¹ ∈ V := by
      have h := mul_mem (hrc ▸ hassoc.2) (pow_mem hxV k)
      rwa [mul_assoc, inv_mul_cancel₀ hxk0, mul_one] at h
    refine ⟨h1, fun h2 => hxni ?_⟩
    have hxk_i : (x ^ k)⁻¹ ∈ V := by
      have h' := mul_mem (hrc ▸ hassoc.2) h2
      have he' : f p * (f q)⁻¹ * (x ^ k)⁻¹ * (f q * (f p)⁻¹) = (x ^ k)⁻¹ := by
        have fp0 : f p ≠ 0 := (map_ne_zero_iff f hf_inj).mpr hp0
        have fq0 : f q ≠ 0 := (map_ne_zero_iff f hf_inj).mpr hq0
        field_simp
      rwa [he'] at h'
    cases k with
    | zero => omega
    | succ k' =>
      have h := mul_mem (pow_mem hxV k') hxk_i
      have he : x ^ k' * (x ^ (k' + 1))⁻¹ = x⁻¹ := by
        rw [pow_succ, mul_inv_rev, mul_comm (x⁻¹), ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero k' hx0), one_mul]
      rwa [he] at h
  rcases p3_topS_iff hpos with ⟨s₀, hs₀_iff⟩
  rcases hpos with ⟨s₁, hs₁, hm₁, hp₁⟩
  have heqS : s₀ = s₁ := le_antisymm
    (by rcases (p3_topS_iff ⟨s₁, hs₁, hm₁, hp₁⟩) with ⟨s₁', h1'⟩
        have : s₀ ≤ s₁ := by
          by_contra hlt; have hgt : s₁ < s₀ := lt_of_not_ge hlt
          rcases (hs₀_iff s₀).mpr le_rfl with ⟨n, hn, hle⟩
          have hg0 : (p3_mvVal p - p3_mvVal q) s₀ = 0 := Classical.not_not.mp fun h0 =>
            not_lt_of_ge (hm₁ s₀ (Finsupp.mem_support_iff.mpr h0)) hgt
          rcases hle with e | ⟨t, ht, hmt, hpt⟩
          · have h := congr_arg (fun w : S →₀ ℤ => w s₀) e
            rw [Finsupp.single_eq_same, Finsupp.coe_smul, Pi.smul_apply, hg0, nsmul_zero] at h
            omega
          · have h1 := hmt s₀ (Finsupp.mem_support_iff.mpr (by
              rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, hg0, nsmul_zero,
                Finsupp.single_eq_same]; omega))
            have h2 : t ≤ s₀ := (Finset.mem_union.mp (Finsupp.support_sub ht)).elim
              (fun h => (hm₁ t (Finsupp.support_smul h)).trans hgt.le)
              fun h => (Finset.mem_singleton.mp (Finsupp.support_single_subset h)).le
            rcases eq_of_le_of_ge h2 h1 with rfl
            rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, hg0, nsmul_zero,
              Finsupp.single_eq_same] at hpt; omega
        exact this)
    ((hs₀_iff s₁).mp ⟨2, by omega, Or.inr (by
      have hp' : 0 < (2 • (p3_mvVal p - p3_mvVal q) - Finsupp.single s₁ 1 : S →₀ ℤ) s₁ := by
        change 0 < 2 * (p3_mvVal p - p3_mvVal q) s₁ - (Finsupp.single s₁ (1 : ℤ)) s₁
        rw [Finsupp.single_eq_same]; omega
      exact ⟨s₁, Finsupp.mem_support_iff.mpr hp'.ne', fun t ht =>
        (Finset.mem_union.mp (Finsupp.support_sub ht)).elim
          (fun h => hm₁ t (Finsupp.support_smul h))
          (fun h => (Finset.mem_singleton.mp (Finsupp.support_single_subset h)).le), hp'⟩)⟩)
  subst heqS
  have hpowVal : ∀ {a : p3_Mv S}, a ≠ 0 → ∀ m : ℕ, p3_mvVal (a ^ m) = m • p3_mvVal a := by
    intro a ha m; induction m with
    | zero => simp [p3_mvVal_one]
    | succ m ih => rw [pow_succ, p3_mvVal_mul (pow_ne_zero m ha) ha, ih, succ_nsmul]
  refine ⟨s₀, fun s => ?_, k, p, q, hk, hp0, hq0, by simpa [div_eq_mul_inv] using hassoc,
    hp₁, hm₁⟩
  rw [← hs₀_iff s]
  have fp0 : f p ≠ 0 := (map_ne_zero_iff f hf_inj).mpr hp0
  have fq0 : f q ≠ 0 := (map_ne_zero_iff f hf_inj).mpr hq0
  have hts : spineGen S s = f (MvPolynomial.X s) := rfl
  have hts0 : f (MvPolynomial.X s) ≠ 0 := (map_ne_zero_iff f hf_inj).mpr (MvPolynomial.X_ne_zero s)
  refine ⟨fun ⟨n, hn, hmem⟩ => ⟨n, hn, ?_⟩, fun ⟨n, hn, hle⟩ => ⟨n * k, Nat.mul_pos hn hk, ?_⟩⟩
  · have h1 : (f p) ^ n * ((f q) ^ n * (f (MvPolynomial.X s)) ^ k)⁻¹ ∈ V := by
      have ha := pow_mem hmem k
      have hb := pow_mem (hrc ▸ hassoc.2) n
      have hc := mul_mem ha hb
      have hfp := (map_ne_zero_iff f hf_inj).mpr hp0
      have hfq := (map_ne_zero_iff f hf_inj).mpr hq0
      have hts0 := (map_ne_zero_iff f hf_inj).mpr (MvPolynomial.X_ne_zero s)
      have hnk : (x ^ n) ^ k = (x ^ k) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
      have he : (x ^ n * (f (MvPolynomial.X s))⁻¹) ^ k * (f p * (f q)⁻¹ * (x ^ k)⁻¹) ^ n =
          f p ^ n * (f q ^ n * f (MvPolynomial.X s) ^ k)⁻¹ := by
        rw [mul_pow, hnk, inv_pow, mul_pow, mul_pow, inv_pow, mul_inv_rev, inv_pow]
        field_simp
      change f p ^ n * (f q ^ n * f (MvPolynomial.X s) ^ k)⁻¹ ∈ V; rwa [← he]
    rw [← map_pow, ← map_pow, ← map_pow, ← map_mul,
      hratio (pow_ne_zero n hp0) (mul_ne_zero (pow_ne_zero n hq0)
        (pow_ne_zero k (MvPolynomial.X_ne_zero s))),
      p3_mvVal_mul (pow_ne_zero n hq0) (pow_ne_zero k (MvPolynomial.X_ne_zero s)),
      hpowVal hp0, hpowVal hq0, hpowVal (MvPolynomial.X_ne_zero s), p3_mvVal_X] at h1
    have h1s : p3_zLe (k • Finsupp.single s 1) (n • (p3_mvVal p - p3_mvVal q)) := by
      rw [smul_sub]
      have h := p3_zLe_add h1 (Or.inl rfl : p3_zLe (-(n • p3_mvVal q)) (-(n • p3_mvVal q)))
      simpa [sub_eq_add_neg, add_comm, add_left_comm] using h
    have h1le : p3_zLe (Finsupp.single s 1) (k • Finsupp.single s 1) := by
      by_cases hk1 : k = 1
      · rw [hk1, one_smul]; exact Or.inl rfl
      · refine Or.inr ⟨s, ?_, ?_, ?_⟩
        · simp; omega
        · intro t ht; simp only [Finsupp.mem_support_iff, Finsupp.coe_sub, Finsupp.coe_smul,
            Pi.sub_apply, Pi.smul_apply, Finsupp.single_apply] at ht
          by_cases hts' : s = t
          · exact hts'.ge
          · simp [hts'] at ht
        · simp; omega
    exact p3_zLe_trans h1le h1s
  · have h1 : f (p ^ n) * (f (q ^ n * MvPolynomial.X s))⁻¹ ∈ V := by
      rw [hratio (pow_ne_zero n hp0)
          (mul_ne_zero (pow_ne_zero n hq0) (MvPolynomial.X_ne_zero s)),
        p3_mvVal_mul (pow_ne_zero n hq0) (MvPolynomial.X_ne_zero s),
        hpowVal hp0, hpowVal hq0, p3_mvVal_X]
      rw [smul_sub] at hle
      have h := p3_zLe_add (Or.inl rfl : p3_zLe (n • p3_mvVal q) (n • p3_mvVal q)) hle
      simpa [sub_eq_add_neg, add_assoc] using h
    have hb := pow_mem (hrc ▸ hassoc.1) n
    have hc := mul_mem hb h1
    have hfp := (map_ne_zero_iff f hf_inj).mpr hp0
    have hfq := (map_ne_zero_iff f hf_inj).mpr hq0
    have hts0 := (map_ne_zero_iff f hf_inj).mpr (MvPolynomial.X_ne_zero s)
    change x ^ (n * k) * (f (MvPolynomial.X s))⁻¹ ∈ V
    have hnk : x ^ (n * k) = (x ^ k) ^ n := by rw [mul_comm, pow_mul]
    rw [map_pow, map_mul, map_pow] at hc
    have he : (x ^ k * (f p * (f q)⁻¹)⁻¹) ^ n * (f p ^ n * (f q ^ n * f (MvPolynomial.X s))⁻¹) =
        x ^ (n * k) * (f (MvPolynomial.X s))⁻¹ := by
      rw [hnk, mul_pow, mul_inv_rev, inv_inv, mul_pow, inv_pow, mul_inv_rev]; field_simp
    rwa [← he]

private lemma p3_spineModel_gen_pos (S : Type) [LinearOrder S] (s : S) :
    spineIsPosVal (spineGen S s) ∧
      ∀ s' : S, (∃ n : ℕ, 0 < n ∧
        (spineGen S s) ^ n * (spineGen S s')⁻¹ ∈ spineModelValuation S) ↔ s' ≤ s := by
  let V := spineModelValuation S
  have hV := p3_spineModelValuation_spec S
  let f : p3_Mv S →+* SpineModel S :=
    (algebraMap (p3_Fr S) (SpineModel S)).comp (algebraMap (p3_Mv S) (p3_Fr S))
  have hratio : ∀ {p q : p3_Mv S}, p ≠ 0 → q ≠ 0 →
      (f p * (f q)⁻¹ ∈ V ↔ p3_zLe (p3_mvVal q) (p3_mvVal p)) := fun hp hq =>
    (hV _ _ hp hq).trans (p3_mvVal_le_iff hp hq).symm
  have hne : spineGen S s ≠ 0 := fun h => MvPolynomial.X_ne_zero s
    ((RingHom.injective (algebraMap (p3_Fr S) (SpineModel S))).comp
      (IsFractionRing.injective (p3_Mv S) (p3_Fr S)) (h.trans f.map_zero.symm))
  have hpos1 : IsTopSupportPos (Finsupp.single s (1 : ℤ)) :=
    ⟨s, by simp, fun t ht => (Finset.mem_singleton.mp (Finsupp.support_single_subset ht)).le,
      by simp⟩
  have h1s : spineGen S s * (1 : SpineModel S)⁻¹ ∈ V := by
    change f (MvPolynomial.X s) * (1 : SpineModel S)⁻¹ ∈ V
    rw [show (1 : SpineModel S) = f 1 from f.map_one.symm]
    exact (hratio (MvPolynomial.X_ne_zero s) one_ne_zero).mpr
      (by rw [p3_mvVal_one, p3_mvVal_X]; exact Or.inr (by simpa using hpos1))
  have hns1 : (1 : SpineModel S) * (spineGen S s)⁻¹ ∉ V := by
    change (1 : SpineModel S) * (f (MvPolynomial.X s))⁻¹ ∉ V
    rw [show (1 : SpineModel S) = f 1 from f.map_one.symm,
      hratio one_ne_zero (MvPolynomial.X_ne_zero s), p3_mvVal_one, p3_mvVal_X]
    exact (p3_topPos_iff_lt.mp (by simpa using hpos1)).2
  have hsp : spineIsPosVal (spineGen S s) :=
    ⟨hne, Or.inr ⟨one_ne_zero, h1s⟩, fun h => hns1 (h.resolve_left one_ne_zero).2⟩
  refine ⟨hsp, fun s' => ?_⟩
  have hnu : spineGen S s ∈ V.nonunits :=
    (p3_nonunits_iff V _).mpr (Or.inr (by simpa using hns1))
  have hpowX : ∀ n : ℕ, p3_mvVal ((MvPolynomial.X s : p3_Mv S) ^ n) =
      n • Finsupp.single s 1 := fun n => by
    induction n with
    | zero => simp [p3_mvVal_one]
    | succ n ih =>
      rw [pow_succ, p3_mvVal_mul (pow_ne_zero n (MvPolynomial.X_ne_zero s))
        (MvPolynomial.X_ne_zero s),
        ih, p3_mvVal_X, succ_nsmul]
  have hiff : ∀ n : ℕ, (spineGen S s) ^ n * (spineGen S s')⁻¹ ∈ V ↔
      p3_zLe (Finsupp.single s' 1) (n • Finsupp.single s 1) := fun n => by
    change f (MvPolynomial.X s) ^ n * (f (MvPolynomial.X s'))⁻¹ ∈ V ↔ _
    rw [← map_pow, hratio (pow_ne_zero n (MvPolynomial.X_ne_zero s)) (MvPolynomial.X_ne_zero s'),
      p3_mvVal_X, hpowX]
  refine ⟨fun ⟨n, _, hm⟩ => ?_, fun hle => ⟨1, Nat.one_pos, (hiff 1).mpr ?_⟩⟩
  · have hle := (hiff n).mp hm
    by_contra hns; have hlt : s < s' := lt_of_not_ge hns
    rcases hle with e | ⟨t, ht, hmt, hpt⟩
    · have h := congr_arg (fun w : S →₀ ℤ => w s') e; simp [hlt.ne] at h
    · have h1 := hmt s' (Finsupp.mem_support_iff.mpr (by simp [hlt.ne]))
      have h2 : t ≤ s' := (Finset.mem_union.mp (Finsupp.support_sub ht)).elim
        (fun h => (Finset.mem_singleton.mp
          (Finsupp.support_single_subset (Finsupp.support_smul h))).le.trans hlt.le)
        fun h => (Finset.mem_singleton.mp (Finsupp.support_single_subset h)).le
      rcases eq_of_le_of_ge h2 h1 with rfl; simp [hlt.ne] at hpt
  · rw [one_smul]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inl rfl
    · refine Or.inr ⟨s, ?_, fun t ht => ?_, ?_⟩
      · simp [hlt.ne']
      · rcases Finset.mem_union.mp (Finsupp.support_sub ht) with h | h
        · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h)).le
        · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h)).le.trans hlt.le
      · simp [hlt.ne']

private lemma p3_spineModel_cdom_gen (S : Type) [LinearOrder S] (s₁ s₂ : S) :
    spineCdom (spineGen S s₁) (spineGen S s₂) ↔ s₁ ≤ s₂ := by
  rcases p3_spineModel_gen_pos S s₁ with ⟨hp1, hi1⟩
  rcases p3_spineModel_gen_pos S s₂ with ⟨hp2, hi2⟩
  have hnu : ∀ {x : SpineModel S}, spineIsPosVal x → x ∈ (spineModelValuation S).nonunits :=
    fun {x} h => (p3_nonunits_iff _ _).mpr (Or.inr fun hi =>
      h.2.2 (Or.inr ⟨h.1, by change (1 : SpineModel S) * x⁻¹ ∈ _; rwa [one_mul]⟩))
  have hc : spineCdom (spineGen S s₁) (spineGen S s₂) =
      spineModelCdom S (spineGen S s₁) (spineGen S s₂) := rfl
  rw [hc]; dsimp only [spineModelCdom]
  exact ⟨fun h => (hi2 s₁).mp (h.2.2.2.2 s₁ ((hi1 s₁).mpr le_rfl)),
    fun h => ⟨hp1.1, hp2.1, hnu hp1, hnu hp2, fun s hs => (hi2 s).mpr (((hi1 s).mp hs).trans h)⟩⟩

private lemma p3_spineModel_ax (S : Type) [LinearOrder S] [Nonempty S]
    [NoMinOrder S] [NoMaxOrder S] [DenselyOrdered S] : p3_SpineAx (SpineModel S) := by
  let V := spineModelValuation S
  have hV := p3_spineModelValuation_spec S
  have hnu_iff : ∀ x : SpineModel S, spineIsPosVal x ↔ x ≠ 0 ∧ x ∈ V.nonunits := fun x => by
    change (x ≠ 0 ∧ spineModelVdiv S 1 x ∧ ¬ spineModelVdiv S x 1) ↔ x ≠ 0 ∧ x ∈ V.nonunits
    rw [p3_nonunits_iff]; by_cases hx : x = 0
    · simp [hx]
    · dsimp only [spineModelVdiv]; rw [inv_one, mul_one, one_mul]
      exact ⟨fun ⟨_, _, h⟩ => ⟨hx, Or.inr fun hi => h (Or.inr ⟨hx, hi⟩)⟩,
        fun ⟨_, h⟩ => ⟨hx, Or.inr ⟨one_ne_zero, (V.mem_or_inv_mem x).resolve_right
          (h.resolve_left hx)⟩, fun h2 => (h.resolve_left hx) (h2.resolve_left one_ne_zero).2⟩⟩
  refine
    { compat := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      charZero := inferInstance
      algClosed := inferInstance
      vdiv_total := fun x y => by
        by_cases hx : x = 0
        · exact Or.inr (Or.inl hx)
        · by_cases hy : y = 0
          · exact Or.inl (Or.inl hy)
          · rcases V.mem_or_inv_mem (y * x⁻¹) with h | h
            · exact Or.inl (Or.inr ⟨hx, h⟩)
            · rw [mul_inv_rev, inv_inv] at h; exact Or.inr (Or.inr ⟨hy, h⟩)
      vdiv_trans := fun {x y z} h1 h2 => by
        change spineModelVdiv S x y at h1; change spineModelVdiv S y z at h2
        change spineModelVdiv S x z
        rcases h2 with rfl | ⟨hy, h2'⟩
        · exact Or.inl rfl
        · rcases h1 with rfl | ⟨hx, h1'⟩
          · exact False.elim (hy rfl)
          · exact Or.inr ⟨hx, by
              have h := mul_mem h2' h1'; convert h using 1; field_simp⟩
      vdiv_zero := fun _ => Or.inl rfl
      not_zero_vdiv_one := fun h => h.elim one_ne_zero fun g => g.1 rfl
      vdiv_mul_r := fun {x y} h z => by
        change spineModelVdiv S x y at h; change spineModelVdiv S (x * z) (y * z)
        by_cases hz : z = 0
        · rw [hz, mul_zero, mul_zero]; exact Or.inl rfl
        · rcases h with rfl | ⟨hx, h'⟩
          · rw [zero_mul]; exact Or.inl rfl
          · refine Or.inr ⟨mul_ne_zero hx hz, ?_⟩
            change (y * z) * (x * z)⁻¹ ∈ V
            have he : (y * z) * (x * z)⁻¹ = y * x⁻¹ := by field_simp
            rwa [he]
      vdiv_cancel := fun {x y z} hx h => by
        change spineModelVdiv S (x * y) (x * z) at h; change spineModelVdiv S y z
        rcases h with h0 | ⟨hxy, h'⟩
        · exact Or.inl ((mul_eq_zero.mp h0).resolve_left hx)
        · have hy : y ≠ 0 := right_ne_zero_of_mul hxy
          refine Or.inr ⟨hy, ?_⟩; change z * y⁻¹ ∈ V
          change (x * z) * (x * y)⁻¹ ∈ V at h'
          have he : z * y⁻¹ = (x * z) * (x * y)⁻¹ := by field_simp
          rwa [he]
      vdiv_add := fun {z x y} h1 h2 => by
        change spineModelVdiv S z x at h1; change spineModelVdiv S z y at h2
        change spineModelVdiv S z (x + y)
        by_cases hxy : x + y = 0
        · exact Or.inl hxy
        · by_cases hz : z = 0
          · subst hz
            have hx0 : x = 0 := h1.resolve_right fun h => h.1 rfl
            have hy0 : y = 0 := h2.resolve_right fun h => h.1 rfl
            exact False.elim (hxy (by simp [hx0, hy0]))
          · refine Or.inr ⟨hz, ?_⟩
            change (x + y) * z⁻¹ ∈ V; rw [add_mul]
            have m1 : x * z⁻¹ ∈ V := h1.elim
              (fun e => by change x = 0 at e; simp [e, V.zero_mem]) And.right
            have m2 : y * z⁻¹ ∈ V := h2.elim
              (fun e => by change y = 0 at e; simp [e, V.zero_mem]) And.right
            exact add_mem m1 m2
      vdiv_neg_one := Or.inr ⟨one_ne_zero, by
        change (-1 : SpineModel S) * 1⁻¹ ∈ V; simp [V.one_mem]⟩
      vdiv_nat_succ := fun n => by
        let f : p3_Mv S →+* SpineModel S :=
          (algebraMap (p3_Fr S) (SpineModel S)).comp (algebraMap (p3_Mv S) (p3_Fr S))
        have hn : ((n + 1 : ℕ) : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcn : (MvPolynomial.C ((n + 1 : ℕ) : AlgebraicClosure ℚ) : p3_Mv S) ≠ 0 :=
          MvPolynomial.C_ne_zero.mpr hn
        refine Or.inr ⟨Nat.cast_ne_zero.mpr (by omega), ?_⟩
        have he : (1 : SpineModel S) * ((n + 1 : ℕ) : SpineModel S)⁻¹ =
            f 1 * (f (MvPolynomial.C ((n + 1 : ℕ) : AlgebraicClosure ℚ)))⁻¹ := by
          simp [f]
        change (1 : SpineModel S) * ((n + 1 : ℕ) : SpineModel S)⁻¹ ∈ V
        have hv := hV 1 (MvPolynomial.C ((n + 1 : ℕ) : AlgebraicClosure ℚ)) one_ne_zero hcn
        rw [he]; exact (hv.trans (p3_mvVal_le_iff one_ne_zero hcn).symm).mpr
          (by rw [p3_mvVal_one, p3_mvVal_C hn]; exact Or.inl rfl)
      exists_pos := ⟨spineGen S (Classical.arbitrary S), (p3_spineModel_gen_pos S _).1⟩
      cdom_dom := fun h => ⟨(hnu_iff _).mpr ⟨h.1, h.2.2.1⟩, (hnu_iff _).mpr ⟨h.2.1, h.2.2.2.1⟩⟩
      cdom_total := fun {x y} hx hy => by
        rcases (hnu_iff x).mp hx with ⟨hx0, hxn⟩; rcases (hnu_iff y).mp hy with ⟨hy0, hyn⟩
        rcases p3_spineModel_pos_top hx0 hxn with ⟨sx, hsx, _⟩
        rcases p3_spineModel_pos_top hy0 hyn with ⟨sy, hsy, _⟩
        rcases le_total sx sy with h | h
        · exact Or.inl ⟨hx0, hy0, hxn, hyn, fun s hs => (hsy s).mpr (((hsx s).mp hs).trans h)⟩
        · exact Or.inr ⟨hy0, hx0, hyn, hxn, fun s hs => (hsx s).mpr (((hsy s).mp hs).trans h)⟩
      cdom_trans := fun h1 h2 =>
        ⟨h1.1, h2.2.1, h1.2.2.1, h2.2.2.2.1, fun s hs => h2.2.2.2.2 s (h1.2.2.2.2 s hs)⟩
      cdom_of_vdiv := fun {x y} hx hy0 hvd => by
        change spineModelVdiv S x y at hvd; change spineModelCdom S x y
        rcases (hnu_iff x).mp hx with ⟨hx0, hxn⟩
        have hxy : y * x⁻¹ ∈ V := (hvd.resolve_left hy0).2
        have hyn : y ∈ V.nonunits := (p3_nonunits_iff V y).mpr (Or.inr fun hyi =>
          ((p3_nonunits_iff V x).mp hxn).resolve_left hx0
            (by have h := mul_mem hyi hxy; rwa [inv_mul_cancel_left₀ hy0] at h))
        refine ⟨hx0, hy0, hxn, hyn, fun s ⟨n, hn, hm⟩ => ⟨n, hn, ?_⟩⟩
        have h := mul_mem (pow_mem hxy n) hm
        have h' : (y * x⁻¹) ^ n * (x ^ n * (spineGen S s)⁻¹) = y ^ n * (spineGen S s)⁻¹ := by
          rw [mul_pow, inv_pow]; have := pow_ne_zero n hx0; field_simp
        rwa [← h']
      cdom_mul := fun {x y z} hxz hyz => by
        change spineModelCdom S x z at hxz; change spineModelCdom S y z at hyz
        change spineModelCdom S (x * y) z
        have hxy0 : x * y ≠ 0 := mul_ne_zero hxz.1 hyz.1
        have hxV : x ∈ V := (V.mem_or_inv_mem x).resolve_right
          (((p3_nonunits_iff V x).mp hxz.2.2.1).resolve_left hxz.1)
        have hxyn : x * y ∈ V.nonunits := (p3_nonunits_iff V _).mpr (Or.inr fun hi =>
          ((p3_nonunits_iff V y).mp hyz.2.2.1).resolve_left hyz.1
            (by have h := mul_mem hi hxV; rwa [mul_inv_rev, inv_mul_cancel_right₀ hxz.1] at h))
        refine ⟨hxy0, hxz.2.1, hxyn, hxz.2.2.2.1, fun s ⟨n, hn, hm⟩ => ?_⟩
        rcases p3_spineModel_pos_top hxz.1 hxz.2.2.1 with ⟨sx, hsx, _⟩
        rcases p3_spineModel_pos_top hyz.1 hyz.2.2.1 with ⟨sy, hsy, _⟩
        rcases p3_spineModel_pos_top hxz.2.1 hxz.2.2.2.1 with ⟨sz, hsz, _⟩
        have hxz' : sx ≤ sz := (hsz sx).mp (hxz.2.2.2.2 sx ((hsx sx).mpr le_rfl))
        have hyz' : sy ≤ sz := (hsz sy).mp (hyz.2.2.2.2 sy ((hsy sy).mpr le_rfl))
        rcases le_total sx sy with hle | hle
        · refine (hsz s).mpr (le_trans ?_ hyz')
          by_cases hxyv : y * x⁻¹ ∈ V
          · refine (hsy s).mp ⟨2 * n, by omega, ?_⟩
            have h := mul_mem (pow_mem hxyv n) hm
            have he : (y * x⁻¹) ^ n * ((x * y) ^ n * (spineGen S s)⁻¹) =
                y ^ (2 * n) * (spineGen S s)⁻¹ := by
              rw [show 2 * n = n + n by omega, pow_add, mul_pow, mul_pow]
              rw [inv_pow]; have := pow_ne_zero n hxz.1; field_simp
            rwa [← he]
          · have hyxv : x * y⁻¹ ∈ V := by
              simpa [mul_inv_rev] using (V.mem_or_inv_mem (y * x⁻¹)).resolve_left hxyv
            refine le_trans ((hsx s).mp ⟨2 * n, by omega, ?_⟩) hle
            have h := mul_mem (pow_mem hyxv n) hm
            have he : (x * y⁻¹) ^ n * ((x * y) ^ n * (spineGen S s)⁻¹) =
                x ^ (2 * n) * (spineGen S s)⁻¹ := by
              rw [show 2 * n = n + n by omega, pow_add, mul_pow, mul_pow]
              rw [inv_pow]; have := pow_ne_zero n hyz.1; field_simp
            rwa [← he]
        · refine (hsz s).mpr (le_trans ?_ hxz')
          by_cases hxyv : y * x⁻¹ ∈ V
          · refine le_trans ((hsy s).mp ⟨2 * n, by omega, ?_⟩) hle
            have h := mul_mem (pow_mem hxyv n) hm
            have he : (y * x⁻¹) ^ n * ((x * y) ^ n * (spineGen S s)⁻¹) =
                y ^ (2 * n) * (spineGen S s)⁻¹ := by
              rw [show 2 * n = n + n by omega, pow_add, mul_pow, mul_pow]
              rw [inv_pow]; have := pow_ne_zero n hxz.1; field_simp
            rwa [← he]
          · have hyxv : x * y⁻¹ ∈ V := by
              simpa [mul_inv_rev] using (V.mem_or_inv_mem (y * x⁻¹)).resolve_left hxyv
            refine (hsx s).mp ⟨2 * n, by omega, ?_⟩
            have h := mul_mem (pow_mem hyxv n) hm
            have he : (x * y⁻¹) ^ n * ((x * y) ^ n * (spineGen S s)⁻¹) =
                x ^ (2 * n) * (spineGen S s)⁻¹ := by
              rw [show 2 * n = n + n by omega, pow_add, mul_pow, mul_pow]
              rw [inv_pow]; have := pow_ne_zero n hyz.1; field_simp
            rwa [← he]
      cdom_no_min := fun {x} hx => by
        rcases (hnu_iff x).mp hx with ⟨hx0, hxn⟩
        rcases p3_spineModel_pos_top hx0 hxn with ⟨sx, hsx, _⟩
        rcases exists_lt sx with ⟨s₁, hs₁⟩
        rcases p3_spineModel_gen_pos S s₁ with ⟨hp1, hi1⟩
        exact ⟨spineGen S s₁, hp1, fun hc =>
          not_lt_of_ge ((hi1 sx).mp (hc.2.2.2.2 sx ((hsx sx).mpr le_rfl))) hs₁⟩
      cdom_no_max := fun {x} hx => by
        rcases (hnu_iff x).mp hx with ⟨hx0, hxn⟩
        rcases p3_spineModel_pos_top hx0 hxn with ⟨sx, hsx, _⟩
        rcases exists_gt sx with ⟨s₂, hs₂⟩
        rcases p3_spineModel_gen_pos S s₂ with ⟨hp2, hi2⟩
        exact ⟨spineGen S s₂, hp2, fun hc =>
          not_lt_of_ge ((hsx s₂).mp (hc.2.2.2.2 s₂ ((hi2 s₂).mpr le_rfl))) hs₂⟩
      cdom_dense := fun {x y} hx hy hn => by
        rcases (hnu_iff x).mp hx with ⟨hx0, hxn⟩; rcases (hnu_iff y).mp hy with ⟨hy0, hyn⟩
        rcases p3_spineModel_pos_top hx0 hxn with ⟨sx, hsx, _⟩
        rcases p3_spineModel_pos_top hy0 hyn with ⟨sy, hsy, _⟩
        have hlt : sx < sy := lt_of_not_ge fun hle =>
          hn ⟨hy0, hx0, hyn, hxn, fun s hs => (hsx s).mpr (((hsy s).mp hs).trans hle)⟩
        rcases exists_between hlt with ⟨sz, h1, h2⟩
        rcases p3_spineModel_gen_pos S sz with ⟨hpz, hiz⟩
        exact ⟨spineGen S sz, hpz,
          fun hc => not_lt_of_ge ((hsx sz).mp (hc.2.2.2.2 sz ((hiz sz).mpr le_rfl))) h1,
          fun hc => not_lt_of_ge ((hiz sy).mp (hc.2.2.2.2 sy ((hsy sy).mpr le_rfl))) h2⟩ }

/-- For every nonempty dense linear order without endpoints `S`, the canonical valued algebraically
closed field `SpineModel S` is a model of `spineACVFTheory`, with generators `spineGen S s` of
strictly positive valuation realizing the spine order `S`. -/
theorem spineModel_isModel (S : Type) [LinearOrder S] [Nonempty S]
    [NoMinOrder S] [NoMaxOrder S] [DenselyOrdered S] :
    spineACVFTheory.Model (SpineModel S) ∧
      (∀ s : S, spineIsPosVal (spineGen S s)) ∧
      (∀ s₁ s₂ : S, spineCdom (spineGen S s₁) (spineGen S s₂) ↔ s₁ ≤ s₂) :=
  ⟨p3_model_of_spineAx (p3_spineModel_ax S), fun s => (p3_spineModel_gen_pos S s).1,
    p3_spineModel_cdom_gen S⟩

private lemma p3_embed_spineModel {S M : Type} [LinearOrder S]
    [spineLang.Structure M] [Field M] (A : p3_SpineAx M)
    (t : S → M) (htpos : ∀ s : S, spineIsPosVal (t s))
    (htord : ∀ s₁ s₂ : S, s₁ < s₂ → ¬ spineCdom (t s₂) (t s₁)) :
    ∃ ι : spineLang.Embedding (SpineModel S) M, ∀ s : S, ι (spineGen S s) = t s := by
  let _ := Classical.decEq S
  have _ : CharZero M := A.charZero
  have _ : IsAlgClosed M := A.algClosed
  let D := p3_valDOAG A
  have htv : ∀ s : S, t s ≠ 0 ∧ 0 < p3_val A (t s) := fun s => (p3_val_pos_iff A _).mpr (htpos s)
  have htnc : ∀ {s₁ s₂ : S}, s₁ < s₂ → ¬ D.cpre (p3_val A (t s₂)) (p3_val A (t s₁)) :=
    fun h hc => htord _ _ h ((p3_cpre_val_iff A (htpos _) (htpos _)).mp hc)
  have _ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) :=
    (AlgebraicClosure.instIsAlgClosure ℚ).2
  let j₀Alg : AlgebraicClosure ℚ →ₐ[ℚ] M := IsAlgClosed.lift
  let j₀ : AlgebraicClosure ℚ →+* M := j₀Alg.toRingHom
  have hj₀v : ∀ {c : AlgebraicClosure ℚ}, c ≠ 0 → p3_val A (j₀ c) = 0 := fun {c} hc => by
    rcases p3_exists_nsmul_val_base (K := ℚ) (L := AlgebraicClosure ℚ)
      (fun z => p3_val A (j₀ z))
      (fun x y hx hy => by
        rw [map_mul, p3_val_mul A ((map_ne_zero_iff j₀ j₀.injective).mpr hx)
          ((map_ne_zero_iff j₀ j₀.injective).mpr hy)])
      (by rw [map_one, p3_val_one]) (fun x _ => by rw [map_neg, p3_val_neg])
      (fun x y hx hy hxy => by
        rw [map_add]; exact p3_val_add A ((map_ne_zero_iff j₀ j₀.injective).mpr hx)
          ((map_ne_zero_iff j₀ j₀.injective).mpr hy)
          (by rw [← map_add]; exact (map_ne_zero_iff j₀ j₀.injective).mpr hxy))
      hc (Algebra.IsAlgebraic.isAlgebraic c) with ⟨m, q, hm, hq, hmq⟩
    have h0 : m • p3_val A (j₀ c) = 0 := by
      rw [hmq]; change p3_val A (j₀Alg (algebraMap ℚ (AlgebraicClosure ℚ) q)) = 0
      rw [j₀Alg.commutes]; exact p3_val_rat A hq
    rcases lt_trichotomy (p3_val A (j₀ c)) 0 with h | h | h
    · exact False.elim ((nsmul_pos (neg_pos.mpr h) hm.ne').ne' (by rw [smul_neg, h0, neg_zero]))
    · exact h
    · exact False.elim ((nsmul_pos h hm.ne').ne' h0)
  let valZ : (S →₀ ℤ) →+ p3_VGrp A :=
    Finsupp.liftAddHom fun s => zmultiplesHom (p3_VGrp A) (p3_val A (t s))
  have hvalZ_app : ∀ g : S →₀ ℤ, valZ g = ∑ s ∈ g.support, g s • p3_val A (t s) := fun _ => rfl
  have hsum_cpre : ∀ (F : Finset S) (g : S →₀ ℤ) (s₀ : S),
      (∀ s ∈ F, s < s₀) → ¬ D.cpre (p3_val A (t s₀)) (∑ s ∈ F, g s • p3_val A (t s)) := by
    intro F g s₀; induction F using Finset.induction_on with
    | empty => intro _; simpa using D.not_cpre_zero _ (htv s₀).2.ne'
    | @insert a F' ha ih =>
      intro hall
      have h1 : D.cpre (g a • p3_val A (t a)) (p3_val A (t s₀)) := by
        by_cases hga : g a = 0
        · simp [hga, D.cpre_zero]
        · rw [p3_cpre_zsmul_l D hga]
          exact (D.cpre_total _ _).resolve_right (htnc (hall a (Finset.mem_insert_self _ _)))
      have hna : ¬ D.cpre (p3_val A (t s₀)) (g a • p3_val A (t a)) := fun hc => by
        have hga : g a ≠ 0 := fun h0 => D.not_cpre_zero _ (htv s₀).2.ne' (by simpa [h0] using hc)
        exact htnc (hall a (Finset.mem_insert_self _ _))
          ((p3_cpre_zsmul_r D hga _ _).mp hc)
      have hnb := ih fun s hs => hall s (Finset.mem_insert_of_mem hs)
      rw [Finset.sum_insert ha]; intro hc
      rcases D.cpre_total (g a • p3_val A (t a)) (∑ s ∈ F', g s • p3_val A (t s)) with h | h
      · exact hnb (D.cpre_trans hc (p3_cpre_add D h (p3_cpre_refl D _)))
      · exact hna (D.cpre_trans hc (p3_cpre_add D (p3_cpre_refl D _) h))
  have hvalZ_pos : ∀ {g : S →₀ ℤ}, IsTopSupportPos g → 0 < valZ g := by
    rintro g ⟨s₀, hs₀, hm₀, hp₀⟩
    rw [hvalZ_app, ← Finset.add_sum_erase _ _ hs₀]
    let rem := ∑ s ∈ g.support.erase s₀, g s • p3_val A (t s)
    have hnrem : ¬ D.cpre (p3_val A (t s₀)) rem := hsum_cpre _ g s₀ fun s hs =>
      lt_of_le_of_ne (hm₀ s (Finset.mem_of_mem_erase hs)) (Finset.mem_erase.mp hs).1
    have hlt1 : -rem < p3_val A (t s₀) := by
      by_contra hge
      rcases le_or_gt 0 (-rem) with h0 | h0
      · exact hnrem ((p3_cpre_neg_r D _ _).mp (D.cpre_of_le (htv s₀).2.le (not_lt.mp hge)))
      · exact not_lt_of_ge (not_lt.mp hge) (h0.trans (htv s₀).2)
    have hle1 : p3_val A (t s₀) ≤ g s₀ • p3_val A (t s₀) := by
      simpa using zsmul_le_zsmul_left (htv s₀).2.le (Int.add_one_le_iff.mpr hp₀)
    have hq' := add_lt_add_right (lt_of_lt_of_le hlt1 hle1) rem
    rwa [add_neg_cancel, add_comm] at hq'
  have hvalZ_le : ∀ {g₁ g₂ : S →₀ ℤ}, p3_zLe g₁ g₂ ↔ valZ g₁ ≤ valZ g₂ := fun {g₁ g₂} => by
    refine ⟨fun h => h.elim (fun e => by rw [e]) fun hp =>
      le_of_lt (sub_pos.mp (by rw [← map_sub]; exact hvalZ_pos hp)), fun h => ?_⟩
    rcases p3_zLe_total g₁ g₂ with h1 | h2
    · exact h1
    · rcases h2 with rfl | hp
      · exact Or.inl rfl
      · exact False.elim (not_lt_of_ge h (sub_pos.mp (by rw [← map_sub]; exact hvalZ_pos hp)))
  let ev : p3_Mv S →+* M := MvPolynomial.eval₂Hom j₀ t
  have hev_mon : ∀ (d : S →₀ ℕ) (c : AlgebraicClosure ℚ), c ≠ 0 →
      j₀ c * (d.prod fun s k => t s ^ k) ≠ 0 ∧
        p3_val A (j₀ c * (d.prod fun s k => t s ^ k)) = valZ (p3_toZ d) := fun d c hc => by
    have hpr : ∀ (F : Finset S) (e : S → ℕ),
        (∏ s ∈ F, t s ^ e s) ≠ 0 ∧
          p3_val A (∏ s ∈ F, t s ^ e s) = ∑ s ∈ F, (e s : ℤ) • p3_val A (t s) := fun F e =>
      Finset.induction_on F ⟨one_ne_zero, by simp [p3_val_one]⟩ fun a F' ha ih => by
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha0 := pow_ne_zero (e a) (htv a).1
        exact ⟨mul_ne_zero ha0 ih.1, by
          rw [p3_val_mul A ha0 ih.1, p3_val_pow A (htv a).1, natCast_zsmul, ih.2]⟩
    rcases hpr d.support d with ⟨hp0, hpv⟩
    have hjc0 : j₀ c ≠ 0 := (map_ne_zero_iff j₀ j₀.injective).mpr hc
    refine ⟨mul_ne_zero hjc0 hp0, ?_⟩
    dsimp only [Finsupp.prod] at *; rw [p3_val_mul A hjc0 hp0, hj₀v hc, zero_add, hpv, hvalZ_app]
    have hsup : (p3_toZ d).support = d.support := by ext s; simp [p3_toZ]
    rw [hsup]; rfl
  have hev : ∀ {p : p3_Mv S}, p ≠ 0 → ev p ≠ 0 ∧ p3_val A (ev p) = valZ (p3_mvVal p) := by
    intro p hp
    rcases p3_mvVal_spec hp with ⟨d₀, hd₀, he₀, hm₀⟩
    have hsum : ev p = ∑ d ∈ p.support, j₀ (p.coeff d) * (d.prod fun s k => t s ^ k) :=
      by conv_lhs => rw [p.as_sum]
         rw [map_sum]; exact Finset.sum_congr rfl fun d _ => MvPolynomial.eval₂_monomial j₀ t
    have hfin : ∀ (F : Finset (S →₀ ℕ)), (∀ d ∈ F, d ∈ p.support ∧ d ≠ d₀) →
        (∑ d ∈ F, j₀ (p.coeff d) * (d.prod fun s k => t s ^ k)) = 0 ∨
          valZ (p3_toZ d₀) <
            p3_val A (∑ d ∈ F, j₀ (p.coeff d) * (d.prod fun s k => t s ^ k)) := by
      intro F; let _ := Classical.decEq (S →₀ ℕ)
      exact Finset.induction_on (motive := fun G => (∀ d ∈ G, d ∈ p.support ∧ d ≠ d₀) →
          (∑ d ∈ G, j₀ (p.coeff d) * (d.prod fun s k => t s ^ k)) = 0 ∨
          valZ (p3_toZ d₀) < p3_val A (∑ d ∈ G, j₀ (p.coeff d) * (d.prod fun s k => t s ^ k)))
        F (fun _ => Or.inl rfl) fun a F' ha ih hF => by
        rcases hF a (Finset.mem_insert_self _ _) with ⟨hap, hane⟩
        rcases hev_mon a (p.coeff a) (MvPolynomial.mem_support_iff.mp hap) with ⟨ha0, hav⟩
        have hlt_a : valZ (p3_toZ d₀) <
            p3_val A (j₀ (p.coeff a) * (a.prod fun s k => t s ^ k)) := by
          rw [hav, lt_iff_le_not_ge, ← hvalZ_le, ← hvalZ_le]
          exact ⟨hm₀ a hap, fun h => hane (p3_toZ_inj (p3_zLe_antisymm h (hm₀ a hap)))⟩
        rw [Finset.sum_insert ha]
        rcases ih (fun d hd => hF d (Finset.mem_insert_of_mem hd)) with h0 | hlt_r
        · rw [h0, add_zero]; exact Or.inr hlt_a
        · by_cases hs0 : j₀ (p.coeff a) * (a.prod fun s k => t s ^ k) +
              (∑ d ∈ F', j₀ (p.coeff d) * (d.prod fun s k => t s ^ k)) = 0
          · exact Or.inl hs0
          · by_cases hr0 : (∑ d ∈ F', j₀ (p.coeff d) * (d.prod fun s k => t s ^ k)) = 0
            · rw [hr0, add_zero]; exact Or.inr hlt_a
            · exact Or.inr (lt_of_lt_of_le (lt_min hlt_a hlt_r) (p3_val_add A ha0 hr0 hs0))
    rw [hsum, ← Finset.add_sum_erase _ _ hd₀, he₀]
    rcases hev_mon d₀ (p.coeff d₀) (MvPolynomial.mem_support_iff.mp hd₀) with ⟨h0nz, h0v⟩
    rcases hfin (p.support.erase d₀)
      (fun d hd => ⟨Finset.mem_of_mem_erase hd, (Finset.mem_erase.mp hd).1⟩) with hr0 | hlt
    · rw [hr0, add_zero]; exact ⟨h0nz, h0v⟩
    · by_cases hr0 : (∑ d ∈ p.support.erase d₀,
          j₀ (p.coeff d) * (d.prod fun s k => t s ^ k)) = 0
      · rw [hr0, add_zero]; exact ⟨h0nz, h0v⟩
      · rcases p3_val_add_lt A h0nz hr0 (h0v.symm ▸ hlt) with ⟨e1, e2⟩
        exact ⟨e1, e2.trans h0v⟩
  have hev_inj : ∀ y : nonZeroDivisors (p3_Mv S), IsUnit (ev y) := fun y =>
    (hev (nonZeroDivisors.ne_zero y.2)).1.isUnit
  let evK : p3_Fr S →+* M := IsLocalization.lift hev_inj
  have hevK : ∀ p : p3_Mv S, evK (algebraMap (p3_Mv S) (p3_Fr S) p) = ev p :=
    IsLocalization.lift_eq hev_inj
  let _ : Algebra (p3_Fr S) M := evK.toAlgebra
  let evL₀ : SpineModel S →+* M :=
    (IsAlgClosed.lift (R := p3_Fr S) (S := SpineModel S) (M := M)).toRingHom
  have hevL₀ : ∀ z : p3_Fr S, evL₀ (algebraMap (p3_Fr S) (SpineModel S) z) = evK z :=
    (IsAlgClosed.lift (R := p3_Fr S) (S := SpineModel S) (M := M)).commutes
  let VS := spineModelValuation S
  have hVS := p3_spineModelValuation_spec S
  let VM : ValuationSubring (SpineModel S) := (p3_valSubring A).comap evL₀
  have hcom : VS.comap (algebraMap (p3_Fr S) (SpineModel S)) =
      VM.comap (algebraMap (p3_Fr S) (SpineModel S)) := by
    ext z
    by_cases hz : z = 0
    · simp [hz]
    · rcases IsFractionRing.div_surjective (A := p3_Mv S) z with ⟨p, q, hq, rfl⟩
      have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
      have hp0 : p ≠ 0 := fun h => hz (by simp [h])
      change algebraMap _ _ _ ∈ VS ↔ spineVdiv (1 : M) (evL₀ (algebraMap _ _ _))
      rw [hevL₀, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, hevK, hevK]
      exact ((hVS p q hp0 hq0).trans (p3_mvVal_le_iff hp0 hq0).symm).trans (by
        rw [
        ← p3_val_le_iff A one_ne_zero (mul_ne_zero (hev hp0).1 (inv_ne_zero (hev hq0).1)),
        p3_val_one, p3_val_mul A (hev hp0).1 (inv_ne_zero (hev hq0).1),
          p3_val_inv A (hev hq0).1, (hev hp0).2, (hev hq0).2, hvalZ_le,
          ← sub_eq_add_neg, sub_nonneg])
  have hchar : ∀ n : ℕ, n ≠ 0 →
      (n : p3_Fr S)⁻¹ ∈ VS.comap (algebraMap (p3_Fr S) (SpineModel S)) := fun n hn => by
    rw [hcom]; change spineVdiv (1 : M) (evL₀ (algebraMap _ _ (n : p3_Fr S)⁻¹))
    rw [map_inv₀, map_natCast, map_inv₀, map_natCast,
      ← p3_val_le_iff A one_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hn)),
      p3_val_one, p3_val_inv A (Nat.cast_ne_zero.mpr hn), p3_val_nat A hn, neg_zero]
  rcases p3_galois_val_trans VS VM hcom hchar with ⟨τ, hτ⟩
  let evL : SpineModel S →+* M := evL₀.comp τ.toRingEquiv.toRingHom
  have hevL_K : ∀ z : p3_Fr S, evL (algebraMap (p3_Fr S) (SpineModel S) z) = evK z := fun z => by
    change evL₀ (τ (algebraMap _ _ z)) = evK z; rw [τ.commutes, hevL₀]
  have hevL_gen : ∀ s : S, evL (spineGen S s) = t s := fun s => by
    change evL (algebraMap _ _ (algebraMap _ _ (MvPolynomial.X s))) = t s
    rw [hevL_K, hevK]; exact MvPolynomial.eval₂_X j₀ t s
  have hevL_V : ∀ x : SpineModel S, x ∈ VS ↔ spineVdiv (1 : M) (evL x) := fun x => by
    rw [← hτ]; rfl
  have hvdiv : ∀ x y : SpineModel S, spineVdiv (evL x) (evL y) ↔ spineModelVdiv S x y := by
    intro x y
    by_cases hy : y = 0
    · simp [hy, spineModelVdiv, A.vdiv_zero]
    · by_cases hx : x = 0
      · dsimp only [spineModelVdiv]; rw [hx, map_zero]
        exact ⟨fun h => False.elim
            (p3_not_zero_vdiv A ((map_ne_zero_iff evL evL.injective).mpr hy) h),
          fun h => False.elim ((h.resolve_left hy).1 rfl)⟩
      · have hx' : evL x ≠ 0 := (map_ne_zero_iff evL evL.injective).mpr hx
        dsimp only [spineModelVdiv]; rw [hevL_V, map_mul, map_inv₀]
        exact ⟨fun h => Or.inr ⟨hx, by
            have h' := A.vdiv_mul_r h (evL x)⁻¹; rwa [mul_inv_cancel₀ hx'] at h'⟩,
          fun h => by
            have h' := A.vdiv_mul_r (h.resolve_left hy).2 (evL x)
            rwa [one_mul, mul_assoc, inv_mul_cancel₀ hx', mul_one] at h'⟩
  have hnu_pos : ∀ x : SpineModel S,
      (x ≠ 0 ∧ x ∈ VS.nonunits) ↔ spineIsPosVal (evL x) := fun x => by
    by_cases hx : x = 0
    · simp [hx, spineIsPosVal]
    · have hx' : evL x ≠ 0 := (map_ne_zero_iff evL evL.injective).mpr hx
      rw [p3_nonunits_iff]; dsimp only [spineIsPosVal]; rw [hevL_V, map_inv₀]
      have h2 : spineVdiv (evL x) 1 ↔ spineVdiv 1 (evL x)⁻¹ :=
        ⟨fun h => by simpa [mul_inv_cancel₀ hx'] using A.vdiv_mul_r h (evL x)⁻¹,
         fun h => by simpa [inv_mul_cancel₀ hx'] using A.vdiv_mul_r h (evL x)⟩
      rw [h2]; exact ⟨fun ⟨_, h⟩ => ⟨hx', (A.vdiv_total 1 (evL x)).resolve_right fun h' =>
        (h.resolve_left hx) (h2.mp h'), h.resolve_left hx⟩, fun ⟨_, _, h⟩ => ⟨hx, Or.inr h⟩⟩
  have htop_cpre : ∀ {x : SpineModel S} (hx0 : x ≠ 0) (hxn : x ∈ VS.nonunits),
      let s₀ := Classical.choose (p3_spineModel_pos_top hx0 hxn)
      D.cpre (p3_val A (evL x)) (p3_val A (t s₀)) ∧
        D.cpre (p3_val A (t s₀)) (p3_val A (evL x)) := fun {x} hx0 hxn => by
    have hsp := Classical.choose_spec (p3_spineModel_pos_top hx0 hxn)
    set s₀ := Classical.choose (p3_spineModel_pos_top hx0 hxn)
    rcases hsp.2 with ⟨k, p, q, hk, hp0, hq0, ⟨ha1, ha2⟩, hgp, hgm⟩
    have hveq : (k : ℤ) • p3_val A (evL x) = valZ (p3_mvVal p - p3_mvVal q) := by
      rw [hevL_V, map_mul, map_inv₀, map_pow, hevL_K, map_mul, map_inv₀, hevK, hevK] at ha1 ha2
      have hxk0 := pow_ne_zero k ((map_ne_zero_iff evL evL.injective).mpr hx0)
      have hr0 := mul_ne_zero (hev hp0).1 (inv_ne_zero (hev hq0).1)
      have l1 : p3_val A (ev p * (ev q)⁻¹) ≤ p3_val A (evL x ^ k) := by
        rw [← sub_nonneg, sub_eq_add_neg, ← p3_val_inv A hr0, ← p3_val_mul A hxk0 (inv_ne_zero hr0),
          ← p3_val_one A, p3_val_le_iff A one_ne_zero (mul_ne_zero hxk0 (inv_ne_zero hr0))]
        exact ha1
      have l2 : p3_val A (evL x ^ k) ≤ p3_val A (ev p * (ev q)⁻¹) := by
        rw [← sub_nonneg, sub_eq_add_neg, ← p3_val_inv A hxk0,
          ← p3_val_mul A hr0 (inv_ne_zero hxk0), ← p3_val_one A,
          p3_val_le_iff A one_ne_zero (mul_ne_zero hr0 (inv_ne_zero hxk0))]
        exact ha2
      rw [natCast_zsmul,
        ← p3_val_pow A ((map_ne_zero_iff evL evL.injective).mpr hx0), le_antisymm l2 l1,
        p3_val_mul A (hev hp0).1 (inv_ne_zero (hev hq0).1), p3_val_inv A (hev hq0).1,
        (hev hp0).2, (hev hq0).2, map_sub, sub_eq_add_neg]
    let g := p3_mvVal p - p3_mvVal q
    have hkz : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hs₀m : s₀ ∈ g.support := Finsupp.mem_support_iff.mpr hgp.ne'
    have hrem : D.cpre (∑ s ∈ g.support.erase s₀, g s • p3_val A (t s)) (p3_val A (t s₀)) :=
      (D.cpre_total _ _).resolve_right (hsum_cpre _ g s₀ fun s hs =>
        lt_of_le_of_ne (hgm s (Finset.mem_of_mem_erase hs)) (Finset.mem_erase.mp hs).1)
    have h1 : D.cpre (valZ g) (p3_val A (t s₀)) := by
      rw [hvalZ_app, ← Finset.add_sum_erase _ _ hs₀m]
      exact p3_cpre_add D ((p3_cpre_zsmul_l D hgp.ne' _ _).mpr (p3_cpre_refl D _)) hrem
    have h2 : D.cpre (p3_val A (t s₀)) (valZ g) := by
      have hle : p3_val A (t s₀) ≤ (2 : ℤ) • valZ g := by
        have h : valZ (Finsupp.single s₀ 1) ≤ valZ (2 • g) := hvalZ_le.mp (Or.inr (by
          have hgp' : 0 < g s₀ := hgp
          have hp' : 0 < (2 • g - Finsupp.single s₀ 1 : S →₀ ℤ) s₀ := by
            rw [Finsupp.coe_sub, Pi.sub_apply, two_nsmul, Finsupp.coe_add, Pi.add_apply,
              Finsupp.single_eq_same]; omega
          exact ⟨s₀, Finsupp.mem_support_iff.mpr hp'.ne', fun s hs =>
            (Finset.mem_union.mp (Finsupp.support_sub hs)).elim
              (fun h => hgm s (Finsupp.support_smul h))
              (fun h => (Finset.mem_singleton.mp (Finsupp.support_single_subset h)).le), hp'⟩))
        have hsg : valZ (Finsupp.single s₀ 1) = p3_val A (t s₀) := by
          simp [valZ]
        rw [hsg, map_nsmul] at h; simpa [two_zsmul, two_nsmul] using h
      exact (p3_cpre_zsmul_r D (by omega : (2 : ℤ) ≠ 0) _ _).mp
        (D.cpre_of_le (htv s₀).2.le hle)
    exact ⟨(p3_cpre_zsmul_l D hkz _ _).mp (hveq ▸ h1),
      (p3_cpre_zsmul_r D hkz _ _).mp (hveq ▸ h2)⟩
  have hcdom : ∀ x y : SpineModel S, spineCdom (evL x) (evL y) ↔ spineModelCdom S x y := by
    intro x y
    by_cases hpx : x ≠ 0 ∧ x ∈ VS.nonunits
    · by_cases hpy : y ≠ 0 ∧ y ∈ VS.nonunits
      · have hmx := (hnu_pos x).mp hpx; have hmy := (hnu_pos y).mp hpy
        have sx_sp := (Classical.choose_spec (p3_spineModel_pos_top hpx.1 hpx.2)).1
        have sy_sp := (Classical.choose_spec (p3_spineModel_pos_top hpy.1 hpy.2)).1
        set sx := Classical.choose (p3_spineModel_pos_top hpx.1 hpx.2)
        set sy := Classical.choose (p3_spineModel_pos_top hpy.1 hpy.2)
        rcases htop_cpre hpx.1 hpx.2 with ⟨cx1, cx2⟩
        rcases htop_cpre hpy.1 hpy.2 with ⟨cy1, cy2⟩
        rw [← p3_cpre_val_iff A hmx hmy]
        have heq1 : D.cpre (p3_val A (evL x)) (p3_val A (evL y)) ↔
            D.cpre (p3_val A (t sx)) (p3_val A (t sy)) :=
          ⟨fun h => D.cpre_trans cx2 (D.cpre_trans h cy1),
           fun h => D.cpre_trans cx1 (D.cpre_trans h cy2)⟩
        have heq2 : D.cpre (p3_val A (t sx)) (p3_val A (t sy)) ↔ sx ≤ sy :=
          ⟨fun h => not_lt.mp fun hlt => htnc hlt h,
           fun h => h.eq_or_lt.elim (fun e => e ▸ p3_cpre_refl D _) fun hlt =>
             (D.cpre_total _ _).resolve_right (htnc hlt)⟩
        rw [heq1, heq2]
        dsimp only [spineModelCdom]
        exact ⟨fun h => ⟨hpx.1, hpy.1, hpx.2, hpy.2, fun s hs =>
            (sy_sp s).mpr (((sx_sp s).mp hs).trans h)⟩,
          fun h => (sy_sp sx).mp (h.2.2.2.2 sx ((sx_sp sx).mpr le_rfl))⟩
      · exact ⟨fun hc => False.elim (hpy ((hnu_pos y).mpr (A.cdom_dom hc).2)),
          fun hc => False.elim (hpy ⟨hc.2.1, hc.2.2.2.1⟩)⟩
    · exact ⟨fun hc => False.elim (hpx ((hnu_pos x).mpr (A.cdom_dom hc).1)),
        fun hc => False.elim (hpx ⟨hc.1, hc.2.2.1⟩)⟩
  refine ⟨{ toFun := evL, inj' := evL.injective, map_fun' := ?_, map_rel' := ?_ }, hevL_gen⟩
  · intro k fn xs
    rcases fn with rf | ef
    · cases rf with
      | add => exact (evL.map_add (xs 0) (xs 1)).trans (A.compat.1 (evL ∘ xs)).symm
      | mul => exact (evL.map_mul (xs 0) (xs 1)).trans (A.compat.2.1 (evL ∘ xs)).symm
      | neg => exact (evL.map_neg (xs 0)).trans (A.compat.2.2.1 (evL ∘ xs)).symm
      | zero => exact evL.map_zero.trans (A.compat.2.2.2.1 (evL ∘ xs)).symm
      | one => exact evL.map_one.trans (A.compat.2.2.2.2 (evL ∘ xs)).symm
    · exact ef.elim
  · intro k rl xs
    rcases rl with er | br
    · exact er.elim
    · cases k with
      | zero => exact br.elim
      | succ k1 => cases k1 with
        | zero => exact br.elim
        | succ k2 => cases k2 with
          | succ _ => exact br.elim
          | zero =>
            cases br
            · exact (iff_of_eq (congr_arg (FirstOrder.Language.Structure.RelMap (L := spineLang)
                (n := 2) (Sum.inr false)) (funext fun i => by fin_cases i <;> rfl))).trans
                (hvdiv (xs 0) (xs 1))
            · exact (iff_of_eq (congr_arg (FirstOrder.Language.Structure.RelMap (L := spineLang)
                (n := 2) (Sum.inr true)) (funext fun i => by fin_cases i <;> rfl))).trans
                (hcdom (xs 0) (xs 1))

/-- Functoriality of `SpineModel`: every order embedding `e : S_1 -> S_2` between nonempty dense
linear orders without endpoints induces a `spineLang`-embedding (and automatically an elementary
embedding) `SpineModel S_1 -> SpineModel S_2` mapping `spineGen S_1 s` to `spineGen S_2 (e s)`. -/
theorem spineModel_functorial_embedding {S₁ S₂ : Type} [LinearOrder S₁] [LinearOrder S₂]
    [Nonempty S₁] [NoMinOrder S₁] [NoMaxOrder S₁] [DenselyOrdered S₁]
    [Nonempty S₂] [NoMinOrder S₂] [NoMaxOrder S₂] [DenselyOrdered S₂] (e : S₁ ↪o S₂) :
    ∃ ι : spineLang.Embedding (SpineModel S₁) (SpineModel S₂),
      (∀ s : S₁, ι (spineGen S₁ s) = spineGen S₂ (e s)) ∧
      ∃ ιe : spineLang.ElementaryEmbedding (SpineModel S₁) (SpineModel S₂),
        ∀ x : SpineModel S₁, ιe x = ι x := by
  rcases p3_embed_spineModel (p3_spineModel_ax S₂) (fun s => spineGen S₂ (e s))
    (fun s => (p3_spineModel_gen_pos S₂ (e s)).1)
    (fun s₁ s₂ h => by rw [p3_spineModel_cdom_gen, e.le_iff_le]; exact not_le.mpr h)
    with ⟨ι, hι⟩
  exact ⟨ι, hι, p3_elemEmbOfModelComplete (spineModel_isModel S₁).1 (spineModel_isModel S₂).1 ι,
    fun _ => rfl⟩

private lemma p3_dlo_embed_rat {M : Type} [spineLang.Structure M] [Field M] (A : p3_SpineAx M) :
    ∃ t : ℚ → M, (∀ q : ℚ, spineIsPosVal (t q)) ∧
      ∀ p q : ℚ, p < q → ¬ spineCdom (t q) (t p) := by
  have _ : Countable ℚ := Function.Injective.countable (f := fun q : ℚ => (q.num, q.den))
    fun _ _ h => Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  let P := {x : M // spineIsPosVal x}
  let st : Setoid P := ⟨fun a b => spineCdom a.1 b.1 ∧ spineCdom b.1 a.1,
    fun a => let h := A.cdom_of_vdiv a.2 a.2.1 (p3_vdiv_refl A a.1); ⟨h, h⟩,
    fun h => ⟨h.2, h.1⟩, fun h1 h2 => ⟨A.cdom_trans h1.1 h2.1, A.cdom_trans h2.2 h1.2⟩⟩
  let _ : LinearOrder (Quotient st) :=
    { le := Quotient.lift₂ (fun a b : P => spineCdom a.1 b.1) fun _ _ _ _ h1 h2 =>
        propext ⟨fun h => A.cdom_trans h1.2 (A.cdom_trans h h2.1),
          fun h => A.cdom_trans h1.1 (A.cdom_trans h h2.2)⟩
      le_refl := Quotient.ind fun a => A.cdom_of_vdiv a.2 a.2.1 (p3_vdiv_refl A a.1)
      le_trans := fun a b c => Quotient.inductionOn₃ a b c fun _ _ _ => A.cdom_trans
      le_antisymm := Quotient.ind₂ fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩
      le_total := Quotient.ind₂ fun a b => A.cdom_total a.2 b.2
      toDecidableLE := Classical.decRel _ }
  rcases exists_surjective_nat ℚ with ⟨q, hq⟩
  let q0 : Quotient st := Quotient.mk st ⟨A.exists_pos.choose, A.exists_pos.choose_spec⟩
  have hbt : ∀ L U : Finset (Quotient st), (∀ a ∈ L, ∀ b ∈ U, a < b) →
      ∃ y, (∀ a ∈ L, a < y) ∧ ∀ b ∈ U, y < b := fun L U h => by
    by_cases hL : L.Nonempty <;> by_cases hU : U.Nonempty
    · have hab := h _ (L.max'_mem hL) _ (U.min'_mem hU)
      rw [← Quotient.out_eq (L.max' hL), ← Quotient.out_eq (U.min' hU)] at hab
      rcases A.cdom_dense (L.max' hL).out.2 (U.min' hU).out.2 (not_le_of_gt hab) with
        ⟨z, hz, h1, h2⟩
      exact ⟨Quotient.mk st ⟨z, hz⟩, fun c hc => (L.le_max' c hc).trans_lt
        (by rw [← Quotient.out_eq (L.max' hL)]; exact lt_of_not_ge h1), fun c hc =>
        (lt_of_not_ge (by exact h2) : _ < Quotient.mk st _).trans_le
          (by rw [Quotient.out_eq]; exact U.min'_le c hc)⟩
    · rcases A.cdom_no_max (L.max' hL).out.2 with ⟨z, hz, h1⟩
      exact ⟨Quotient.mk st ⟨z, hz⟩, fun c hc => (L.le_max' c hc).trans_lt
        (by rw [← Quotient.out_eq (L.max' hL)]; exact lt_of_not_ge h1),
        fun _ hc => (hU ⟨_, hc⟩).elim⟩
    · rcases A.cdom_no_min (U.min' hU).out.2 with ⟨z, hz, h1⟩
      have hlt : Quotient.mk st ⟨z, hz⟩ < U.min' hU := by
        rw [← Quotient.out_eq (U.min' hU)]; exact lt_of_not_ge h1
      exact ⟨Quotient.mk st ⟨z, hz⟩, fun _ hc => (hL ⟨_, hc⟩).elim,
        fun c hc => hlt.trans_le (U.min'_le c hc)⟩
    · exact ⟨q0, fun _ hc => (hL ⟨_, hc⟩).elim, fun _ hc => (hU ⟨_, hc⟩).elim⟩
  let step (n : ℕ) (g : {f : Fin n → Quotient st // ∀ i j : Fin n, q i < q j → f i < f j}) :
      {f : Fin (n + 1) → Quotient st // ∀ i j : Fin (n + 1), q i < q j → f i < f j} :=
    let L := (Finset.univ.filter fun i : Fin n => q i < q n).image g.1
    let U := (Finset.univ.filter fun i : Fin n => q n < q i).image g.1
    have h := hbt L U fun _ ha _ hb => by
      rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
      exact g.2 i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2)
    ⟨Fin.snoc g.1 h.choose, fun i j hij => by
      refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) j) i hij
      · refine Fin.lastCases (fun h' => (lt_irrefl _ h').elim) (fun j h' => ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact h.choose_spec.2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h'⟩))
      · intro h'; simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact h.choose_spec.1 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h'⟩))
      · intro h'; simp only [Fin.snoc_castSucc]; exact g.2 i j h'⟩
  let G : (n : ℕ) → {f : Fin n → Quotient st // ∀ i j : Fin n, q i < q j → f i < f j} :=
    Nat.rec ⟨Fin.elim0, fun i => i.elim0⟩ step
  have hc : ∀ m k (h : m < k), (G k).1 ⟨m, h⟩ = (G (m + 1)).1 (Fin.last m) := fun m k h => by
    induction k with
    | zero => exact (Nat.not_lt_zero m h).elim
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hl | rfl
      · have e0 : (G (k + 1)).1 (Fin.castSucc ⟨m, hl⟩) = (G k).1 ⟨m, hl⟩ := by
          exact Fin.snoc_castSucc (α := fun _ => Quotient st) _ (G k).1 ⟨m, hl⟩
        exact e0.trans (ih hl)
      · rfl
  let e (r : ℚ) : Quotient st := (G ((hq r).choose + 1)).1 (Fin.last _)
  have he : StrictMono e := fun r₁ r₂ hr => by
    let n₁ := (hq r₁).choose; let n₂ := (hq r₂).choose; let N := max n₁ n₂ + 1
    have h₁ : n₁ < N := Nat.lt_succ_of_le (le_max_left _ _)
    have h₂ : n₂ < N := Nat.lt_succ_of_le (le_max_right _ _)
    rw [show e r₁ = (G N).1 ⟨n₁, h₁⟩ from (hc n₁ N h₁).symm,
        show e r₂ = (G N).1 ⟨n₂, h₂⟩ from (hc n₂ N h₂).symm]
    exact (G N).2 _ _ (by dsimp; rwa [(hq r₁).choose_spec, (hq r₂).choose_spec])
  exact ⟨fun r => (e r).out.1, fun r => (e r).out.2, fun p r h hle => (he h).not_ge
    (by rw [← Quotient.out_eq (e p), ← Quotient.out_eq (e r)]; exact hle)⟩

/-- Satisfiability of `spineACVFTheory`, witnessed by `SpineModel Q`. -/
theorem spineACVFTheory_isSatisfiable : spineACVFTheory.IsSatisfiable :=
  have _ : spineACVFTheory.Model (SpineModel ℚ) := (spineModel_isModel ℚ).1
  ⟨FirstOrder.Language.Theory.ModelType.of spineACVFTheory (SpineModel ℚ)⟩

/-- Completeness of `spineACVFTheory`: every model embeds `SpineModel Q` as a `spineLang`-submodel,
hence elementarily by `spineACVFTheory_isModelComplete`. -/
theorem spineACVFTheory_isComplete : spineACVFTheory.IsComplete := by
  refine ⟨spineACVFTheory_isSatisfiable, fun σ => ?_⟩
  have hQ := (spineModel_isModel ℚ).1
  have heq : ∀ (M : FirstOrder.Language.Theory.ModelType spineACVFTheory),
      M ⊨ σ ↔ SpineModel ℚ ⊨ σ := fun M => by
    rcases p3_field_of_model M M.is_model with ⟨hF, hc, _, _⟩
    let _ : Field M := hF
    rcases p3_dlo_embed_rat (p3_spineAx_of_model hc M.is_model) with ⟨t, htp, hto⟩
    rcases p3_embed_spineModel (p3_spineAx_of_model hc M.is_model) t htp hto with ⟨ι, _⟩
    have h := spineACVFTheory_isModelComplete (SpineModel ℚ) M hQ M.is_model ι 0 σ Fin.elim0
    have e1 : ∀ (K : Type) [spineLang.Structure K] (v : Fin 0 → K),
        K ⊨ σ ↔ BoundedFormula.Realize σ default v := fun _ _ _ =>
      iff_of_eq (congr_arg (BoundedFormula.Realize σ default) (funext fun i => i.elim0))
    exact (e1 M (ι ∘ Fin.elim0)).trans (h.trans (e1 (SpineModel ℚ) Fin.elim0).symm)
  by_cases hs : SpineModel ℚ ⊨ σ
  · exact Or.inl (FirstOrder.Language.Theory.models_sentence_iff.mpr fun M => (heq M).mpr hs)
  · exact Or.inr (FirstOrder.Language.Theory.models_sentence_iff.mpr fun M h => hs ((heq M).mp h))

/-- The definable zero-neighborhood basis formula `phi_sp(y, x)` of `spineACVFTheory` (parameter
`y` at index `0`, point `x` at index `1`): the coarsened maximal ideal `{x | x = 0 v cdom(y, x)}`
when `y` has strictly positive valuation, and `{0}` otherwise. -/
def spineBasisFormula : spineLang.BoundedFormula Empty (1 + 1) :=
  let y : spineLang.Term (Empty ⊕ Fin (1 + 1)) := FirstOrder.Language.Term.var (Sum.inr 0)
  let x : spineLang.Term (Empty ⊕ Fin (1 + 1)) := FirstOrder.Language.Term.var (Sum.inr 1)
  let z0 : spineLang.Term (Empty ⊕ Fin (1 + 1)) :=
    FirstOrder.Language.Term.func (Sum.inl FirstOrder.Ring.zeroFunc) Fin.elim0
  (spinePosValFml y ⊓ (x.bdEqual z0 ⊔ spineCdomFml y x)) ⊔ ((spinePosValFml y).not ⊓ x.bdEqual z0)

private lemma p3_basicSet_spine {M : Type*} [spineLang.Structure M] [Field M]
    (hc : p3_RingCompat M) (a x : M) : x ∈ basicSet spineBasisFormula M ![a] ↔
      (spineIsPosVal a ∧ (x = 0 ∨ spineCdom a x)) ∨ (¬ spineIsPosVal a ∧ x = 0) := by
  have hr : ∀ (b : Bool) (t₁ t₂ : spineLang.Term (Empty ⊕ Fin (1 + 1))) (xs : Fin (1 + 1) → M),
      (Relations.boundedFormula₂ (Sum.inr (b : spineExtLang.Relations 2)) t₁ t₂).Realize
        default xs ↔ Structure.RelMap (L := spineLang) (n := 2) (Sum.inr b)
          ![t₁.realize (Sum.elim default xs), t₂.realize (Sum.elim default xs)] :=
    fun b _ _ _ => iff_of_eq (congr_arg (Structure.RelMap (L := spineLang) (n := 2) (Sum.inr b))
      (funext fun i => by fin_cases i <;> rfl))
  have hrV : ∀ (t₁ t₂ : spineLang.Term (Empty ⊕ Fin (1 + 1))) (xs : Fin (1 + 1) → M),
      (spineVdivFml t₁ t₂).Realize default xs ↔
        spineVdiv (t₁.realize (Sum.elim default xs)) (t₂.realize (Sum.elim default xs)) := hr false
  have hrC : ∀ (t₁ t₂ : spineLang.Term (Empty ⊕ Fin (1 + 1))) (xs : Fin (1 + 1) → M),
      (spineCdomFml t₁ t₂).Realize default xs ↔
        spineCdom (t₁.realize (Sum.elim default xs)) (t₂.realize (Sum.elim default xs)) := hr true
  simp only [basicSet, spineBasisFormula, spinePosValFml, spineVltFml,
    BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, hrV, hrC, Term.realize_var, Sum.elim_inr,
    p3_zeroTerm_realize hc, p3_oneTerm_realize hc]; rfl

private lemma p3_basicSet_pos {M : Type*} [spineLang.Structure M] [Field M]
    (hc : p3_RingCompat M) {a : M} (ha : spineIsPosVal a) :
    basicSet spineBasisFormula M ![a] = {x : M | x = 0 ∨ spineCdom a x} := by
  ext x; simp [p3_basicSet_spine hc, ha]

private lemma p3_basicSet_neg {M : Type*} [spineLang.Structure M] [Field M]
    (hc : p3_RingCompat M) {a : M} (ha : ¬ spineIsPosVal a) :
    basicSet spineBasisFormula M ![a] = {0} := by ext x; simp [p3_basicSet_spine hc, ha]

private lemma p3_pillay_discrete.{u} (M : Type u) [spineLang.Structure M]
    (hM : spineACVFTheory.Model M) :
    ∃ (hF : Field M), p3_RingCompat M ∧ ∃ τ : TopologicalSpace M,
      @IsTopologicalDivisionRing M hF.toDivisionRing τ ∧ @T2Space M τ ∧
      (∀ (n : ℕ) (f : spineLang.Functions n), @Continuous (Fin n → M) M
        (@Pi.topologicalSpace (Fin n) (fun _ => M) (fun _ => τ)) τ (Structure.funMap f)) ∧
      (@nhds M τ hF.toZero.zero).HasBasis (fun _ : Fin 1 → M => True)
        (basicSet spineBasisFormula M) ∧
      ∀ a : Fin 1 → M, @IsOpen M τ (basicSet spineBasisFormula M a) := by
  rcases p3_field_of_model M hM with ⟨hF, hc, _, _⟩; let _ : Field M := hF
  let _ : TopologicalSpace M := ⊥; have _ : DiscreteTopology M := ⟨rfl⟩
  have _ : IsTopologicalRing M :=
    { continuous_add := continuous_of_discreteTopology
      continuous_mul := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  refine ⟨hF, hc, ⊥,
    { continuousAt_inv₀ := fun _ _ => continuous_of_discreteTopology.continuousAt },
    inferInstance, fun _ _ => continuous_of_discreteTopology,
    Filter.hasBasis_iff.mpr fun U => ?_, fun _ => isOpen_discrete _⟩
  rw [nhds_discrete, Filter.mem_pure]
  refine ⟨fun h0 => ⟨![0], trivial, ?_⟩, fun ⟨a, _, hs⟩ => hs ?_⟩
  · rw [p3_basicSet_neg hc fun h => h.1 rfl]; exact Set.singleton_subset_iff.mpr h0
  · rw [show a = ![a 0] from funext fun i => by fin_cases i; rfl, p3_basicSet_spine hc]
    exact (Classical.em _).imp (⟨·, Or.inl rfl⟩) (⟨·, rfl⟩)

/-- The pair `(spineACVFTheory, spineBasisFormula)` is a Pillay topological theory of fields in
`spineLang = FirstOrder.Language.ring.sum spineExtLang`. -/
theorem spineACVFTheory_isPillayTopologicalFieldTheory :
    IsPillayTopologicalFieldTheory spineExtLang spineACVFTheory spineBasisFormula :=
  fun M _ hM => p3_pillay_discrete M hM

private lemma p3_coarse_ideal_ops {M : Type*} [spineLang.Structure M] [Field M]
    (A : p3_SpineAx M) {s : M} (hs : spineIsPosVal s) :
    let I := {x : M | x = 0 ∨ spineCdom s x}
    (0 : M) ∈ I ∧ s ∈ I ∧ (∀ {x}, x ∈ I → -x ∈ I) ∧ (∀ {x y}, x ∈ I → y ∈ I → x + y ∈ I) ∧
      (∀ {r x}, r ∈ p3_coarseSubring A hs → x ∈ I → r * x ∈ I) ∧
      (∀ {x y}, x ∈ I → y ∈ I → x * y ∈ I) := by
  let O := p3_coarseSubring A hs
  have hI : ∀ x : M, (x = 0 ∨ spineCdom s x) ↔ x ∈ O.nonunits := fun _ =>
    (p3_coarse_nonunits_iff A hs).symm
  have hIO : ∀ {x : M}, x ∈ O.nonunits → x ∈ O := fun {x} hx =>
    (eq_or_ne x 0).elim (· ▸ O.zero_mem) fun h0 =>
      (O.mem_or_inv_mem x).resolve_right (((p3_nonunits_iff O x).mp hx).resolve_left h0)
  have hm : ∀ {r x : M}, r ∈ O → x ∈ O.nonunits → r * x ∈ O.nonunits := fun {_ _} hr hx =>
    (p3_maxIdeal_iff O ⟨_, mul_mem hr (hIO hx)⟩).mp
      ((IsLocalRing.maximalIdeal O).mul_mem_left ⟨_, hr⟩ ((p3_maxIdeal_iff O ⟨_, hIO hx⟩).mpr hx))
  exact ⟨Or.inl rfl, Or.inr (A.cdom_of_vdiv hs hs.1 (p3_vdiv_refl A s)),
    fun hx => (hI _).mpr (O.nonunits.neg_mem ((hI _).mp hx)),
    fun hx hy => (hI _).mpr (O.nonunits.add_mem ((hI _).mp hx) ((hI _).mp hy)),
    fun {_ _} hr hx => (hI _).mpr (hm hr ((hI _).mp hx)),
    fun hx hy => (hI _).mpr (hm (hIO ((hI _).mp hx)) ((hI _).mp hy))⟩

/-- On every model `M` of `spineACVFTheory`, the positive-parameter subfamily
`{basicSet spineBasisFormula M ![a] | spineIsPosVal a}` is an open zero-neighborhood basis for a
strictly non-discrete Hausdorff topological division ring topology `tau_v` on `M` with all
`spineLang`-functions continuous. -/
theorem spineBasisFormula_positive_valuationTopology (M : Type) [spineLang.Structure M]
    (hM : spineACVFTheory.Model M) :
    ∃ (hF : Field M), @IsRingCompatible spineExtLang M _ hF ∧ ∃ τ : TopologicalSpace M,
      @IsTopologicalDivisionRing M hF.toDivisionRing τ ∧ @T2Space M τ ∧ ¬ @DiscreteTopology M τ ∧
      (∀ (n : ℕ) (f : spineLang.Functions n), @Continuous (Fin n → M) M
        (@Pi.topologicalSpace (Fin n) (fun _ => M) (fun _ => τ)) τ
        (FirstOrder.Language.Structure.funMap f)) ∧
      (@nhds M τ hF.toZero.zero).HasBasis (fun a : M => @spineIsPosVal M _ hF a)
        (fun a : M => basicSet spineBasisFormula M ![a]) ∧
      ∀ a : M, @spineIsPosVal M _ hF a → @IsOpen M τ (basicSet spineBasisFormula M ![a]) := by
  rcases p3_field_of_model M hM with ⟨hF, hc, _, _⟩; let _ : Field M := hF
  have A := p3_spineAx_of_model hc hM; let U (a : M) : Set M := basicSet spineBasisFormula M ![a]
  have hU : ∀ {a : M}, spineIsPosVal a → U a = {x | x = 0 ∨ spineCdom a x} :=
    fun ha => p3_basicSet_pos hc ha
  have hsub : ∀ {a b}, spineIsPosVal a → spineIsPosVal b → spineCdom a b → U b ⊆ U a :=
    fun {_ _} ha hb hab _ hx => by
      rw [hU hb] at hx; rw [hU ha]
      exact hx.imp id (A.cdom_trans hab)
  have hgt : ∀ {a z : M}, spineIsPosVal a → spineIsPosVal z →
      ∃ b, spineIsPosVal b ∧ spineCdom a b ∧ ¬ spineCdom b z := fun {_ _} ha hz => by
    rcases A.cdom_total ha hz with h | h
    · rcases A.cdom_no_max hz with ⟨b, hb, hn⟩
      exact ⟨b, hb, A.cdom_trans h ((A.cdom_total hz hb).resolve_right hn), hn⟩
    · rcases A.cdom_no_max ha with ⟨b, hb, hn⟩
      exact ⟨b, hb, (A.cdom_total ha hb).resolve_right hn, fun hc => hn (A.cdom_trans hc h)⟩
  have hdom : ∀ {a}, spineIsPosVal a → ∀ x₀ : M, x₀ ≠ 0 → ∃ (b : M) (hb : spineIsPosVal b),
      spineCdom a b ∧ x₀ ∈ p3_coarseSubring A hb ∧ x₀⁻¹ ∈ p3_coarseSubring A hb :=
    fun {a} ha x₀ hx₀ => by
      by_cases h1 : spineIsPosVal x₀
      · rcases hgt ha h1 with ⟨b, hb, hab, hn⟩
        exact ⟨b, hb, hab, Or.inr (Or.inl h1.2.1), Or.inr (Or.inr (by rwa [inv_inv]))⟩
      by_cases h2 : spineIsPosVal x₀⁻¹
      · rcases hgt ha h2 with ⟨b, hb, hab, hn⟩
        exact ⟨b, hb, hab, Or.inr (Or.inr hn), Or.inr (Or.inl h2.2.1)⟩
      have hv1 : spineVdiv 1 x₀ := Classical.byContradiction fun hn => h2 ⟨inv_ne_zero hx₀,
        (p3_vdiv_inv_iff A hx₀).mpr ((A.vdiv_total 1 x₀).resolve_left hn), fun h' =>
          hn (by simpa [inv_mul_cancel₀ hx₀] using A.vdiv_mul_r h' x₀)⟩
      have hv2 : spineVdiv 1 x₀⁻¹ := by
        simpa [mul_inv_cancel₀ hx₀] using A.vdiv_mul_r
          (Classical.byContradiction fun hr => h1 ⟨hx₀, hv1, hr⟩) x₀⁻¹
      exact ⟨a, ha, A.cdom_of_vdiv ha ha.1 (p3_vdiv_refl A a),
        Or.inr (Or.inl hv1), Or.inr (Or.inl hv2)⟩
  let B : RingFilterBasis M :=
    { sets := {S | ∃ a, spineIsPosVal a ∧ S = U a}
      nonempty := let ⟨a, ha⟩ := A.exists_pos; ⟨U a, a, ha, rfl⟩
      inter_sets := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; rcases A.cdom_total ha hb with h | h
        · exact ⟨U b, ⟨b, hb, rfl⟩, Set.subset_inter (hsub ha hb h) Set.Subset.rfl⟩
        · exact ⟨U a, ⟨a, ha, rfl⟩, Set.subset_inter Set.Subset.rfl (hsub hb ha h)⟩
      zero' := by rintro _ ⟨a, ha, rfl⟩; rw [hU ha]; exact Or.inl rfl
      add' := by
        rintro _ ⟨a, ha, rfl⟩; refine ⟨U a, ⟨a, ha, rfl⟩, ?_⟩; rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [hU ha] at hx hy ⊢; exact (p3_coarse_ideal_ops A ha).2.2.2.1 hx hy
      neg' := by
        rintro _ ⟨a, ha, rfl⟩; refine ⟨U a, ⟨a, ha, rfl⟩, fun x hx => ?_⟩; change -x ∈ U a
        rw [hU ha] at hx ⊢; exact (p3_coarse_ideal_ops A ha).2.2.1 hx
      conj' := by rintro _ _ ⟨a, ha, rfl⟩; exact ⟨U a, ⟨a, ha, rfl⟩, fun _ h => by simpa using h⟩
      mul' := by
        rintro _ ⟨a, ha, rfl⟩; refine ⟨U a, ⟨a, ha, rfl⟩, ?_⟩; rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [hU ha] at hx hy ⊢; exact (p3_coarse_ideal_ops A ha).2.2.2.2.2 hx hy
      mul_left' := by
        rintro x₀ _ ⟨a, ha, rfl⟩; by_cases hx₀ : x₀ = 0
        · exact ⟨U a, ⟨a, ha, rfl⟩, fun x _ => by
            change x₀ * x ∈ U a; rw [hx₀, zero_mul, hU ha]; exact Or.inl rfl⟩
        rcases hdom ha x₀ hx₀ with ⟨b, hb, hab, hm, _⟩
        refine ⟨U b, ⟨b, hb, rfl⟩, fun x hx => hsub ha hb hab ?_⟩
        rw [hU hb] at hx ⊢; exact (p3_coarse_ideal_ops A hb).2.2.2.2.1 hm hx
      mul_right' := by
        rintro x₀ _ ⟨a, ha, rfl⟩; by_cases hx₀ : x₀ = 0
        · exact ⟨U a, ⟨a, ha, rfl⟩, fun x _ => by
            change x * x₀ ∈ U a; rw [hx₀, mul_zero, hU ha]; exact Or.inl rfl⟩
        rcases hdom ha x₀ hx₀ with ⟨b, hb, hab, hm, _⟩
        refine ⟨U b, ⟨b, hb, rfl⟩, fun x hx => hsub ha hb hab ?_⟩; change x * x₀ ∈ U b
        rw [mul_comm, hU hb]; rw [hU hb] at hx
        exact (p3_coarse_ideal_ops A hb).2.2.2.2.1 hm hx }
  let _ : TopologicalSpace M := B.topology; have _ : IsTopologicalRing M := B.isTopologicalRing
  have hb0 : (nhds (0 : M)).HasBasis spineIsPosVal U := Filter.hasBasis_iff.mpr fun S => by
    rw [B.toAddGroupFilterBasis.nhds_zero_hasBasis.mem_iff]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨_, ⟨a, ha, rfl⟩, h⟩⟩
  have hbx : ∀ x : M, (nhds x).HasBasis spineIsPosVal fun a => (x + ·) '' U a := fun x =>
    Filter.hasBasis_iff.mpr fun S => by
      rw [(B.toAddGroupFilterBasis.nhds_hasBasis x).mem_iff]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨_, ⟨a, ha, rfl⟩, h⟩⟩
  refine ⟨hF, hc, B.topology, { continuousAt_inv₀ := fun x₀ hx₀ => ?_ },
    @IsTopologicalAddGroup.t2Space_of_zero_sep M B.topology _ _ fun x hx => ?_,
    fun hd => ?_, fun n f => ?_, hb0, fun a ha => isOpen_iff_mem_nhds.mpr fun x hx =>
      (hbx x).mem_iff.mpr ⟨a, ha, by
        rintro _ ⟨y, hy, rfl⟩; change x + y ∈ U a; rw [hU ha] at hy ⊢
        exact (p3_coarse_ideal_ops A ha).2.2.2.1 ((Set.ext_iff.mp (hU ha) x).mp hx) hy⟩⟩
  · change Filter.Tendsto Inv.inv (nhds x₀) (nhds x₀⁻¹); rw [(hbx x₀).tendsto_iff (hbx x₀⁻¹)]
    intro a ha; rcases hdom ha x₀ hx₀ with ⟨b, hb, hab, _, hxiO⟩
    let O := p3_coarseSubring A hb; refine ⟨b, hb, ?_⟩; rintro _ ⟨y, hy, rfl⟩
    rw [hU hb] at hy
    have hnu : x₀ + y ∉ O.nonunits := fun hs => (((p3_nonunits_iff O x₀).mp (by
      rw [show x₀ = x₀ + y - y by ring]
      exact O.nonunits.sub_mem hs ((p3_coarse_nonunits_iff A hb).mpr hy))).resolve_left hx₀) hxiO
    have hs0 : x₀ + y ≠ 0 := fun h0 => hnu (h0 ▸ O.nonunits.zero_mem)
    refine ⟨(x₀ + y)⁻¹ - x₀⁻¹, hsub ha hb hab ?_, by ring⟩
    rw [show (x₀ + y)⁻¹ - x₀⁻¹ = x₀⁻¹ * (x₀ + y)⁻¹ * -y by field_simp; ring, hU hb]
    exact (p3_coarse_ideal_ops A hb).2.2.2.2.1 (mul_mem hxiO (Classical.not_not.mp fun hni =>
      hnu ((p3_nonunits_iff O _).mpr (Or.inr hni)))) ((p3_coarse_ideal_ops A hb).2.2.1 hy)
  · rcases A.exists_pos with ⟨a, ha⟩; by_cases hm : x ∈ U a
    · rw [hU ha] at hm
      rcases A.cdom_no_max (A.cdom_dom (hm.resolve_left hx)).2 with ⟨b, hb, hn⟩
      exact ⟨U b, hb0.mem_iff.mpr ⟨b, hb, Set.Subset.rfl⟩, fun h =>
        hn (((Set.ext_iff.mp (hU hb) x).mp h).resolve_left hx)⟩
    · exact ⟨U a, hb0.mem_iff.mpr ⟨a, ha, Set.Subset.rfl⟩, hm⟩
  · rcases hb0.mem_iff.mp (show ({0} : Set M) ∈ nhds 0 by rw [nhds_discrete]; rfl) with ⟨a, ha, hs⟩
    exact ha.1 (hs (by rw [hU ha]; exact (p3_coarse_ideal_ops A ha).2.1))
  · rcases f with rf | e; swap; · exact e.elim
    cases rf
    · rw [show Structure.funMap _ = _ from funext hc.1]
      exact (continuous_apply (0 : Fin 2)).add (continuous_apply 1)
    · rw [show Structure.funMap _ = _ from funext hc.2.1]
      exact (continuous_apply (0 : Fin 2)).mul (continuous_apply 1)
    · rw [show Structure.funMap _ = _ from funext hc.2.2.1]
      exact (continuous_apply (0 : Fin 1)).neg
    · simpa only [funext hc.2.2.2.1] using continuous_const
    · simpa only [funext hc.2.2.2.2] using continuous_const

/-- The canonical left-summand order embedding `Q -> Q +_lex J` into the lexicographic sum. -/
def spineInlOrderEmb (J : Type) [LinearOrder J] : ℚ ↪o ℚ ⊕ₗ J where
  toFun q := toLex (Sum.inl q)
  inj' _ _ h := Sum.inl.inj (ofLex.injective h)
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

/-- For `r : J` and `iota : SpineModel Q -> SpineModel (Q +_lex J)`, the Condition `C(K)` basis
subfamily `Wtilde_r = {phi_sp(N, t_{inr r})} u {phi_sp(N, iota a) | spineIsPosVal a}`. -/
noncomputable def spineCKFamily (J : Type) [LinearOrder J]
    (ι : SpineModel ℚ → SpineModel (ℚ ⊕ₗ J)) (r : J) : Set (Set (SpineModel (ℚ ⊕ₗ J))) :=
  {basicSet spineBasisFormula (SpineModel (ℚ ⊕ₗ J)) ![spineGen (ℚ ⊕ₗ J) (toLex (Sum.inr r))]} ∪
    {W | ∃ a : SpineModel ℚ, spineIsPosVal a ∧
      W = basicSet spineBasisFormula (SpineModel (ℚ ⊕ₗ J)) ![ι a]}

/-- Elementary-extension Condition `C(K)` disproof and arbitrary-DLO order-reversing monad chain:
for every nonempty dense linear order without endpoints `J`, the canonical elementary extension
`iota : SpineModel Q -> SpineModel (Q +_lex J)` carries a strictly order-reversing injective family
`r |-> ckMonad (spineCKFamily J iota r)` of nonzero Condition `C(K)` monads indexed by `J`, each
equal to the coarsened maximal ideal at `t_{inr r}`, while `canonicalMonad = {0}`. -/
theorem spine_elementary_ck_disproof (J : Type) [LinearOrder J] [Nonempty J]
    [NoMinOrder J] [NoMaxOrder J] [DenselyOrdered J] :
    spineACVFTheory.Model (SpineModel ℚ) ∧
      spineACVFTheory.Model (SpineModel (ℚ ⊕ₗ J)) ∧
      ∃ ι : spineLang.Embedding (SpineModel ℚ) (SpineModel (ℚ ⊕ₗ J)),
        (∀ q : ℚ, ι (spineGen ℚ q) = spineGen (ℚ ⊕ₗ J) (toLex (Sum.inl q))) ∧
        (∃ ιe : spineLang.ElementaryEmbedding (SpineModel ℚ) (SpineModel (ℚ ⊕ₗ J)),
          ∀ x : SpineModel ℚ, ιe x = ι x) ∧
        IsTopologicalLExtension spineBasisFormula ι ∧
        canonicalMonad spineBasisFormula ι = {0} ∧
        (∀ r : J,
          SatisfiesConditionCK spineBasisFormula ι (spineCKFamily J ι r) ∧
          ckMonad (spineCKFamily J ι r) =
            basicSet spineBasisFormula (SpineModel (ℚ ⊕ₗ J))
              ![spineGen (ℚ ⊕ₗ J) (toLex (Sum.inr r))] ∧
          ckMonad (spineCKFamily J ι r) =
            {y : SpineModel (ℚ ⊕ₗ J) |
              y = 0 ∨ spineCdom (spineGen (ℚ ⊕ₗ J) (toLex (Sum.inr r))) y} ∧
          spineGen (ℚ ⊕ₗ J) (toLex (Sum.inr r)) ∈ ckMonad (spineCKFamily J ι r) ∧
          spineGen (ℚ ⊕ₗ J) (toLex (Sum.inr r)) ∉
            basicSet spineBasisFormula (SpineModel (ℚ ⊕ₗ J)) (ι ∘ ![0])) ∧
        (∀ r₁ r₂ : J, r₁ < r₂ →
          ckMonad (spineCKFamily J ι r₂) ⊂ ckMonad (spineCKFamily J ι r₁)) ∧
        Function.Injective (fun r : J => ckMonad (spineCKFamily J ι r)) := by
  let M := SpineModel ℚ; let N := SpineModel (ℚ ⊕ₗ J)
  have hM := (spineModel_isModel ℚ).1; have hN := (spineModel_isModel (ℚ ⊕ₗ J)).1
  have AM := p3_spineModel_ax ℚ; have AN := p3_spineModel_ax (ℚ ⊕ₗ J)
  rcases spineModel_functorial_embedding (spineInlOrderEmb J) with ⟨ι, hι, ιe, hιe⟩
  have hι0 : ι 0 = 0 := ι.map_fun (Sum.inl Ring.zeroFunc) Fin.elim0
  have hι1 : ι 1 = 1 := ι.map_fun (Sum.inl Ring.oneFunc) Fin.elim0
  have hιadd : ∀ x y, ι (x + y) = ι x + ι y := fun x y => ι.map_fun (Sum.inl Ring.addFunc) ![x, y]
  have hιmul : ∀ x y, ι (x * y) = ι x * ι y := fun x y => ι.map_fun (Sum.inl Ring.mulFunc) ![x, y]
  have hιneg : ∀ x, ι (-x) = -ι x := fun x => ι.map_fun (Sum.inl Ring.negFunc) ![x]
  have hιinv : ∀ x : M, ι x⁻¹ = (ι x)⁻¹ := fun x => (eq_or_ne x 0).elim (by simp +contextual [hι0])
    fun hx => have hx' : ι x ≠ 0 := fun h => hx (ι.injective (h.trans hι0.symm))
      mul_left_cancel₀ hx' (by rw [← hιmul, mul_inv_cancel₀ hx, hι1, mul_inv_cancel₀ hx'])
  have hιvd : ∀ x y, spineVdiv (ι x) (ι y) ↔ spineVdiv x y := fun x y =>
    ι.map_rel (n := 2) (Sum.inr (false : spineExtLang.Relations 2)) ![x, y]
  have hιcd : ∀ x y, spineCdom (ι x) (ι y) ↔ spineCdom x y := fun x y =>
    ι.map_rel (n := 2) (Sum.inr (true : spineExtLang.Relations 2)) ![x, y]
  have hιpos : ∀ x, spineIsPosVal (ι x) ↔ spineIsPosVal x := fun x => by
    dsimp only [spineIsPosVal]; rw [← hι0, ← hι1, ι.injective.ne_iff, hιvd, hιvd]
  let tr (r : J) : N := spineGen (ℚ ⊕ₗ J) (toLex (Sum.inr r))
  have htr : ∀ r, spineIsPosVal (tr r) := fun _ => (p3_spineModel_gen_pos _ _).1
  have hltr : ∀ (r : J) {a : M}, spineIsPosVal a →
      spineCdom (ι a) (tr r) ∧ ¬ spineCdom (tr r) (ι a) := fun r {a} ha => by
    have hnu : a ∈ (spineModelValuation ℚ).nonunits := (p3_nonunits_iff _ _).mpr
      (Or.inr fun hi => ha.2.2 (Or.inr ⟨ha.1, by change (1 : M) * a⁻¹ ∈ _; rwa [one_mul]⟩))
    rcases p3_spineModel_pos_top ha.1 hnu with ⟨q, hq, _⟩
    rcases exists_gt q with ⟨q', hq'⟩; have hqp := (p3_spineModel_gen_pos ℚ q').1
    have h1 : spineCdom (ι a) (spineGen (ℚ ⊕ₗ J) (toLex (Sum.inl q'))) := by
      rw [show spineGen (ℚ ⊕ₗ J) (toLex (Sum.inl q')) = ι (spineGen ℚ q') from (hι q').symm, hιcd]
      exact ⟨ha.1, hqp.1, hnu, (p3_nonunits_iff _ _).mpr (Or.inr fun hi =>
        hqp.2.2 (Or.inr ⟨hqp.1, by change (1 : M) * _ ∈ _; rwa [one_mul]⟩)),
        fun s hs => ((p3_spineModel_gen_pos ℚ q').2 s).mpr (((hq s).mp hs).trans hq'.le)⟩
    have hqr : toLex (Sum.inl q' : ℚ ⊕ J) < toLex (Sum.inr r) := Sum.Lex.inl_lt_inr q' r
    exact ⟨AN.cdom_trans h1 ((p3_spineModel_cdom_gen _ _ _).mpr hqr.le), fun hc =>
      hqr.not_ge ((p3_spineModel_cdom_gen _ _ _).mp (AN.cdom_trans hc h1))⟩
  let BM (a : M) : Set M := basicSet spineBasisFormula M ![a]
  let BN (b : N) : Set N := basicSet spineBasisFormula N ![b]
  have hBN : ∀ {b : N}, spineIsPosVal b → BN b = {y | y = 0 ∨ spineCdom b y} :=
    fun hb => p3_basicSet_pos AN.compat hb
  have hWr : ∀ r, BN (tr r) = {y | y = 0 ∨ spineCdom (tr r) y} :=
    fun r => p3_basicSet_pos AN.compat (htr r)
  have hsubN : ∀ {u w : N}, spineIsPosVal u → spineIsPosVal w → spineCdom u w → BN w ⊆ BN u :=
    fun {_ _} hu hw h _ hy => by
      rw [hBN hw] at hy; rw [hBN hu]
      exact hy.imp id (AN.cdom_trans h)
  have hWr_sub : ∀ r {W}, W ∈ spineCKFamily J ι r → BN (tr r) ⊆ W := fun r {_} hW => by
    rcases hW with rfl | ⟨a, ha, rfl⟩; · exact Set.Subset.rfl
    exact hsubN ((hιpos a).mpr ha) (htr r) (hltr r ha).1
  have htr_eq : ∀ {W V}, W ∩ Set.range ι = ι '' V → ∀ x : M, ι x ∈ W ↔ x ∈ V :=
    fun {_ _} ht x => by
    simpa [ι.injective.eq_iff] using Set.ext_iff.mp ht (ι x)
  have hWr_tr : ∀ r, BN (tr r) ∩ Set.range ι = ι '' ({0} : Set M) := fun r => by
    ext y; simp only [Set.mem_inter_iff, Set.mem_range, Set.image_singleton, Set.mem_singleton_iff]
    refine ⟨fun ⟨hy, a, e⟩ => ?_, fun e =>
      ⟨by rw [e, hWr r]; exact Or.inl hι0, 0, e.symm⟩⟩
    subst e; rw [hWr r] at hy; exact hy.elim (·.trans hι0.symm) fun hc =>
      ((hltr r ((hιpos a).mp (AN.cdom_dom hc).2)).2 hc).elim
  have hBa_tr : ∀ a : M, BN (ι a) ∩ Set.range ι = ι '' BM a := fun a => by
    ext y; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image]
    have h : ∀ b, ι b ∈ BN (ι a) ↔ b ∈ BM a := fun b => by
      rw [p3_basicSet_spine AN.compat (ι a) (ι b), p3_basicSet_spine AM.compat a b,
        hιpos, hιcd, ← hι0, ι.injective.eq_iff]
    exact ⟨fun ⟨hy, b, e⟩ => ⟨b, (h b).mp (e ▸ hy), e⟩, fun ⟨b, hb, e⟩ => ⟨e ▸ (h b).mpr hb, b, e⟩⟩
  have hW_case : ∀ r {W V}, W ∈ spineCKFamily J ι r → W ∩ Set.range ι = ι '' V →
      (W = BN (tr r) ∧ V = {0}) ∨ ∃ b : M, spineIsPosVal b ∧ W = BN (ι b) ∧ V = BM b :=
    fun r {_ _} hW ht => hW.elim
      (fun e => Or.inl ⟨e, Set.ext fun x => by rw [← htr_eq ht, e, htr_eq (hWr_tr r)]⟩)
      fun ⟨b, hb, e⟩ =>
        Or.inr ⟨b, hb, e, Set.ext fun x => by rw [← htr_eq ht, e, htr_eq (hBa_tr b)]⟩
  have hW_pos : ∀ r {W}, W ∈ spineCKFamily J ι r → ∃ s, spineIsPosVal s ∧ W = BN s :=
    fun r {_} hW =>
    hW.elim (⟨tr r, htr r, ·⟩) fun ⟨b, hb, e⟩ => ⟨ι b, (hιpos b).mpr hb, e⟩
  have hW_grp : ∀ r {W}, W ∈ spineCKFamily J ι r →
      (0 : N) ∈ W ∧ (∀ {y}, y ∈ W → -y ∈ W) ∧ (∀ {y z}, y ∈ W → z ∈ W → y + z ∈ W) :=
    fun r {_} hW => by
      rcases hW_pos r hW with ⟨s, hs, rfl⟩; have ops := p3_coarse_ideal_ops AN hs
      rw [hBN hs]; exact ⟨ops.1, fun h => ops.2.2.1 h, fun h1 h2 => ops.2.2.2.1 h1 h2⟩
  have hιO : ∀ r (c : M), ι c ∈ p3_coarseSubring AN (htr r) := fun r c =>
    (eq_or_ne c 0).elim (fun h => h ▸ hι0 ▸ Or.inl rfl) fun hc =>
      (Classical.em (spineVdiv 1 c)).elim (fun h => Or.inr (Or.inl (by rwa [← hι1, hιvd])))
        fun hn => Or.inr (Or.inr fun hcd => (hltr r ⟨inv_ne_zero hc, (p3_vdiv_inv_iff AM hc).mpr
          ((AM.vdiv_total 1 c).resolve_left hn), fun h' => hn (by
            simpa [inv_mul_cancel₀ hc] using AM.vdiv_mul_r h' c)⟩).2 (by rwa [hιinv]))
  have hmc_mul : ∀ r (c : M) {W₁ W₀ V₁ V₀}, W₁ ∈ spineCKFamily J ι r → W₀ ∈ spineCKFamily J ι r →
      W₁ ∩ Set.range ι = ι '' V₁ → W₀ ∩ Set.range ι = ι '' V₀ →
      (∀ x ∈ V₁, c * x ∈ V₀) → ∀ y ∈ W₁, ι c * y ∈ W₀ :=
    fun r c {W₁ W₀ V₁ V₀} hW₁ hW₀ ht₁ ht₀ h y hy => by
    by_cases hc : c = 0; · rw [hc, hι0, zero_mul]; exact (hW_grp r hW₀).1
    rcases hW_case r hW₁ ht₁ with ⟨rfl, _⟩ | ⟨b₁, hb₁, rfl, rfl⟩
    · refine hWr_sub r hW₀ ?_; rw [hWr r] at hy ⊢
      exact (p3_coarse_ideal_ops AN (htr r)).2.2.2.2.1 (hιO r c) hy
    have hcb : c * b₁ ∈ V₀ := h b₁ (by
      dsimp only [BM]; rw [p3_basicSet_pos AM.compat hb₁]; exact (p3_coarse_ideal_ops AM hb₁).2.1)
    rcases hW_case r hW₀ ht₀ with ⟨_, rfl⟩ | ⟨b₀, hb₀, rfl, rfl⟩
    · exact (mul_ne_zero hc hb₁.1 hcb).elim
    let ψ : spineLang.BoundedFormula Empty 3 :=
      ((spineCdomFml (Term.var (Sum.inr 1)) (Term.var (Sum.inr 3))).imp
        (spineCdomFml (Term.var (Sum.inr 0)) (Functions.apply₂ (Sum.inl Ring.mulFunc)
          (Term.var (Sum.inr 2)) (Term.var (Sum.inr 3))))).all
    have hrψ : ∀ {K : Type} [spineLang.Structure K] [Field K], p3_RingCompat K →
        ∀ u₀ u₁ u₂ : K, ψ.Realize default ![u₀, u₁, u₂] ↔
          ∀ z : K, spineCdom u₁ z → spineCdom u₀ (u₂ * z) := fun {_ _ _} hcK u₀ u₁ u₂ =>
      BoundedFormula.realize_all.trans (forall_congr' fun z => BoundedFormula.realize_imp.trans
        (imp_congr (iff_of_eq (congr_arg (Structure.RelMap (L := spineLang) (n := 2)
            (Sum.inr true)) (funext fun i => by fin_cases i <;> rfl)))
          ((iff_of_eq (congr_arg (Structure.RelMap (L := spineLang) (n := 2) (Sum.inr true))
            (funext fun i => by fin_cases i <;> rfl))).trans
            (iff_of_eq (congr_arg (spineCdom u₀) (hcK.2.1 _))))))
    have hmM : ψ.Realize default ![b₀, b₁, c] := (hrψ AM.compat b₀ b₁ c).mpr fun z hz => by
      have := h z (by dsimp only [BM]; rw [p3_basicSet_pos AM.compat hb₁]; exact Or.inr hz)
      rw [show BM b₀ = _ from p3_basicSet_pos AM.compat hb₀] at this
      exact this.resolve_left (mul_ne_zero hc (AM.cdom_dom hz).2.1)
    have hmN := (hrψ AN.compat (ι b₀) (ι b₁) (ι c)).mp (by
      rw [show ![ι b₀, ι b₁, ι c] = ι ∘ ![b₀, b₁, c] from funext fun i => by fin_cases i <;> rfl]
      exact (spineACVFTheory_isModelComplete M N hM hN ι 3 ψ _).mpr hmM)
    rw [show BN (ι b₁) = _ from p3_basicSet_pos AN.compat ((hιpos b₁).mpr hb₁)] at hy
    dsimp only [BN]; rw [p3_basicSet_pos AN.compat ((hιpos b₀).mpr hb₀)]
    exact hy.elim (fun e => Or.inl (by simp [e])) fun hz => Or.inr (hmN y hz)
  have hck : ∀ r : J, SatisfiesConditionCK spineBasisFormula ι (spineCKFamily J ι r) := fun r => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ (rfl | ⟨a, _, rfl⟩); · exact ⟨![tr r], rfl⟩
      exact ⟨![ι a], rfl⟩
    · rintro _ ⟨c, rfl⟩; rw [show c = ![c 0] from funext fun i => by fin_cases i; rfl]
      exact (Classical.em (spineIsPosVal (c 0))).elim
        (fun hc => ⟨BN (ι (c 0)), Or.inr ⟨c 0, hc, rfl⟩, hBa_tr _⟩)
        fun hc => ⟨BN (tr r), Or.inl rfl, by rw [p3_basicSet_neg AM.compat hc]; exact hWr_tr r⟩
    · rintro _ (rfl | ⟨a, _, rfl⟩)
      · exact ⟨BM 0, ⟨![0], rfl⟩, by
          dsimp only [BM]; rw [p3_basicSet_neg AM.compat fun h => h.1 rfl]; exact hWr_tr r⟩
      · exact ⟨BM a, ⟨![a], rfl⟩, hBa_tr a⟩
    · intro a₀ a₁ V₀ V₁ _ _ W₀ W₁ hW₀ hW₁ ht₀ ht₁ hdisj
      rw [Set.disjoint_left]; rintro _ ⟨y₀, hy₀, rfl⟩ ⟨y₁, hy₁, he⟩
      have htot : W₁ ⊆ W₀ ∨ W₀ ⊆ W₁ := by
        rcases hW_pos r hW₀ with ⟨s₀, hs₀, rfl⟩; rcases hW_pos r hW₁ with ⟨s₁, hs₁, rfl⟩
        exact (AN.cdom_total hs₀ hs₁).imp (hsubN hs₀ hs₁) (hsubN hs₁ hs₀)
      rcases htot with hs | hs
      · exact Set.disjoint_left.mp hdisj ⟨a₁ - a₀, (htr_eq ht₀ _).mp (by
          rw [show ι (a₁ - a₀) = y₀ + -y₁ by
            rw [sub_eq_add_neg, hιadd, hιneg]; linear_combination he]
          exact (hW_grp r hW₀).2.2 hy₀ ((hW_grp r hW₀).2.1 (hs hy₁))), add_sub_cancel a₀ a₁⟩
          ⟨0, (htr_eq ht₁ 0).mp (hι0 ▸ (hW_grp r hW₁).1), add_zero a₁⟩
      · exact Set.disjoint_left.mp hdisj
          ⟨0, (htr_eq ht₀ 0).mp (hι0 ▸ (hW_grp r hW₀).1), add_zero a₀⟩
          ⟨a₀ - a₁, (htr_eq ht₁ _).mp (by
            rw [show ι (a₀ - a₁) = y₁ + -y₀ by
              rw [sub_eq_add_neg, hιadd, hιneg]; linear_combination -he]
            exact (hW_grp r hW₁).2.2 hy₁ ((hW_grp r hW₁).2.1 (hs hy₀))), add_sub_cancel a₁ a₀⟩
    · intro n f a V₀ V _ _ hf W₀ W hW₀ hW ht₀ ht y hy
      have h0V : ∀ i, (0 : M) ∈ V i := fun i => (htr_eq (ht i) 0).mp (hι0 ▸ (hW_grp r (hW i)).1)
      have hg0 := hW_grp r hW₀; rcases f with rf | e; swap; · exact e.elim
      cases rf with
      | zero => exact ⟨0, hg0.1, by simp [AN.compat.2.2.2.1]⟩
      | one => exact ⟨0, hg0.1, by simp [AN.compat.2.2.2.2]⟩
      | neg =>
        refine ⟨-y 0, ?_, by simp only [AN.compat.2.2.1]; dsimp; ring⟩
        simpa [hιneg, hι1] using hmc_mul r (-1) (hW 0) hW₀ (ht 0) ht₀ (fun x hx => by
          rcases hf ![x] (fun i => by fin_cases i; exact hx) with ⟨z, hz, he⟩
          simp only [AM.compat.2.2.1, Matrix.cons_val_zero] at he
          rwa [show -1 * x = z by linear_combination -he]) (y 0) (hy 0)
      | add =>
        have hst : ∀ i : Fin 2, y i ∈ W₀ := fun i => by
          simpa [hι1] using hmc_mul r 1 (hW i) hW₀ (ht i) ht₀ (fun x hx => by
            rcases hf (fun j => if j = i then x else 0) (fun j => by
              split_ifs with h; · exact h ▸ hx
              · exact h0V j) with ⟨z, hz, he⟩
            simp only [AM.compat.1] at he
            fin_cases i
            · dsimp at he; rwa [show 1 * x = z by linear_combination -he]
            · dsimp at he; rwa [show 1 * x = z by linear_combination -he]) (y i) (hy i)
        exact ⟨y 0 + y 1, hg0.2.2 (hst 0) (hst 1), by simp only [AN.compat.1]; dsimp; ring⟩
      | mul =>
        have hm0 : ∀ x ∈ V 0, a 1 * x ∈ V₀ := fun x hx => by
          rcases hf ![x, 0] (fun i => by
            fin_cases i; · exact hx
            · exact h0V 1) with ⟨z, hz, he⟩
          simp only [AM.compat.2.1, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at he
          rwa [show a 1 * x = z by linear_combination -he]
        have hm1 : ∀ x ∈ V 1, a 0 * x ∈ V₀ := fun x hx => by
          rcases hf ![0, x] (fun i => by
            fin_cases i; · exact h0V 0
            · exact hx) with ⟨z, hz, he⟩
          simp only [AM.compat.2.1, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at he
          rwa [show a 0 * x = z by linear_combination -he]
        have hyy : y 0 * y 1 ∈ W₀ := by
          have hwO : ∀ {W'}, W' ∈ spineCKFamily J ι r → ∀ {z}, z ∈ W' →
              z ∈ p3_coarseSubring AN (htr r) := fun {_} hW' {_} hz => by
            rcases hW_pos r hW' with ⟨s, hs, rfl⟩
            rw [show BN s = _ from p3_basicSet_pos AN.compat hs] at hz
            exact hz.elim (· ▸ Or.inl rfl) fun hc => Or.inr (Or.inl (AN.cdom_dom hc).2.2.1)
          rcases hW_case r (hW 0) (ht 0) with ⟨h0r, _⟩ | ⟨b₀, hb₀, h0b, hV0b⟩
          · refine hWr_sub r hW₀ ?_; have h0y := h0r ▸ hy 0; rw [hWr r] at h0y ⊢
            have hm := (p3_coarse_ideal_ops AN (htr r)).2.2.2.2.1 (hwO (hW 1) (hy 1)) h0y
            rwa [mul_comm] at hm
          rcases hW_case r (hW 1) (ht 1) with ⟨h1r, _⟩ | ⟨b₁, hb₁, h1b, hV1b⟩
          · refine hWr_sub r hW₀ ?_; have h1y := h1r ▸ hy 1; rw [hWr r] at h1y ⊢
            exact (p3_coarse_ideal_ops AN (htr r)).2.2.2.2.1 (hwO (hW 0) (hy 0)) h1y
          have hVG : ∀ {u w}, u ∈ V₀ → w ∈ V₀ → u - w ∈ V₀ :=
            fun {_ _} hu hw => (htr_eq ht₀ _).mp (by
            rw [sub_eq_add_neg, hιadd, hιneg]
            exact hg0.2.2 ((htr_eq ht₀ _).mpr hu) (hg0.2.1 ((htr_eq ht₀ _).mpr hw)))
          have hb0V : b₀ ∈ V 0 := by
            rw [hV0b, show BM b₀ = _ from p3_basicSet_pos AM.compat hb₀]
            exact (p3_coarse_ideal_ops AM hb₀).2.1
          have hb1V : b₁ ∈ V 1 := by
            rw [hV1b, show BM b₁ = _ from p3_basicSet_pos AM.compat hb₁]
            exact (p3_coarse_ideal_ops AM hb₁).2.1
          rcases hf ![b₀, b₁] (fun i => by
            fin_cases i; · exact hb0V
            · exact hb1V) with ⟨z, hz, he⟩
          simp only [AM.compat.2.1, Matrix.cons_val_zero, Matrix.cons_val_one] at he
          have hbb : b₀ * b₁ ∈ V₀ := by
            rw [show b₀ * b₁ = z - a 1 * b₀ - a 0 * b₁ by linear_combination -he]
            exact hVG (hVG hz (hm0 b₀ hb0V)) (hm1 b₁ hb1V)
          rcases hW_case r hW₀ ht₀ with ⟨_, rfl⟩ | ⟨c₀, hc₀, rfl, hVc⟩
          · exact (mul_ne_zero hb₀.1 hb₁.1 hbb).elim
          rw [hVc, show BM c₀ = _ from p3_basicSet_pos AM.compat hc₀] at hbb
          have hcd := hbb.resolve_left (mul_ne_zero hb₀.1 hb₁.1)
          have hy0 := h0b ▸ hy 0; have hy1 := h1b ▸ hy 1
          rw [show BN (ι b₀) = _ from p3_basicSet_pos AN.compat ((hιpos b₀).mpr hb₀)] at hy0
          rw [show BN (ι b₁) = _ from p3_basicSet_pos AN.compat ((hιpos b₁).mpr hb₁)] at hy1
          rw [hBN ((hιpos c₀).mpr hc₀)]
          rcases hy0 with e0 | hy0; · exact Or.inl (by simp [e0])
          rcases hy1 with e1 | hy1; · exact Or.inl (by simp [e1])
          have ops := p3_coarse_ideal_ops AN ((hιpos c₀).mpr hc₀)
          rcases AM.cdom_total hb₀ hb₁ with hle | hle
          · exact ops.2.2.2.2.1 (Or.inr (Or.inl (AN.cdom_dom hy0).2.2.1))
              (Or.inr (AN.cdom_trans ((hιcd c₀ b₁).mpr (AM.cdom_trans hcd (AM.cdom_mul hle
                (AM.cdom_of_vdiv hb₁ hb₁.1 (p3_vdiv_refl AM b₁))))) hy1))
          · have hm := ops.2.2.2.2.1 (Or.inr (Or.inl (AN.cdom_dom hy1).2.2.1))
              (Or.inr (AN.cdom_trans ((hιcd c₀ b₀).mpr (AM.cdom_trans hcd (AM.cdom_mul
                (AM.cdom_of_vdiv hb₀ hb₀.1 (p3_vdiv_refl AM b₀)) hle))) hy0))
            rwa [mul_comm] at hm
        refine ⟨ι (a 1) * y 0 + ι (a 0) * y 1 + y 0 * y 1, hg0.2.2 (hg0.2.2
          (hmc_mul r (a 1) (hW 0) hW₀ (ht 0) ht₀ hm0 _ (hy 0))
          (hmc_mul r (a 0) (hW 1) hW₀ (ht 1) ht₀ hm1 _ (hy 1))) hyy, ?_⟩
        simp only [AN.compat.2.1]; dsimp; ring
    · intro a ha V₀ V₁ _ _ h0out hinvM W₀ W₁ hW₀ hW₁ ht₀ ht₁
      have h0N : (0 : N) ∉ (fun y => ι a + y) '' W₁ := fun ⟨y, hy, he⟩ => h0out ⟨-a,
        (htr_eq ht₁ _).mp (by rwa [hιneg, show -ι a = y by linear_combination -he]),
        add_neg_cancel a⟩
      refine ⟨h0N, fun y hy => ?_⟩
      have hia : ι a ≠ 0 := fun h => ha (ι.injective (h.trans hι0.symm))
      have hay : ι a + y ≠ 0 := fun h => h0N ⟨y, hy, h⟩
      rcases hW_case r hW₁ ht₁ with ⟨rfl, _⟩ | ⟨b₁, hb₁, rfl, rfl⟩
      · let O := p3_coarseSubring AN (htr r); have hiaiO : (ι a)⁻¹ ∈ O := hιinv a ▸ hιO r a⁻¹
        rw [hWr r] at hy
        have hnu : ι a + y ∉ O.nonunits := fun hs => (((p3_nonunits_iff O (ι a)).mp (by
          rw [show ι a = ι a + y - y by ring]; exact O.nonunits.sub_mem hs
            ((p3_coarse_nonunits_iff AN (htr r)).mpr hy))).resolve_left hia) hiaiO
        refine ⟨(ι a + y)⁻¹ - (ι a)⁻¹, hWr_sub r hW₀ ?_, by ring⟩
        rw [show (ι a + y)⁻¹ - (ι a)⁻¹ = (ι a)⁻¹ * (ι a + y)⁻¹ * -y by field_simp; ring, hWr r]
        exact (p3_coarse_ideal_ops AN (htr r)).2.2.2.2.1 (mul_mem hiaiO (Classical.not_not.mp
          fun hn => hnu ((p3_nonunits_iff O _).mpr (Or.inr hn))))
          ((p3_coarse_ideal_ops AN (htr r)).2.2.1 hy)
      rcases hinvM b₁ (by dsimp only [BM]; rw [p3_basicSet_pos AM.compat hb₁]; exact
        (p3_coarse_ideal_ops AM hb₁).2.1) with ⟨z₀, hz₀, hez⟩
      rcases hW_case r hW₀ ht₀ with ⟨_, rfl⟩ | ⟨b₀, hb₀, rfl, rfl⟩
      · have h0z : z₀ = 0 := hz₀; dsimp only at hez; rw [h0z, add_zero, inv_inj] at hez
        exact (hb₁.1 (add_left_cancel (hez.symm.trans (add_zero a).symm))).elim
      let mulT : spineLang.Term (Empty ⊕ Fin 6) → spineLang.Term (Empty ⊕ Fin 6) →
        spineLang.Term (Empty ⊕ Fin 6) := Functions.apply₂ (Sum.inl Ring.mulFunc)
      let ψ : spineLang.BoundedFormula Empty 4 :=
        ((spineCdomFml (Term.var (Sum.inr 1)) (Term.var (Sum.inr 4))).imp
          (((mulT (Functions.apply₂ (Sum.inl Ring.addFunc) (Term.var (Sum.inr 2))
              (Term.var (Sum.inr 4))) (Term.var (Sum.inr 5))).bdEqual
              (Term.func (Sum.inl Ring.oneFunc) Fin.elim0)).imp
            (spineCdomFml (Term.var (Sum.inr 0))
              (mulT (mulT (Functions.apply₁ (Sum.inl Ring.negFunc) (Term.var (Sum.inr 4)))
                (Term.var (Sum.inr 3))) (Term.var (Sum.inr 5))))).all).all
      have hrψ : ∀ {K : Type} [spineLang.Structure K] [Field K], p3_RingCompat K →
          ∀ u₀ u₁ c ci : K, ψ.Realize default ![u₀, u₁, c, ci] ↔ ∀ z : K,
            spineCdom u₁ z → ∀ w : K, (c + z) * w = 1 → spineCdom u₀ (-z * ci * w) := by
        intro K _ _ hcK u₀ u₁ c ci
        refine BoundedFormula.realize_all.trans (forall_congr' fun z =>
          BoundedFormula.realize_imp.trans (imp_congr ?_
            (BoundedFormula.realize_all.trans (forall_congr' fun w =>
              BoundedFormula.realize_imp.trans (imp_congr ?_ ?_)))))
        · exact iff_of_eq (congr_arg (Structure.RelMap (L := spineLang) (n := 2) (Sum.inr true))
            (funext fun i => by fin_cases i <;> rfl))
        · rw [BoundedFormula.realize_bdEqual, p3_oneTerm_realize hcK]
          change Structure.funMap (L := spineLang) (Sum.inl Ring.mulFunc) _ = 1 ↔ _
          rw [hcK.2.1]; exact iff_of_eq (congr_arg (· * w = 1) (hcK.1 _))
        · refine (iff_of_eq (congr_arg (Structure.RelMap (L := spineLang) (n := 2) (Sum.inr true))
            (funext fun i => by fin_cases i <;> rfl))).trans
            (iff_of_eq (congr_arg (spineCdom u₀) ?_))
          refine (hcK.2.1 _).trans (congr_arg (· * w) ?_)
          exact (hcK.2.1 _).trans (congr_arg (· * ci) (hcK.2.2.1 _))
      have hmM : ψ.Realize default ![b₀, b₁, a, a⁻¹] := (hrψ AM.compat b₀ b₁ a a⁻¹).mpr
        fun z hz w hw => by
          have haz : a + z ≠ 0 := fun h => by simp [h] at hw
          have hwe : w = (a + z)⁻¹ := mul_left_cancel₀ haz (hw.trans (mul_inv_cancel₀ haz).symm)
          rcases hinvM z (by dsimp only [BM]; rw [p3_basicSet_pos AM.compat hb₁]; exact Or.inr hz)
            with ⟨d, hd, he⟩
          have hde : d = -z * a⁻¹ * w := by
            dsimp only at he
            rw [hwe, show d = (a + z)⁻¹ - a⁻¹ by linear_combination he]; field_simp; ring
          rw [show BM b₀ = _ from p3_basicSet_pos AM.compat hb₀, hde] at hd
          exact hd.resolve_left (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (AM.cdom_dom hz).2.1)
            (inv_ne_zero ha)) (hwe ▸ inv_ne_zero haz))
      have hmN := (hrψ AN.compat (ι b₀) (ι b₁) (ι a) (ι a⁻¹)).mp (by
        rw [show ![ι b₀, ι b₁, ι a, ι a⁻¹] = ι ∘ ![b₀, b₁, a, a⁻¹] from
          funext fun i => by fin_cases i <;> rfl]
        exact (spineACVFTheory_isModelComplete M N hM hN ι 4 ψ _).mpr hmM)
      refine ⟨(ι a + y)⁻¹ - (ι a)⁻¹, ?_, by ring⟩
      rw [show BN (ι b₁) = _ from p3_basicSet_pos AN.compat ((hιpos b₁).mpr hb₁)] at hy
      dsimp only [BN]; rw [p3_basicSet_pos AN.compat ((hιpos b₀).mpr hb₀)]
      refine hy.elim (fun e => Or.inl (by simp [e])) fun hy => Or.inr ?_
      rw [show (ι a + y)⁻¹ - (ι a)⁻¹ = -y * ι a⁻¹ * (ι a + y)⁻¹ by rw [hιinv]; field_simp; ring]
      exact hmN y hy (ι a + y)⁻¹ (mul_inv_cancel₀ hay)
  have hmon : ∀ r : J, ckMonad (spineCKFamily J ι r) = BN (tr r) := fun r =>
    Set.Subset.antisymm (fun _ h => h _ (Or.inl rfl)) fun _ hy _ hW => hWr_sub r hW hy
  have hrev : ∀ r₁ r₂ : J, r₁ < r₂ →
      ckMonad (spineCKFamily J ι r₂) ⊂ ckMonad (spineCKFamily J ι r₁) := fun r₁ r₂ h => by
    have hl : toLex (Sum.inr r₁ : ℚ ⊕ J) < toLex (Sum.inr r₂) := Sum.Lex.inr_lt_inr_iff.mpr h
    rw [hmon, hmon]
    refine ⟨hsubN (htr r₁) (htr r₂) ((p3_spineModel_cdom_gen _ _ _).mpr hl.le), fun hs => ?_⟩
    have := hs (show tr r₁ ∈ BN (tr r₁) by rw [hWr]; exact (p3_coarse_ideal_ops AN (htr r₁)).2.1)
    rw [hWr] at this
    exact hl.not_ge ((p3_spineModel_cdom_gen _ _ _).mp (this.resolve_left (htr r₁).1))
  have hinj : Function.Injective (fun r : J => ckMonad (spineCKFamily J ι r)) := fun a b he =>
    (lt_trichotomy a b).elim (fun h => ((hrev a b h).ne he.symm).elim)
      (·.elim id fun h => ((hrev b a h).ne he).elim)
  have h0b : basicSet spineBasisFormula N (ι ∘ ![(0 : M)]) = {0} := by
    rw [show ι ∘ ![(0 : M)] = ![(0 : N)] from funext fun i => by fin_cases i; exact hι0]
    exact p3_basicSet_neg AN.compat fun h => h.1 rfl
  refine ⟨hM, hN, ι, hι, ⟨ιe, hιe⟩, conditionCK_implies_topologicalLExtension AM.compat AN.compat
      (hck (Classical.arbitrary J)), Set.Subset.antisymm (fun y hy => h0b ▸ hy ![0]) fun y hy c =>
      by rw [Set.mem_singleton_iff.mp hy, show ι ∘ c = ![ι (c 0)] from
           funext fun i => by fin_cases i; rfl, p3_basicSet_spine AN.compat]
         exact (Classical.em _).imp (⟨·, Or.inl rfl⟩) (⟨·, rfl⟩),
    fun r => ⟨hck r, hmon r, (hmon r).trans (hWr r), by
      rw [hmon, hWr]; exact (p3_coarse_ideal_ops AN (htr r)).2.1,
      fun hm => (htr r).1 (Set.mem_singleton_iff.mp (h0b ▸ hm))⟩, hrev, hinj⟩

/-- The lexicographically ordered countable rational sequence space `Lex (Nat -> Q)`, a nonempty
dense linear order without endpoints of exact continuum cardinality `2 ^ aleph_0`. -/
abbrev ContinuumSpine : Type := Lex (ℕ → ℚ)

/-- Explicit countable (`J = Q`) and uncountable continuum (`J = ContinuumSpine`, of exact
cardinality `2 ^ aleph_0`) instantiations of `spine_elementary_ck_disproof`, yielding strictly
order-reversing injective families of non-canonical Condition `C(K)`-monads of countable and
continuum cardinality over `SpineModel Q`. -/
theorem spine_countable_and_continuum_ck_monads :
    (∃ ι : spineLang.Embedding (SpineModel ℚ) (SpineModel (ℚ ⊕ₗ ℚ)),
      (∃ ιe : spineLang.ElementaryEmbedding (SpineModel ℚ) (SpineModel (ℚ ⊕ₗ ℚ)),
        ∀ x : SpineModel ℚ, ιe x = ι x) ∧
      canonicalMonad spineBasisFormula ι = {0} ∧
      (∀ q : ℚ, SatisfiesConditionCK spineBasisFormula ι (spineCKFamily ℚ ι q) ∧
        spineGen (ℚ ⊕ₗ ℚ) (toLex (Sum.inr q)) ∈ ckMonad (spineCKFamily ℚ ι q) ∧
        spineGen (ℚ ⊕ₗ ℚ) (toLex (Sum.inr q)) ∉
          basicSet spineBasisFormula (SpineModel (ℚ ⊕ₗ ℚ)) (ι ∘ ![0])) ∧
      (∀ q₁ q₂ : ℚ, q₁ < q₂ →
        ckMonad (spineCKFamily ℚ ι q₂) ⊂ ckMonad (spineCKFamily ℚ ι q₁)) ∧
      Function.Injective (fun q : ℚ => ckMonad (spineCKFamily ℚ ι q))) ∧
    (∃ ι : spineLang.Embedding (SpineModel ℚ) (SpineModel (ℚ ⊕ₗ ContinuumSpine)),
      (∃ ιe : spineLang.ElementaryEmbedding (SpineModel ℚ) (SpineModel (ℚ ⊕ₗ ContinuumSpine)),
        ∀ x : SpineModel ℚ, ιe x = ι x) ∧
      canonicalMonad spineBasisFormula ι = {0} ∧
      (∀ r : ContinuumSpine,
        SatisfiesConditionCK spineBasisFormula ι (spineCKFamily ContinuumSpine ι r) ∧
        spineGen (ℚ ⊕ₗ ContinuumSpine) (toLex (Sum.inr r)) ∈
          ckMonad (spineCKFamily ContinuumSpine ι r) ∧
        spineGen (ℚ ⊕ₗ ContinuumSpine) (toLex (Sum.inr r)) ∉
          basicSet spineBasisFormula (SpineModel (ℚ ⊕ₗ ContinuumSpine)) (ι ∘ ![0])) ∧
      (∀ r₁ r₂ : ContinuumSpine, r₁ < r₂ →
        ckMonad (spineCKFamily ContinuumSpine ι r₂) ⊂
          ckMonad (spineCKFamily ContinuumSpine ι r₁)) ∧
      Function.Injective (fun r : ContinuumSpine => ckMonad (spineCKFamily ContinuumSpine ι r)) ∧
      Cardinal.mk (Set.range
        (fun r : ContinuumSpine => ckMonad (spineCKFamily ContinuumSpine ι r))) =
          2 ^ Cardinal.aleph0 ∧
      ¬ Countable (Set.range
        (fun r : ContinuumSpine => ckMonad (spineCKFamily ContinuumSpine ι r)))) := by
  rcases spine_elementary_ck_disproof ℚ with ⟨_, _, ιQ, _, heQ, _, hcQ, hQ, hrQ, hiQ⟩
  rcases @spine_elementary_ck_disproof ContinuumSpine inferInstance ⟨toLex 0⟩
    ⟨fun x => ⟨toLex (Function.update (ofLex x) 0 (ofLex x 0 - 1)),
      Pi.toLex_update_lt_self_iff.mpr (sub_one_lt _)⟩⟩
    ⟨fun x => ⟨toLex (Function.update (ofLex x) 0 (ofLex x 0 + 1)),
      Pi.lt_toLex_update_self_iff.mpr (lt_add_one _)⟩⟩
    ⟨fun x y ⟨i, hp, hl⟩ => ⟨toLex (Function.update (ofLex x) i ((ofLex x i + ofLex y i) / 2)),
      ⟨i, fun j hj => (Function.update_of_ne hj.ne _ _).symm, by
        change ofLex x i < Function.update (ofLex x) i _ i
        rw [Function.update_self]; exact left_lt_add_div_two.mpr hl⟩,
      ⟨i, fun j hj => (Function.update_of_ne hj.ne _ _).trans (hp j hj), by
        change Function.update (ofLex x) i _ i < ofLex y i
        rw [Function.update_self]; exact add_div_two_lt_right.mpr hl⟩⟩⟩
    with ⟨_, _, ιR, _, heR, _, hcR, hR, hrR, hiR⟩
  have hcd : Cardinal.mk (Set.range
      (fun r : ContinuumSpine => ckMonad (spineCKFamily ContinuumSpine ιR r))) =
      2 ^ Cardinal.aleph0 := by
    have _ : Countable ℚ := Function.Injective.countable (f := fun q : ℚ => (q.num, q.den))
      fun _ _ h => Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
    rw [Cardinal.mk_range_eq _ hiR]; change Cardinal.mk (ℕ → ℚ) = _
    rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_eq_aleph0 ℚ, Cardinal.lift_id,
      Cardinal.power_self_eq le_rfl]
  exact ⟨⟨ιQ, heQ, hcQ, fun q => ⟨(hQ q).1, (hQ q).2.2.2.1, (hQ q).2.2.2.2⟩, hrQ, hiQ⟩,
    ⟨ιR, heR, hcR, fun r => ⟨(hR r).1, (hR r).2.2.2.1, (hR r).2.2.2.2⟩, hrR, hiR, hcd,
      fun hc => (hcd ▸ Cardinal.cantor Cardinal.aleph0).not_ge (Cardinal.mk_le_aleph0_iff.mpr hc)⟩⟩

/-- Universe-lifted relational extension language of `spineACVFTheory` in universe `u`. -/
def spineExtLangULift.{u} : FirstOrder.Language.{u, u} where
  Functions _ := PEmpty.{u + 1}
  Relations | 2 => ULift.{u} Bool | _ => PEmpty.{u + 1}

/-- Canonical language homomorphism from `spineLang` to its universe-`u` lift. -/
def spineLiftLHom.{u} : spineLang →ᴸ FirstOrder.Language.ring.sum spineExtLangULift.{u} :=
  FirstOrder.Language.LHom.sumMap (FirstOrder.Language.LHom.id FirstOrder.Language.ring)
    { onFunction := fun {_} f => f.elim
      onRelation := fun {n} r =>
        match n, r with | 2, b => ULift.up b | 0, e | 1, e | _ + 3, e => e.elim }

/-- Universe-polymorphic lift of `spineACVFTheory` to `Language.{u, u}`. -/
noncomputable def spineACVFTheoryULift.{u} :
    (FirstOrder.Language.ring.sum spineExtLangULift.{u}).Theory :=
  spineLiftLHom.{u}.onTheory spineACVFTheory

/-- Universe-polymorphic lift of `spineBasisFormula` to `Language.{u, u}`. -/
def spineBasisFormulaULift.{u} :
    (FirstOrder.Language.ring.sum spineExtLangULift.{u}).BoundedFormula Empty (1 + 1) :=
  spineLiftLHom.{u}.onBoundedFormula spineBasisFormula

private lemma p3_lift_tm_surj.{u} {α : Type*} :
    ∀ t : (Language.ring.sum spineExtLangULift.{u}).Term α,
      ∃ s : spineLang.Term α, spineLiftLHom.{u}.onTerm s = t
  | .var a => ⟨.var a, rfl⟩
  | .func (Sum.inr e) _ => e.elim
  | .func (Sum.inl rf) ts => ⟨.func (Sum.inl rf) fun i => (p3_lift_tm_surj (ts i)).choose,
      congr_arg _ (funext fun i => (p3_lift_tm_surj (ts i)).choose_spec)⟩

private lemma p3_lift_bf_surj.{u} : ∀ {n : ℕ}
    (ψ : (Language.ring.sum spineExtLangULift.{u}).BoundedFormula Empty n),
    ∃ ψ₀ : spineLang.BoundedFormula Empty n, spineLiftLHom.{u}.onBoundedFormula ψ₀ = ψ
  | _, .falsum => ⟨.falsum, rfl⟩
  | _, .equal a b => let ⟨s₁, e₁⟩ := p3_lift_tm_surj a; let ⟨s₂, e₂⟩ := p3_lift_tm_surj b
      ⟨.equal s₁ s₂, by subst e₁ e₂; rfl⟩
  | _, .rel (Sum.inl e) _ | _, .rel (l := 0) (Sum.inr e) _
  | _, .rel (l := 1) (Sum.inr e) _ | _, .rel (l := _ + 3) (Sum.inr e) _ => e.elim
  | _, .rel (l := 2) (Sum.inr ⟨b⟩) ts =>
    ⟨.rel (l := 2) (Sum.inr b) fun i => (p3_lift_tm_surj (ts i)).choose,
      congr_arg _ (funext fun i => (p3_lift_tm_surj (ts i)).choose_spec)⟩
  | _, .imp a b => let ⟨g₁, e₁⟩ := p3_lift_bf_surj a; let ⟨g₂, e₂⟩ := p3_lift_bf_surj b
      ⟨.imp g₁ g₂, by subst e₁ e₂; rfl⟩
  | _, .all f => let ⟨g, e⟩ := p3_lift_bf_surj f; ⟨.all g, by subst e; rfl⟩

private noncomputable abbrev p3_uliftStruct.{u} (M : Type) [spineLang.Structure M] :
    (Language.ring.sum spineExtLangULift.{u}).Structure (ULift.{u} M) where
  funMap {_} f xs := match f with
    | Sum.inl rf => ULift.up (Structure.funMap (L := spineLang) (Sum.inl rf) (ULift.down ∘ xs))
    | Sum.inr e => e.elim
  RelMap {k} r xs := match k, r with
    | 2, Sum.inr b => Structure.RelMap (L := spineLang) (n := 2) (Sum.inr b.down) (ULift.down ∘ xs)
    | _, Sum.inl e | 0, Sum.inr e | 1, Sum.inr e | _ + 3, Sum.inr e => e.elim

private noncomputable def p3_uliftEquiv.{u} (M : Type) [spineLang.Structure M] :
    @Language.Equiv spineLang M (ULift.{u} M) _
      (@LHom.reduct _ _ spineLiftLHom.{u} (ULift.{u} M) (p3_uliftStruct.{u} M)) :=
  let _ := p3_uliftStruct.{u} M; let _ := spineLiftLHom.{u}.reduct (ULift.{u} M)
  { toEquiv := Equiv.ulift.symm
    map_fun' := fun {_} f _ => by rcases f with rf | e; (cases rf <;> rfl); exact e.elim
    map_rel' := fun {k} r _ => by
      rcases r with e | b; · exact e.elim
      match k, b with | 2, _ => exact Iff.rfl | 0, e | 1, e | _ + 3, e => exact e.elim }

private lemma p3_ulift_isModel.{u} (M : Type) [spineLang.Structure M]
    (hM : spineACVFTheory.Model M) :
    @Theory.Model _ (ULift.{u} M) (p3_uliftStruct.{u} M) spineACVFTheoryULift.{u} := by
  let _ := p3_uliftStruct.{u} M; let _ := spineLiftLHom.{u}.reduct (ULift.{u} M)
  have _ := LHom.isExpansionOn_reduct spineLiftLHom.{u} (ULift.{u} M)
  exact (LHom.onTheory_model spineLiftLHom.{u} spineACVFTheory).mpr ⟨fun σ hσ =>
    (StrongHomClass.realize_sentence (p3_uliftEquiv.{u} M) σ).mp (hM.realize_of_mem σ hσ)⟩

/-- Complete, model-complete Pillay topological field theory counterexample in every universe `u`:
`spineACVFTheoryULift.{u}` is complete, model-complete, and a Pillay topological field theory with
basis formula `spineBasisFormulaULift.{u}`, yet has an elementary extension and Condition `C(K)`
family whose monad contains an element outside `phi(N, iota o c)` for a parameter `c` in `M`. -/
theorem spineACVFTheoryULift_complete_counterexample.{u} :
    spineACVFTheoryULift.{u}.IsComplete ∧
      IsModelComplete spineACVFTheoryULift.{u} ∧
      IsPillayTopologicalFieldTheory spineExtLangULift.{u}
        spineACVFTheoryULift.{u} spineBasisFormulaULift.{u} ∧
      ∃ (M N : Type u)
        (strM : (FirstOrder.Language.ring.sum spineExtLangULift.{u}).Structure M)
        (strN : (FirstOrder.Language.ring.sum spineExtLangULift.{u}).Structure N)
        (hFM : Field M) (hFN : Field N),
        @IsRingCompatible spineExtLangULift.{u} M strM hFM ∧
        @IsRingCompatible spineExtLangULift.{u} N strN hFN ∧
        @FirstOrder.Language.Theory.Model _ M strM spineACVFTheoryULift.{u} ∧
        @FirstOrder.Language.Theory.Model _ N strN spineACVFTheoryULift.{u} ∧
        ∃ (ι : @FirstOrder.Language.Embedding _ M N strM strN) (Wtilde : Set (Set N)),
          @SatisfiesConditionCK spineExtLangULift.{u} 1 spineBasisFormulaULift.{u}
            M N strM strN hFM hFN ι Wtilde ∧
          @IsTopologicalLExtension spineExtLangULift.{u} 1 spineBasisFormulaULift.{u}
            M N strM strN hFM hFN ι ∧
          ∃ (t : N) (c : Fin 1 → M),
            t ∈ ckMonad Wtilde ∧
            t ∉ @basicSet _ 1 spineBasisFormulaULift.{u} N strN (ι ∘ c) := by
  have hcomp : spineACVFTheoryULift.{u}.IsComplete := by
    let _ := p3_uliftStruct.{u} (SpineModel ℚ)
    have _ := p3_ulift_isModel.{u} (SpineModel ℚ) (spineModel_isModel ℚ).1
    have _ : Nonempty (ULift.{u} (SpineModel ℚ)) := ⟨⟨0⟩⟩
    refine ⟨⟨Theory.ModelType.of _ (ULift.{u} (SpineModel ℚ))⟩, fun σ => ?_⟩
    rcases p3_lift_bf_surj.{u} σ with ⟨σ₀, rfl⟩
    have htr : ∀ τ : spineLang.Sentence, spineACVFTheory ⊨ᵇ τ →
        spineACVFTheoryULift.{u} ⊨ᵇ spineLiftLHom.{u}.onSentence τ := fun τ hτ =>
      Theory.models_sentence_iff.mpr fun K => by
        let _ := spineLiftLHom.{u}.reduct K; have _ := LHom.isExpansionOn_reduct spineLiftLHom.{u} K
        have _ := (LHom.onTheory_model spineLiftLHom.{u} spineACVFTheory).mp K.is_model
        exact (LHom.realize_onSentence (M := K) spineLiftLHom.{u} τ).mpr (hτ.realize_sentence K)
    exact (spineACVFTheory_isComplete.2 σ₀).imp (htr σ₀) (htr σ₀.not)
  have hmc : IsModelComplete spineACVFTheoryULift.{u} := fun M N _ _ hM hN ι n ψ xs => by
    rcases p3_lift_bf_surj.{u} ψ with ⟨ψ₀, rfl⟩
    let _ := spineLiftLHom.{u}.reduct M; let _ := spineLiftLHom.{u}.reduct N
    have _ := LHom.isExpansionOn_reduct spineLiftLHom.{u} M
    have _ := LHom.isExpansionOn_reduct spineLiftLHom.{u} N
    let ι₀ : spineLang.Embedding M N :=
      { toFun := ι, inj' := ι.injective
        map_fun' := fun {_} f ws => by
          rcases f with rf | e; · exact ι.map_fun (Sum.inl rf) ws
          · exact e.elim
        map_rel' := fun {k} r ws => by
          rcases r with e | b; · exact e.elim
          match k, b with
          | 2, b => exact ι.map_rel (n := 2) (Sum.inr ⟨b⟩) ws
          | 0, e | 1, e | _ + 3, e => exact e.elim }
    simp only [LHom.realize_onBoundedFormula]
    exact p3_spine_isModelComplete_univ M N ((LHom.onTheory_model _ _).mp hM)
      ((LHom.onTheory_model _ _).mp hN) ι₀ n ψ₀ xs
  have hpil : IsPillayTopologicalFieldTheory spineExtLangULift.{u}
      spineACVFTheoryULift.{u} spineBasisFormulaULift.{u} := fun M _ hM => by
    let _ := spineLiftLHom.{u}.reduct M; have _ := LHom.isExpansionOn_reduct spineLiftLHom.{u} M
    rcases p3_pillay_discrete.{u} M ((LHom.onTheory_model _ _).mp hM) with
      ⟨hF, hc, τ, htd, ht2, hcnt, hb, ho⟩
    have hbs : ∀ a : Fin 1 → M, basicSet spineBasisFormulaULift.{u} M a =
        basicSet spineBasisFormula M a := fun _ => Set.ext fun _ =>
      LHom.realize_onBoundedFormula spineLiftLHom.{u} spineBasisFormula
    exact ⟨hF, hc, τ, htd, ht2, fun n f => by
        rcases f with rf | e; · exact hcnt n (Sum.inl rf)
        · exact e.elim,
      by rwa [show basicSet spineBasisFormulaULift.{u} M = _ from funext hbs],
      fun a => (hbs a).symm ▸ ho a⟩
  let mkFld : ∀ (K : Type) [Field K], Field (ULift.{u} K) := fun K _ =>
    let _ : Zero (ULift.{u} K) := ⟨⟨0⟩⟩; let _ : One (ULift.{u} K) := ⟨⟨1⟩⟩
    let _ : Add (ULift.{u} K) := ⟨fun a b => ⟨a.down + b.down⟩⟩
    let _ : Mul (ULift.{u} K) := ⟨fun a b => ⟨a.down * b.down⟩⟩
    let _ : Neg (ULift.{u} K) := ⟨fun a => ⟨-a.down⟩⟩
    let _ : Sub (ULift.{u} K) := ⟨fun a b => ⟨a.down - b.down⟩⟩
    let _ : Inv (ULift.{u} K) := ⟨fun a => ⟨a.down⁻¹⟩⟩
    let _ : Div (ULift.{u} K) := ⟨fun a b => ⟨a.down / b.down⟩⟩
    let _ : SMul ℕ (ULift.{u} K) := ⟨fun n a => ⟨n • a.down⟩⟩
    let _ : SMul ℤ (ULift.{u} K) := ⟨fun n a => ⟨n • a.down⟩⟩
    let _ : SMul ℚ≥0 (ULift.{u} K) := ⟨fun q a => ⟨q • a.down⟩⟩
    let _ : SMul ℚ (ULift.{u} K) := ⟨fun q a => ⟨q • a.down⟩⟩
    let _ : Pow (ULift.{u} K) ℕ := ⟨fun a n => ⟨a.down ^ n⟩⟩
    let _ : Pow (ULift.{u} K) ℤ := ⟨fun a n => ⟨a.down ^ n⟩⟩
    let _ : NatCast (ULift.{u} K) := ⟨fun n => ⟨n⟩⟩
    let _ : IntCast (ULift.{u} K) := ⟨fun n => ⟨n⟩⟩
    let _ : NNRatCast (ULift.{u} K) := ⟨fun q => ⟨q⟩⟩
    let _ : RatCast (ULift.{u} K) := ⟨fun q => ⟨q⟩⟩
    Function.Injective.field ULift.down ULift.down_injective rfl rfl (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  let M₀ := SpineModel ℚ; let N₀ := SpineModel (ℚ ⊕ₗ ℚ)
  rcases spine_elementary_ck_disproof ℚ with ⟨hM₀, hN₀, ι₀, _, _, _, _, h0, _, _⟩
  rcases h0 0 with ⟨⟨c1, c2, c3, c4, c5, c6⟩, _, _, htin, htout⟩
  let sM := p3_uliftStruct.{u} M₀; let sN := p3_uliftStruct.{u} N₀
  let hFM := mkFld M₀; let hFN := mkFld N₀
  have hcM : @IsRingCompatible spineExtLangULift.{u} (ULift.{u} M₀) sM hFM :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hcN : @IsRingCompatible spineExtLangULift.{u} (ULift.{u} N₀) sN hFN :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  let ι : @Language.Embedding _ (ULift.{u} M₀) (ULift.{u} N₀) sM sN :=
    { toFun := fun x => ⟨ι₀ x.down⟩
      inj' := fun _ _ h => ULift.ext _ _ (ι₀.injective (ULift.up.inj h))
      map_fun' := fun {_} f _ => by
        rcases f with rf | e
        · exact congr_arg ULift.up (ι₀.map_fun (Sum.inl rf) _)
        · exact e.elim
      map_rel' := fun {k} r _ => by
        rcases r with e | b; · exact e.elim
        match k, b with
        | 2, b => exact ι₀.map_rel (n := 2) (Sum.inr b.down) (ULift.down ∘ _)
        | 0, e | 1, e | _ + 3, e => exact e.elim }
  have hbs : ∀ (K : Type) [spineLang.Structure K] (a : Fin 1 → ULift.{u} K),
      @basicSet _ 1 spineBasisFormulaULift.{u} (ULift.{u} K) (p3_uliftStruct.{u} K) a =
        ULift.up '' basicSet spineBasisFormula K (ULift.down ∘ a) := fun K _ a => by
    let _ := p3_uliftStruct.{u} K; let _ := spineLiftLHom.{u}.reduct (ULift.{u} K)
    have _ := LHom.isExpansionOn_reduct spineLiftLHom.{u} (ULift.{u} K)
    ext ⟨x⟩; change (spineLiftLHom.{u}.onBoundedFormula spineBasisFormula).Realize _ _ ↔ _
    rw [LHom.realize_onBoundedFormula, Set.mem_image]
    simp only [ULift.up.injEq, exists_eq_right, basicSet, Set.mem_ofPred]
    have h := StrongHomClass.realize_boundedFormula (p3_uliftEquiv.{u} K)
      spineBasisFormula (v := default) (xs := Fin.snoc (ULift.down ∘ a) x)
    exact (iff_of_eq (congr_arg₂ (BoundedFormula.Realize spineBasisFormula)
      (Subsingleton.elim _ _) (funext (Fin.lastCases rfl fun i => by
        simp only [Fin.snoc_castSucc, Function.comp_apply]; rfl)))).trans h
  have hbf : ∀ (K : Type) [spineLang.Structure K] (U : Set (ULift.{u} K)),
      U ∈ @basisFamily _ 1 spineBasisFormulaULift.{u} (ULift.{u} K) (p3_uliftStruct.{u} K) ↔
        ULift.down '' U ∈ basisFamily spineBasisFormula K := fun K _ U =>
    ⟨by rintro ⟨a, rfl⟩; rw [hbs, Set.image_image, Set.image_id']; exact ⟨_, rfl⟩,
     by rintro ⟨a, ha⟩; exact ⟨ULift.up ∘ a, by
          rw [hbs, show ULift.down ∘ ULift.up ∘ a = a from rfl, ha, Set.image_image,
            Set.image_id']⟩⟩
  have hιd : ∀ z : M₀, (ι ⟨z⟩).down = ι₀ z := fun _ => rfl
  have htr : ∀ {W : Set N₀} {V : Set M₀},
      (ULift.up '' W) ∩ Set.range ι = ι '' (ULift.up '' V) ↔ W ∩ Set.range ι₀ = ι₀ '' V :=
    fun {_ _} => ⟨fun h => Set.ext fun y => by
        simpa [ULift.ext_iff, hιd] using Set.ext_iff.mp h ⟨y⟩,
      fun h => Set.ext fun ⟨y⟩ => by simpa [ULift.ext_iff, hιd] using Set.ext_iff.mp h y⟩
  let Wt : Set (Set (ULift.{u} N₀)) := Set.image ULift.up '' spineCKFamily ℚ ι₀ 0
  have hup : ∀ {U : Set (ULift.{u} M₀)}, ULift.up '' (ULift.down '' U) = U :=
    fun {_} => by rw [Set.image_image, Set.image_id']
  have hck : @SatisfiesConditionCK spineExtLangULift.{u} 1 spineBasisFormulaULift.{u}
      (ULift.{u} M₀) (ULift.{u} N₀) sM sN hFM hFN ι Wt := by
    let _ := sM; let _ := sN; let _ := hFM; let _ := hFN
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨W, hW, rfl⟩; rcases c1 hW with ⟨a, rfl⟩; exact ⟨ULift.up ∘ a, hbs N₀ (ULift.up ∘ a)⟩
    · intro V hV; rcases c2 _ ((hbf M₀ V).mp hV) with ⟨W, hW, ht⟩
      exact ⟨_, ⟨W, hW, rfl⟩, by rw [← hup (U := V)]; exact htr.mpr ht⟩
    · rintro _ ⟨W, hW, rfl⟩; rcases c3 W hW with ⟨V, hV, ht⟩
      exact ⟨ULift.up '' V, (hbf M₀ _).mpr (by rwa [Set.image_image, Set.image_id']), htr.mpr ht⟩
    · rintro ⟨a₀⟩ ⟨a₁⟩ V₀ V₁ hV₀ hV₁ _ _ ⟨W₀, hW₀, rfl⟩ ⟨W₁, hW₁, rfl⟩ ht₀ ht₁ hd
      rw [← hup (U := V₀)] at ht₀; rw [← hup (U := V₁)] at ht₁
      have hd₀ := c4 a₀ a₁ _ _ ((hbf M₀ V₀).mp hV₀) ((hbf M₀ V₁).mp hV₁) W₀ W₁ hW₀ hW₁
        (htr.mp ht₀) (htr.mp ht₁) (Set.disjoint_left.mpr fun _ ⟨x₀, hx₀, e0⟩ ⟨x₁, hx₁, he⟩ => by
          subst e0; exact Set.disjoint_left.mp hd
            ⟨⟨x₀⟩, by rcases hx₀ with ⟨⟨_⟩, h, rfl⟩; exact h, rfl⟩
            ⟨⟨x₁⟩, by rcases hx₁ with ⟨⟨_⟩, h, rfl⟩; exact h, ULift.ext _ _ he⟩)
      exact Set.disjoint_left.mpr fun _ ⟨_, ⟨y₀, hy₀, rfl⟩, e0⟩ ⟨_, ⟨y₁, hy₁, rfl⟩, he⟩ => by
        subst e0; exact Set.disjoint_left.mp hd₀ ⟨y₀, hy₀, rfl⟩ ⟨y₁, hy₁, ULift.up.inj he⟩
    · rintro n f a V₀ V hV₀ hV hf _ W ⟨W₀, hW₀, rfl⟩ hW ht₀ ht y hy
      rcases f with rf | e; swap; · exact e.elim
      rw [← hup (U := V₀)] at ht₀
      have hWi : ∀ i, ∃ S ∈ spineCKFamily ℚ ι₀ 0, ULift.up '' S = W i := hW
      rcases c5 n (Sum.inl rf) (ULift.down ∘ a) _ (fun i => ULift.down '' V i) ((hbf M₀ V₀).mp hV₀)
        (fun i => (hbf M₀ _).mp (hV i)) (fun x hx => by
          rcases hf (ULift.up ∘ x) (fun i => by rcases hx i with ⟨⟨_⟩, h, rfl⟩; exact h)
            with ⟨⟨z⟩, hz, he⟩; exact ⟨z, ⟨⟨z⟩, hz, rfl⟩, ULift.up.inj he⟩)
        W₀ (fun i => (hWi i).choose) hW₀ (fun i => (hWi i).choose_spec.1) (htr.mp ht₀)
        (fun i => htr.mp (by rw [(hWi i).choose_spec.2, hup]; exact ht i))
        (ULift.down ∘ y) (fun i => by
          have hm : y i ∈ ULift.up '' (hWi i).choose := (hWi i).choose_spec.2.symm ▸ hy i
          rcases hm with ⟨w, h, he⟩; change (y i).down ∈ _; rwa [← he])
        with ⟨z, hz, he⟩
      exact ⟨⟨z⟩, ⟨z, hz, rfl⟩, ULift.ext _ _ he⟩
    · rintro ⟨a⟩ ha V₀ V₁ hV₀ hV₁ h0 hi _ _ ⟨W₀, hW₀, rfl⟩ ⟨W₁, hW₁, rfl⟩ ht₀ ht₁
      rw [← hup (U := V₀)] at ht₀; rw [← hup (U := V₁)] at ht₁
      rcases c6 a (fun e => ha (ULift.ext _ _ e)) _ _ ((hbf M₀ V₀).mp hV₀) ((hbf M₀ V₁).mp hV₁)
        (fun ⟨x, ⟨⟨_⟩, hx, rfl⟩, he⟩ => h0 ⟨⟨x⟩, hx, ULift.ext _ _ he⟩)
        (fun x ⟨⟨_⟩, hx, rfl⟩ => by
          rcases hi ⟨x⟩ hx with ⟨⟨z⟩, hz, he⟩; exact ⟨z, ⟨⟨z⟩, hz, rfl⟩, ULift.up.inj he⟩)
        W₀ W₁ hW₀ hW₁ (htr.mp ht₀) (htr.mp ht₁) with ⟨h0N, hiN⟩
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, he⟩ => h0N ⟨y, hy, ULift.up.inj he⟩, by
        rintro _ ⟨y, hy, rfl⟩; rcases hiN y hy with ⟨z, hz, he⟩
        exact ⟨⟨z⟩, ⟨z, hz, rfl⟩, ULift.ext _ _ he⟩⟩
  refine ⟨hcomp, hmc, hpil, ULift.{u} M₀, ULift.{u} N₀, sM, sN, hFM, hFN, hcM, hcN,
    p3_ulift_isModel.{u} M₀ hM₀, p3_ulift_isModel.{u} N₀ hN₀, ι, Wt, hck,
    @conditionCK_implies_topologicalLExtension spineExtLangULift.{u} 1 spineBasisFormulaULift.{u}
      _ _ sM sN hFM hFN hcM hcN ι Wt hck,
    ⟨spineGen (ℚ ⊕ₗ ℚ) (toLex (Sum.inr 0))⟩, ![⟨0⟩],
    by rintro _ ⟨W, hW, rfl⟩; exact ⟨_, htin W hW, rfl⟩, ?_⟩
  rw [hbs]; rintro ⟨y, hy, he⟩; apply htout
  rwa [show ι₀ ∘ ![(0 : M₀)] = ULift.down ∘ (ι ∘ ![⟨(0 : M₀)⟩]) from
    funext fun i => by fin_cases i; rfl, ← ULift.up.inj he]

/-- Universe-polymorphic disproof of the model-complete Pillay topological field monad inclusion
question in every universe `u`. -/
theorem modelComplete_pillay_disproof.{u} :
    ¬ (∀ (L' : FirstOrder.Language.{u, u}) (k : ℕ)
        (T : (FirstOrder.Language.ring.sum L').Theory)
        (φ : (FirstOrder.Language.ring.sum L').BoundedFormula Empty (k + 1)),
        IsPillayTopologicalFieldTheory L' T φ →
        IsModelComplete T →
        ∀ (M N : Type u)
          [(FirstOrder.Language.ring.sum L').Structure M]
          [(FirstOrder.Language.ring.sum L').Structure N]
          (hFM : Field M) (hFN : Field N),
          @IsRingCompatible L' M _ hFM →
          @IsRingCompatible L' N _ hFN →
          T.Model M → T.Model N →
          ∀ (ι : (FirstOrder.Language.ring.sum L').Embedding M N) (Wtilde : Set (Set N)),
            @SatisfiesConditionCK L' k φ M N _ _ hFM hFN ι Wtilde →
            ∀ t : N, (∀ W ∈ Wtilde, t ∈ W) →
              ∀ c : Fin k → M, t ∈ basicSet φ N (ι ∘ c)) := by
  intro H
  rcases spineACVFTheoryULift_complete_counterexample.{u} with
    ⟨_, hmc, hpil, M, N, sM, sN, hFM, hFN, hcM, hcN, hM, hN, ι, Wt, hck, _, t, c, hi, ho⟩
  exact ho (@H _ 1 _ _ hpil hmc M N sM sN hFM hFN hcM hcN hM hN ι Wt hck t hi c)

end

end Mathoverflow224756

/-- Disproof of MathOverflow 224756: in every universe `u`, the complete, satisfiable,
model-complete Pillay topological field theory `spineACVFTheoryULift.{u}` admits an
elementary extension satisfying Condition `C(K)` with nonzero infinitesimals inside every
member of `Wtilde` outside `basicSet phi N (iota o c)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224756.main) := by
  exact Mathoverflow224756.modelComplete_pillay_disproof

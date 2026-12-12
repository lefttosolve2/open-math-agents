import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Field

/-!
# MathOverflow 224756: Infinitesimally small elements in extensions of topological fields

For a first-order language `L = FirstOrder.Language.ring.sum L'` extending the language of rings,
a model-complete topological `L`-theory `T` of fields in the sense of Pillay with definable
zero-neighborhood basis formula `phi`, an extension `iota : L.Embedding M N` of models of `T`,
and a subset `Wtilde` of the definable zero-neighborhood basis of `N` satisfying Condition `C(K)`
of Guzy and Point (Definition 2.3), Nikesh Solanki (`https://mathoverflow.net/questions/224756`)
asks whether every element `t : N` belonging to all `W` in `Wtilde` must belong to
`phi(N, iota o c)` for every parameter tuple `c` in `M`.
-/

namespace OMA.S_mo_224756

universe u

/-- The subset of `M` defined by `phi(x, a)`, where the last bound variable represents `x` and
the first `k` bound variables are instantiated by the parameter tuple `a : Fin k -> M`. -/
def basicSet {L : FirstOrder.Language} {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) (M : Type u) [L.Structure M]
    (a : Fin k → M) : Set M :=
  {x : M | φ.Realize default (Fin.snoc a x)}

/-- The definable zero-neighborhood basis `{phi(M, a) | a : Fin k -> M}` in a structure `M`. -/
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

/-- A first-order theory `T` in `L = FirstOrder.Language.ring.sum L'` is a topological `L`-theory
of fields (in the sense of Pillay and Guzy--Point) with basis formula `phi` if every model `M`
of `T` carries a compatible field structure and a Hausdorff field topology in which all
`L`-functions are continuous and `{phi(M, a) | a : Fin k -> M}` is an open neighborhood basis
of `0`. -/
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

/-- A first-order theory `T` is model-complete if every embedding between models of `T` is an
elementary embedding. -/
def IsModelComplete {L : FirstOrder.Language.{u, u}} (T : L.Theory) : Prop :=
  ∀ (M N : Type u) [L.Structure M] [L.Structure N], T.Model M → T.Model N →
    ∀ (ι : L.Embedding M N) (n : ℕ) (ψ : L.BoundedFormula Empty n) (v : Fin n → M),
      ψ.Realize default (ι ∘ v) ↔ ψ.Realize default v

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

/-- In every extension `iota : M -> N` of models of a model-complete Pillay topological theory `T`
of fields and every subset `Wtilde` of the definable zero-neighborhood basis of `N` satisfying
Condition `C(K)`, every element `t : N` belonging to all `W` in `Wtilde` belongs to
`phi(N, iota o c)` for every parameter tuple `c` in `M`. -/
theorem main :
    ∀ (L' : FirstOrder.Language.{u, u}) (k : ℕ)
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
            ∀ c : Fin k → M, t ∈ basicSet φ N (ι ∘ c) := by
  sorry

end OMA.S_mo_224756

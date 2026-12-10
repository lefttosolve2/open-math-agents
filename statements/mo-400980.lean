import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Skeletal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic

/-!
# The fusion categories with a strict skeleton

Source: https://mathoverflow.net/questions/400980

Complete classification of fusion categories admitting a strict skeleton under both standard
interpretations of the phrase:

1. **Skeletal fusion data (6j-symbol / F-matrix formalism, EGNO Section 4.10 and Remark 4.10.8)**:
   Every skeletal fusion category datum whose F-matrices preserve the unit channel (in particular,
   every strict skeletal fusion datum) is necessarily pointed (hence multiplicity-one, with simple
   objects forming a finite group `G`). Thus there are no non-pointed examples. Among pointed
   skeletal fusion data `(G, ω)`, a datum is gauge-equivalent to a strict one if and only if the
   normalized 3-cocycle `ω` is a 3-coboundary (and the trivial cocycle `ω = 1` gives an explicit
   strict skeletal fusion datum `Vec_G` for every finite group `G`).
2. **Abstract rigid monoidal categories**: In any preadditive rigid monoidal category, if `X` has
   a dual `X*` and the associator `α_{X, X*, X}` sends the unit coevaluation channel into the
   unit summand of `X* ⊗ X` (resp. sends the complement summand of `X ⊗ X*` into the kernel of
   evaluation), then the complementary summand is zero, so `X* ⊗ X ≅ 𝟙` (resp. `X ⊗ X* ≅ 𝟙`).
3. **Literal strict + skeletal full preadditive monoidal categories**: Over every field `k`, the
   rank-1 category `Vec_k` admits an explicit literal strict skeletal rigid preadditive monoidal
   model via matrix Kronecker products, whereas no pointed or integral fusion category of rank at
   least 2 (including `Vec_G` for every finite group `G` with `|G| ≥ 2`, even with trivial
   3-cocycle) admits a literal strict skeletal preadditive monoidal model.
-/

namespace OMA.S_mo_400980

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits

/-! ### Part 1: Fusion rings and skeletal fusion data (6j-symbols / F-matrices) -/

/-- A finite-rank fusion ring with simple basis `I`, unit `one`, dual involution `dual`, and
nonnegative integer structure constants `N i j k` satisfying unit, duality, Frobenius
reciprocity, and associativity axioms. -/
structure FusionRing (I : Type*) [Fintype I] [DecidableEq I] where
  one : I
  dual : I → I
  N : I → I → I → ℕ
  dual_one : dual one = one
  dual_dual : ∀ i, dual (dual i) = i
  N_one_left : ∀ j k, N one j k = if j = k then 1 else 0
  N_one_right : ∀ i k, N i one k = if i = k then 1 else 0
  N_one_out : ∀ i j, N i j one = if j = dual i then 1 else 0
  frob_left : ∀ i j k, N i j k = N (dual i) k j
  frob_right : ∀ i j k, N i j k = N k (dual j) i
  assoc : ∀ i j k l, ∑ m : I, N i j m * N m k l = ∑ n : I, N i n l * N j k n

/-- Multiplicity-one condition: all fusion coefficients `N i j k` are at most `1`. -/
def FusionRing.IsMultiplicityOne {I : Type*} [Fintype I] [DecidableEq I]
    (R : FusionRing I) : Prop :=
  ∀ i j k, R.N i j k ≤ 1

/-- Pointedness: every simple object `i` is invertible (`i ⊗ i* = 1` and `i* ⊗ i = 1`). -/
def FusionRing.IsPointed {I : Type*} [Fintype I] [DecidableEq I] (R : FusionRing I) : Prop :=
  ∀ i, (∀ k, R.N i (R.dual i) k = if k = R.one then 1 else 0) ∧
    (∀ k, R.N (R.dual i) i k = if k = R.one then 1 else 0)

/-- Basis index type of `Hom(d, (a ⊗ b) ⊗ c)` in a skeletal fusion ring `R`. -/
abbrev LeftIdx {I : Type*} [Fintype I] [DecidableEq I]
    (R : FusionRing I) (a b c d : I) : Type _ :=
  Σ m : I, Fin (R.N a b m) × Fin (R.N m c d)

/-- Basis index type of `Hom(d, a ⊗ (b ⊗ c))` in a skeletal fusion ring `R`. -/
abbrev RightIdx {I : Type*} [Fintype I] [DecidableEq I]
    (R : FusionRing I) (a b c d : I) : Type _ :=
  Σ n : I, Fin (R.N a n d) × Fin (R.N b c n)

/-- Skeletal fusion category data over a field `k` for a fusion ring `R`: invertible F-matrices
(6j-symbols) `F a b c d` satisfying the triangle (unit) and pentagon axioms. -/
structure SkeletalFusionData (k : Type*) [Field k] {I : Type*} [Fintype I] [DecidableEq I]
    (R : FusionRing I) where
  F : ∀ a b c d : I, Matrix (RightIdx R a b c d) (LeftIdx R a b c d) k
  Finv : ∀ a b c d : I, Matrix (LeftIdx R a b c d) (RightIdx R a b c d) k
  F_mul_Finv : ∀ a b c d : I, F a b c d * Finv a b c d = 1
  Finv_mul_F : ∀ a b c d : I, Finv a b c d * F a b c d = 1
  triangle_left : ∀ (b c d : I) (u : RightIdx R R.one b c d) (v : LeftIdx R R.one b c d),
    F R.one b c d u v = if u.2.2.val = v.2.2.val then 1 else 0
  triangle_mid : ∀ (a c d : I) (u : RightIdx R a R.one c d) (v : LeftIdx R a R.one c d),
    F a R.one c d u v = if u.2.1.val = v.2.2.val then 1 else 0
  triangle_right : ∀ (a b d : I) (u : RightIdx R a b R.one d) (v : LeftIdx R a b R.one d),
    F a b R.one d u v = if u.2.1.val = v.2.1.val then 1 else 0
  pentagon : ∀ (a b c d e p q r s : I)
      (α : Fin (R.N a b p)) (β : Fin (R.N p c q)) (γ : Fin (R.N q d e))
      (δ : Fin (R.N a r e)) (ε : Fin (R.N b s r)) (ζ : Fin (R.N c d s)),
    ∑ η : Fin (R.N p s e),
        F a b s e ⟨r, δ, ε⟩ ⟨p, α, η⟩ * F p c d e ⟨s, η, ζ⟩ ⟨q, β, γ⟩ =
      ∑ t : I, ∑ θ : Fin (R.N a t q), ∑ ι : Fin (R.N b c t), ∑ κ : Fin (R.N t d r),
        F b c d r ⟨s, ε, ζ⟩ ⟨t, ι, κ⟩ * F a t d e ⟨r, δ, κ⟩ ⟨q, θ, γ⟩ *
          F a b c q ⟨t, θ, ι⟩ ⟨p, α, β⟩

/-- Unit-channel preservation: for every simple object `i`, the F-matrix `F_{i, i*, i}^i` does not
mix the unit channel `m = 1` into any non-unit channel `n ≠ 1`. -/
def SkeletalFusionData.UnitChannelPreserving {k : Type*} [Field k]
    {I : Type*} [Fintype I] [DecidableEq I] {R : FusionRing I}
    (D : SkeletalFusionData k R) : Prop :=
  ∀ (i : I) (u : RightIdx R i (R.dual i) i i) (v : LeftIdx R i (R.dual i) i i),
    v.1 = R.one → u.1 ≠ R.one → D.F i (R.dual i) i i u v = 0

/-- Strictness of skeletal fusion data: unit-channel preserving, and every `1 × 1` F-matrix is
the scalar `1`. -/
def SkeletalFusionData.IsStrictF {k : Type*} [Field k]
    {I : Type*} [Fintype I] [DecidableEq I] {R : FusionRing I}
    (D : SkeletalFusionData k R) : Prop :=
  D.UnitChannelPreserving ∧
    ∀ (a b c d : I) (u : RightIdx R a b c d) (v : LeftIdx R a b c d),
      (∀ u' : RightIdx R a b c d, u' = u) →
      (∀ v' : LeftIdx R a b c d, v' = v) →
      D.F a b c d u v = 1

/-- Gauge equivalence (normalized change of multiplicity-space bases) between two skeletal fusion
data for the same fusion ring `R`. -/
def SkeletalFusionData.GaugeEquiv {k : Type*} [Field k]
    {I : Type*} [Fintype I] [DecidableEq I] {R : FusionRing I}
    (D₁ D₂ : SkeletalFusionData k R) : Prop :=
  ∃ (G Ginv : ∀ i j m : I, Matrix (Fin (R.N i j m)) (Fin (R.N i j m)) k),
    (∀ i j m, G i j m * Ginv i j m = 1) ∧
    (∀ i j m, Ginv i j m * G i j m = 1) ∧
    (∀ j, G R.one j j = 1) ∧
    (∀ i, G i R.one i = 1) ∧
    ∀ (a b c d : I) (u : RightIdx R a b c d) (v : LeftIdx R a b c d),
      ∑ γ' : Fin (R.N a u.1 d), ∑ δ' : Fin (R.N b c u.1),
          G a u.1 d u.2.1 γ' * G b c u.1 u.2.2 δ' * D₁.F a b c d ⟨u.1, γ', δ'⟩ v =
        ∑ α' : Fin (R.N a b v.1), ∑ β' : Fin (R.N v.1 c d),
          D₂.F a b c d u ⟨v.1, α', β'⟩ * G a b v.1 α' v.2.1 * G v.1 c d β' v.2.2

/-- A normalized group 3-cocycle `ω : G × G × G → kˣ`. -/
def IsNormalizedThreeCocycle {G : Type*} [Group G] {k : Type*} [Field k]
    (ω : G → G → G → kˣ) : Prop :=
  (∀ g h, ω 1 g h = 1) ∧
  (∀ g h, ω g 1 h = 1) ∧
  (∀ g h, ω g h 1 = 1) ∧
  ∀ g h l m, ω g h (l * m) * ω (g * h) l m = ω h l m * ω g (h * l) m * ω g h l

/-- A normalized group 3-coboundary `ω = δγ` with normalized 2-cochain `γ : G × G → kˣ`. -/
def IsNormalizedThreeCoboundary {G : Type*} [Group G] {k : Type*} [Field k]
    (ω : G → G → G → kˣ) : Prop :=
  ∃ γ : G → G → kˣ,
    (∀ g, γ 1 g = 1) ∧
    (∀ g, γ g 1 = 1) ∧
    ∀ g h l, ω g h l = γ g h * γ (g * h) l * (γ g (h * l))⁻¹ * (γ h l)⁻¹

/-- The pointed fusion ring associated to a finite group `G`. -/
def groupFusionRing (G : Type*) [Group G] [Fintype G] [DecidableEq G] : FusionRing G where
  one := 1
  dual := fun g => g⁻¹
  N := fun g h l => if g * h = l then 1 else 0
  dual_one := inv_one
  dual_dual := inv_inv
  N_one_left := fun j k => congrArg (fun x => if x = k then 1 else 0) (one_mul j)
  N_one_right := fun i k => congrArg (fun x => if x = k then 1 else 0) (mul_one i)
  N_one_out := fun i j =>
    if h : j = i⁻¹ then
      Eq.trans (if_pos (Eq.trans (congrArg (i * ·) h) (mul_inv_cancel i))) (if_pos h).symm
    else
      Eq.trans (if_neg (fun hm => h (eq_inv_of_mul_eq_one_right hm))) (if_neg h).symm
  frob_left := fun i j k =>
    if h : i * j = k then
      Eq.trans (if_pos h) (if_pos (inv_mul_eq_of_eq_mul h.symm)).symm
    else
      Eq.trans (if_neg h) (if_neg (fun hm => h (eq_mul_of_inv_mul_eq hm).symm)).symm
  frob_right := fun i j k =>
    if h : i * j = k then
      Eq.trans (if_pos h) (if_pos (mul_inv_eq_of_eq_mul h.symm)).symm
    else
      Eq.trans (if_neg h) (if_neg (fun hm => h (eq_mul_of_mul_inv_eq hm).symm)).symm
  assoc := fun i j k l =>
    Eq.trans
      (Finset.sum_eq_single (i * j)
        (fun _m _ hm => Eq.trans (congrArg (· * _) (if_neg (Ne.symm hm))) (Nat.zero_mul _))
        (fun h => False.elim (h (Finset.mem_univ _))))
      (Eq.trans
        (Eq.trans (congrArg (· * _) (if_pos rfl)) (Nat.one_mul _))
        (Eq.trans
          (congrArg (fun x => if x = l then 1 else 0) (mul_assoc i j k))
          (Eq.trans
            (Eq.trans (Nat.mul_one _).symm
              (congrArg (fun x => (if i * (j * k) = l then 1 else 0) * x) (if_pos rfl).symm))
            (Finset.sum_eq_single (j * k)
              (fun n _ hn =>
                Eq.trans
                  (congrArg (fun x => (if i * n = l then 1 else 0) * x) (if_neg (Ne.symm hn)))
                  (Nat.mul_zero (if i * n = l then 1 else 0)))
              (fun h => False.elim (h (Finset.mem_univ _)))).symm)))

/-- A pointed skeletal fusion datum `D` for `groupFusionRing G` realizes a 3-cocycle `ω` if its
scalar F-matrix entries on `(g, h, l; g * h * l)` equal `(ω g h l : k)`. -/
def RealizesCocycle {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Type*} [Field k] (D : SkeletalFusionData k (groupFusionRing G))
    (ω : G → G → G → kˣ) : Prop :=
  ∀ (g h l : G) (u : RightIdx (groupFusionRing G) g h l (g * h * l))
    (v : LeftIdx (groupFusionRing G) g h l (g * h * l)),
    D.F g h l (g * h * l) u v = (ω g h l : k)

/-! ### Part 2: Literal strict monoidal categories and regular-object obstructions -/

/-- A monoidal category is strictly monoidal when tensor product is strictly associative and
unital on objects and all structural isomorphisms (`α_`, `λ_`, `ρ_`) are `eqToHom`. -/
structure StrictMonoidal (C : Type*) [Category C] [MonoidalCategory C] : Prop where
  tensorObj_assoc : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)
  one_tensorObj : ∀ X : C, 𝟙_ C ⊗ X = X
  tensorObj_one : ∀ X : C, X ⊗ 𝟙_ C = X
  associator_eq : ∀ X Y Z : C, (α_ X Y Z).hom = eqToHom (tensorObj_assoc X Y Z)
  leftUnitor_eq : ∀ X : C, (λ_ X).hom = eqToHom (one_tensorObj X)
  rightUnitor_eq : ∀ X : C, (ρ_ X).hom = eqToHom (tensorObj_one X)

/-- A finite-multiplicity direct-sum splitting of an object `A` into `n` copies of `S`: morphisms
`ι : Fin n → (S ⟶ A)` and `π : Fin n → (A ⟶ S)` with `∑ i, π i ≫ ι i = 𝟙 A`. -/
def IsMultipleOf {C : Type*} [Category C] [Preadditive C] (A S : C) : Prop :=
  ∃ (n : ℕ) (ι : Fin n → (S ⟶ A)) (π : Fin n → (A ⟶ S)), ∑ i, π i ≫ ι i = 𝟙 A

/-- A rank-at-least-2 integral regular object inside a preadditive monoidal category `C`:
an object `A` that is a finite multiple of `𝟙_ C`, a nonzero object `σ` orthogonal to `𝟙_ C`,
and an object `R` containing both `𝟙_ C` and `σ` as direct summands (with an idempotent `e1`
factoring through copies of `𝟙_ C` and an idempotent `eh` factoring through copies of `σ`),
satisfying `R ⊗ R ≅ A ⊗ R` and `R ⊗ A ≅ A ⊗ R` (as holds in `Vec_G` for every finite group `G`
with `|G| ≥ 2`, and in every integral fusion category of rank `≥ 2`). -/
structure HasRankAtLeastTwoRegularObject (C : Type*) [Category C] [Preadditive C]
    [MonoidalCategory C] where
  A : C
  R : C
  σ : C
  A_mult : IsMultipleOf A (𝟙_ C)
  σ_nonzero : 𝟙 σ ≠ 0
  hom_σ_one_zero : ∀ f : σ ⟶ 𝟙_ C, f = 0
  e1 : R ⟶ R
  eh : R ⟶ R
  e1_idem : e1 ≫ e1 = e1
  ι1 : 𝟙_ C ⟶ R
  π1 : R ⟶ 𝟙_ C
  ι1_π1 : ι1 ≫ π1 = 𝟙 (𝟙_ C)
  ι1_e1 : ι1 ≫ e1 = ι1
  e1_π1 : e1 ≫ π1 = π1
  e1_factors : ∃ (m : ℕ) (a : Fin m → (R ⟶ 𝟙_ C)) (b : Fin m → (𝟙_ C ⟶ R)),
    e1 = ∑ j, a j ≫ b j
  ιh : σ ⟶ R
  πh : R ⟶ σ
  ιh_πh : ιh ≫ πh = 𝟙 σ
  ιh_eh : ιh ≫ eh = ιh
  eh_πh : eh ≫ πh = πh
  eh_factors : ∃ (m : ℕ) (a : Fin m → (R ⟶ σ)) (b : Fin m → (σ ⟶ R)),
    eh = ∑ j, a j ≫ b j
  RR_iso : Nonempty (R ⊗ R ≅ A ⊗ R)
  RA_iso : Nonempty (R ⊗ A ≅ A ⊗ R)

/-- Main theorem resolving MO 400980 completely under both interpretations of strict skeleton:

1. **No non-pointed examples (F-matrix / EGNO Section 4.10)**: Every `SkeletalFusionData k R`
   whose F-matrices preserve the unit channel (in particular, every strict skeletal fusion datum)
   is pointed, has multiplicity one, and arises from a finite group structure on `I`.
2. **Exact pointed classification (`Vec_G^ω`)**: For every finite group `G` and normalized
   3-cocycle `ω`, there exists a `SkeletalFusionData k (groupFusionRing G)` realizing `ω`, and any
   such datum is gauge-equivalent to a strict one (`IsStrictF`) if and only if `ω` is a normalized
   3-coboundary. In particular, `ω = 1` yields a strict skeletal fusion datum for every finite
   group `G`.
3. **Categorical rigidity obstruction**: In any `MonoidalPreadditive` category `C`, if `X` and `X*`
   form an `ExactPairing`, then whenever `X* ⊗ X` splits off a complement `W` orthogonal to the
   unit channel of `α_{X, X*, X}`, we have `IsZero W`; symmetrically, if `X ⊗ X*` splits off a
   complement `W'` mapped by `α_{X, X*, X}` into `ker(X ◁ ε_{X, X*})`, then `IsZero W'`.
4. **Literal strict + skeletal full preadditive monoidal categories**: Over every field `k`, there
   exists a literal `StrictMonoidal` and `Skeletal` `MonoidalPreadditive` rigid category with
   nontrivial `End(𝟙)` (rank-1 `Vec_k`), whereas no literal `StrictMonoidal` and `Skeletal`
   `MonoidalPreadditive` category can satisfy `HasRankAtLeastTwoRegularObject` (ruling out every
   pointed or integral fusion category of rank `≥ 2`, including `Vec_G` for `|G| ≥ 2`). -/
theorem main :
    (∀ (k : Type) [Field k] (I : Type) [Fintype I] [DecidableEq I]
      (R : FusionRing I) (D : SkeletalFusionData k R),
      D.UnitChannelPreserving →
      R.IsPointed ∧ R.IsMultiplicityOne ∧
        ∃ _ : Group I, (1 : I) = R.one ∧ (∀ i : I, i⁻¹ = R.dual i) ∧
          ∀ i j l : I, R.N i j l = if i * j = l then 1 else 0) ∧
    (∀ (k : Type) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (ω : G → G → G → kˣ),
      IsNormalizedThreeCocycle ω →
      ∃ D : SkeletalFusionData k (groupFusionRing G),
        RealizesCocycle D ω ∧
        ((∃ D' : SkeletalFusionData k (groupFusionRing G), D'.IsStrictF ∧ D.GaugeEquiv D') ↔
          IsNormalizedThreeCoboundary ω)) ∧
    (∀ (C : Type) [Category.{0} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
      (X Y W W' : C) [ExactPairing X Y],
      (∀ (ι : 𝟙_ C ⟶ Y ⊗ X) (p : Y ⊗ X ⟶ W) (ιW : W ⟶ Y ⊗ X) (u : 𝟙_ C ⊗ X ⟶ X ⊗ 𝟙_ C),
        ι ≫ p = 0 → ιW ≫ p = 𝟙 W →
        (η_ X Y ▷ X) ≫ (α_ X Y X).hom = u ≫ (X ◁ ι) →
        IsZero W) ∧
      (∀ (pW' : X ⊗ Y ⟶ W') (ιW' : W' ⟶ X ⊗ Y),
        ιW' ≫ pW' = 𝟙 W' →
        (ιW' ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) = 0 →
        IsZero W')) ∧
    (∀ (k : Type) [Field k],
      ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C) (_ : MonoidalCategory C)
        (_ : MonoidalPreadditive C),
        Skeletal C ∧ StrictMonoidal C ∧ Nontrivial (𝟙_ C ⟶ 𝟙_ C) ∧
          ∀ X : C, Nonempty (ExactPairing X X)) ∧
    (∀ (C : Type) [Category.{0} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C],
      Skeletal C → StrictMonoidal C → ¬ Nonempty (HasRankAtLeastTwoRegularObject C)) := by
  sorry

end OMA.S_mo_400980

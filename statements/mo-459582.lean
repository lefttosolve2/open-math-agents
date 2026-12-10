import Mathlib

/-!
# Epis, monos, isos, and short exact sequences in the Freyd envelope of a triangulated category

Source: https://mathoverflow.net/questions/459582

Let `T` be a triangulated category. In Freyd's balanced "image" presentation of the Freyd envelope
`A = mod(T)`, an object is a morphism `α : A' ⟶ A` in `T` (representing `im(y(α))`), a morphism
`(A' →[α] A) ⟶ (B' →[β] B)` is an equivalence class of commutative squares `(u, v)` with
`u ≫ β = α ≫ v` modulo equality of the diagonal composite `d = α ≫ v = u ≫ β : A' ⟶ B`, and the
embedding `T ⥤ A` sends `X` to `𝟙 X : X ⟶ X`.

This file states:
1. The exact diagonal/square representation of `Freyd T`, its abelian structure (zero object,
   finite products, kernels, cokernels, normal monos, normal epis), the fact that
   `emb T : T ⥤ Freyd T` is fully faithful, additive, homological, and lands in projective and
   injective objects, and its universal property for homological functors into abelian categories
   (unique extension up to unique natural isomorphism to an exact additive functor).
2. Necessary and sufficient tests directly in `T` for a morphism `f` (represented by a commutative
   square with diagonal `d = diag f`) to be a monomorphism, epimorphism, or isomorphism:
   - `Mono f` iff `∃ w : B ⟶ A, d ≫ w = α`, iff `k ≫ α = 0` for every distinguished triangle
     `K →[k] A' →[d] B → K⟦1⟧`, iff `f` factors as an iso followed by a Freyd identity-right
     square `(u, 𝟙 B) : (A' →[d] B) ⟶ (B' →[β] B)`.
   - `Epi f` iff `∃ s : B' ⟶ A', s ≫ d = β`, iff `β ≫ c = 0` for every distinguished triangle
     `A' →[d] B →[c] Q → A'⟦1⟧`, iff `f` factors as a Freyd identity-left square
     `(𝟙 A', v) : (A' →[α] A) ⟶ (A' →[d] B)` followed by an iso.
   - `IsIso f` iff both diagonal factorizations hold, iff there is an inverse square `(s, w)`.
3. Necessary and sufficient tests in `T` for a short complex `S : ShortComplex (Freyd T)` to be
   short exact: pointwise weak exactness, the weak-kernel triangle condition, the weak-cokernel
   triangle condition, and isomorphism (fixing the middle object) to a canonical short exact
   sequence arising from a distinguished triangle `A' →[d₁] B →[c] Q → A'⟦1⟧`.
4. Explicit classification and splitting criterion for extensions of `C` by `A` in `Freyd T` via
   upper-triangular biproduct morphisms induced by commutative squares `(u, v) : (K →[k] C') ⟶ A`,
   where `K →[k] C' →[γ] C → K⟦1⟧` is a distinguished triangle.
-/

namespace OMA.S_mo_459582

open CategoryTheory Limits Preadditive Pretriangulated

universe u v uB vB

/-- Objects of Freyd's image presentation of the Freyd envelope of `T`: arrows `dom ⟶ cod`. -/
structure Freyd (T : Type u) [Category.{v} T] : Type (max u v) where
  dom : T
  cod : T
  mor : dom ⟶ cod

/-- A morphism `d : F.dom ⟶ G.cod` is the diagonal of some commutative square from `F` to `G`. -/
def HasDiag {T : Type u} [Category.{v} T] {F G : Freyd T} (d : F.dom ⟶ G.cod) : Prop :=
  (∃ v : F.cod ⟶ G.cod, F.mor ≫ v = d) ∧ (∃ u : F.dom ⟶ G.dom, u ≫ G.mor = d)

/-- Morphisms in `Freyd T`: commutative squares quotiented by equality of their diagonal map. -/
structure FreydHom {T : Type u} [Category.{v} T] (F G : Freyd T) : Type v where
  val : F.dom ⟶ G.cod
  hasDiag : HasDiag val

/-- Extensionality helper for `FreydHom`. -/
def freydHomExt {T : Type u} [Category.{v} T] {F G : Freyd T}
    {f g : FreydHom F G} (h : f.val = g.val) : f = g :=
  match f, g, h with
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Right composition along a `FreydHom` depends only on `G.mor ≫ v`. -/
def freydCompRightEq {T : Type u} [Category.{v} T] {F G H : Freyd T}
    (f : FreydHom F G) {v₁ v₂ : G.cod ⟶ H.cod} (hv : G.mor ≫ v₁ = G.mor ≫ v₂) :
    f.val ≫ v₁ = f.val ≫ v₂ :=
  let u := f.hasDiag.2.choose
  let hu := f.hasDiag.2.choose_spec
  (congrArg (· ≫ v₁) hu.symm).trans
    ((Category.assoc u G.mor v₁).trans
      ((congrArg (u ≫ ·) hv).trans
        ((Category.assoc u G.mor v₂).symm.trans (congrArg (· ≫ v₂) hu))))

/-- Identity morphism in `Freyd T`. -/
def freydId {T : Type u} [Category.{v} T] (F : Freyd T) : FreydHom F F :=
  ⟨F.mor, ⟨𝟙 F.cod, Category.comp_id F.mor⟩, ⟨𝟙 F.dom, Category.id_comp F.mor⟩⟩

/-- Composition in `Freyd T`. -/
noncomputable def freydComp {T : Type u} [Category.{v} T] {F G H : Freyd T}
    (f : FreydHom F G) (g : FreydHom G H) : FreydHom F H :=
  ⟨f.val ≫ g.hasDiag.1.choose,
    ⟨⟨f.hasDiag.1.choose ≫ g.hasDiag.1.choose,
        (Category.assoc F.mor _ _).symm.trans
          (congrArg (· ≫ g.hasDiag.1.choose) f.hasDiag.1.choose_spec)⟩,
     ⟨f.hasDiag.2.choose ≫ g.hasDiag.2.choose,
        (Category.assoc _ _ H.mor).trans
          ((congrArg (f.hasDiag.2.choose ≫ ·)
              (g.hasDiag.2.choose_spec.trans g.hasDiag.1.choose_spec.symm)).trans
            ((Category.assoc _ G.mor _).symm.trans
              (congrArg (· ≫ g.hasDiag.1.choose) f.hasDiag.2.choose_spec)))⟩⟩⟩

noncomputable instance instCategoryFreyd (T : Type u) [Category.{v} T] :
    Category.{v} (Freyd T) where
  Hom F G := FreydHom F G
  id F := freydId F
  comp f g := freydComp f g
  id_comp f := freydHomExt f.hasDiag.1.choose_spec
  comp_id {F G} f :=
    freydHomExt
      ((freydCompRightEq f
          ((freydId G).hasDiag.1.choose_spec.trans (Category.comp_id G.mor).symm)).trans
        (Category.comp_id f.val))
  assoc {F G H K} f g h :=
    freydHomExt
      ((Category.assoc f.val g.hasDiag.1.choose h.hasDiag.1.choose).trans
        (freydCompRightEq f
          ((Category.assoc G.mor g.hasDiag.1.choose h.hasDiag.1.choose).symm.trans
            ((congrArg (· ≫ h.hasDiag.1.choose) g.hasDiag.1.choose_spec).trans
              (freydComp g h).hasDiag.1.choose_spec.symm))))

/-- Extract the underlying diagonal morphism in `T`. -/
def diag {T : Type u} [Category.{v} T] {F G : Freyd T} (f : F ⟶ G) : F.dom ⟶ G.cod :=
  FreydHom.val f

/-- Construct a morphism in `Freyd T` from a commutative square `u ≫ G.mor = F.mor ≫ v`. -/
def ofCommSq {T : Type u} [Category.{v} T] {F G : Freyd T}
    (u : F.dom ⟶ G.dom) (v : F.cod ⟶ G.cod) (h : u ≫ G.mor = F.mor ≫ v) : F ⟶ G :=
  FreydHom.mk (F.mor ≫ v) ⟨⟨v, rfl⟩, ⟨u, h⟩⟩

/-- Composition in `Freyd T` agrees with `diag f ≫ v` for any right side `v` of `g`. -/
def freydCompEq {T : Type u} [Category.{v} T] {F G H : Freyd T}
    (f : F ⟶ G) (g : G ⟶ H) {v : G.cod ⟶ H.cod} (hv : G.mor ≫ v = diag g) :
    diag (f ≫ g) = diag f ≫ v :=
  freydCompRightEq f ((FreydHom.hasDiag g).1.choose_spec.trans hv.symm)

/-- Zero morphism in `Freyd T`. -/
def freydZero {T : Type u} [Category.{v} T] [Preadditive T] (F G : Freyd T) : FreydHom F G :=
  ⟨0, ⟨0, comp_zero⟩, ⟨0, zero_comp⟩⟩

/-- Addition of morphisms in `Freyd T`. -/
def freydAdd {T : Type u} [Category.{v} T] [Preadditive T] {F G : Freyd T}
    (f g : FreydHom F G) : FreydHom F G :=
  ⟨f.val + g.val,
    ⟨⟨f.hasDiag.1.choose + g.hasDiag.1.choose,
        (Preadditive.comp_add _ _ _ F.mor _ _).trans
          (congrArg₂ (· + ·) f.hasDiag.1.choose_spec g.hasDiag.1.choose_spec)⟩,
     ⟨f.hasDiag.2.choose + g.hasDiag.2.choose,
        (Preadditive.add_comp _ _ _ _ _ G.mor).trans
          (congrArg₂ (· + ·) f.hasDiag.2.choose_spec g.hasDiag.2.choose_spec)⟩⟩⟩

/-- Negation of a morphism in `Freyd T`. -/
def freydNeg {T : Type u} [Category.{v} T] [Preadditive T] {F G : Freyd T}
    (f : FreydHom F G) : FreydHom F G :=
  ⟨-f.val,
    ⟨⟨-f.hasDiag.1.choose,
        (Preadditive.comp_neg F.mor _).trans (congrArg (-·) f.hasDiag.1.choose_spec)⟩,
     ⟨-f.hasDiag.2.choose,
        (Preadditive.neg_comp _ G.mor).trans (congrArg (-·) f.hasDiag.2.choose_spec)⟩⟩⟩

/-- Natural scalar multiplication of a morphism in `Freyd T`. -/
def freydNsmul {T : Type u} [Category.{v} T] [Preadditive T] {F G : Freyd T}
    (n : ℕ) (f : FreydHom F G) : FreydHom F G :=
  ⟨n • f.val,
    ⟨⟨n • f.hasDiag.1.choose,
        (comp_nsmul F.mor _ n).trans (congrArg (n • ·) f.hasDiag.1.choose_spec)⟩,
     ⟨n • f.hasDiag.2.choose,
        (nsmul_comp _ G.mor n).trans (congrArg (n • ·) f.hasDiag.2.choose_spec)⟩⟩⟩

/-- Integer scalar multiplication of a morphism in `Freyd T`. -/
def freydZsmul {T : Type u} [Category.{v} T] [Preadditive T] {F G : Freyd T}
    (n : ℤ) (f : FreydHom F G) : FreydHom F G :=
  ⟨n • f.val,
    ⟨⟨n • f.hasDiag.1.choose,
        (comp_zsmul F.mor _ n).trans (congrArg (n • ·) f.hasDiag.1.choose_spec)⟩,
     ⟨n • f.hasDiag.2.choose,
        (zsmul_comp _ G.mor n).trans (congrArg (n • ·) f.hasDiag.2.choose_spec)⟩⟩⟩

/-- Subtraction of morphisms in `Freyd T`. -/
def freydSub {T : Type u} [Category.{v} T] [Preadditive T] {F G : Freyd T}
    (f g : FreydHom F G) : FreydHom F G :=
  ⟨f.val - g.val, (sub_eq_add_neg f.val g.val).symm ▸ (freydAdd f (freydNeg g)).hasDiag⟩

/-- Additive group structure on `FreydHom F G`. -/
def freydAddCommGroup {T : Type u} [Category.{v} T] [Preadditive T]
    (F G : Freyd T) : AddCommGroup (FreydHom F G) where
  zero := freydZero F G
  add := freydAdd
  neg := freydNeg
  sub := freydSub
  nsmul := freydNsmul
  zsmul := freydZsmul
  add_assoc f g h := freydHomExt (add_assoc f.val g.val h.val)
  zero_add f := freydHomExt (zero_add f.val)
  add_zero f := freydHomExt (add_zero f.val)
  nsmul_zero f := freydHomExt (zero_nsmul f.val)
  nsmul_succ n f := freydHomExt (succ_nsmul f.val n)
  zsmul_zero' f := freydHomExt (zero_zsmul f.val)
  zsmul_succ' n f := freydHomExt (SubNegMonoid.zsmul_succ' n f.val)
  zsmul_neg' n f := freydHomExt (SubNegMonoid.zsmul_neg' n f.val)
  sub_eq_add_neg f g := freydHomExt (sub_eq_add_neg f.val g.val)
  neg_add_cancel f := freydHomExt (neg_add_cancel f.val)
  add_comm f g := freydHomExt (add_comm f.val g.val)

instance instPreadditiveFreyd (T : Type u) [Category.{v} T] [Preadditive T] :
    Preadditive (Freyd T) where
  homGroup F G := freydAddCommGroup F G
  add_comp _ _ _ f f' g :=
    freydHomExt (Preadditive.add_comp _ _ _ f.val f'.val g.hasDiag.1.choose)
  comp_add {_ G H} f g g' :=
    let g1 : FreydHom G H := g
    let g2 : FreydHom G H := g'
    freydHomExt
      ((freydCompRightEq f
          ((freydAdd g1 g2).hasDiag.1.choose_spec.trans
            ((congrArg₂ (· + ·) g1.hasDiag.1.choose_spec.symm g2.hasDiag.1.choose_spec.symm).trans
              (Preadditive.comp_add _ _ _ G.mor _ _).symm))).trans
        (Preadditive.comp_add _ _ _ f.val g1.hasDiag.1.choose g2.hasDiag.1.choose))

/-- Freyd's embedding `T ⥤ Freyd T`, sending `X` to `𝟙 X : X ⟶ X`. -/
def emb (T : Type u) [Category.{v} T] [Preadditive T] : T ⥤ Freyd T where
  obj X := ⟨X, X, 𝟙 X⟩
  map f := FreydHom.mk f ⟨⟨f, Category.id_comp f⟩, ⟨f, Category.comp_id f⟩⟩
  map_id _ := freydHomExt rfl
  map_comp {X Y Z} f g :=
    freydHomExt
      (freydCompEq
        (FreydHom.mk f ⟨⟨f, Category.id_comp f⟩, ⟨f, Category.comp_id f⟩⟩ :
          Freyd.mk X X (𝟙 X) ⟶ Freyd.mk Y Y (𝟙 Y))
        (FreydHom.mk g ⟨⟨g, Category.id_comp g⟩, ⟨g, Category.comp_id g⟩⟩ :
          Freyd.mk Y Y (𝟙 Y) ⟶ Freyd.mk Z Z (𝟙 Z))
        (Category.id_comp g)).symm

instance instAdditiveEmb (T : Type u) [Category.{v} T] [Preadditive T] :
    (emb T).Additive where
  map_add := freydHomExt rfl

/-- Diagonal criterion for monomorphisms in `Freyd T`. -/
def DiagMono {T : Type u} [Category.{v} T] {F G : Freyd T} (f : F ⟶ G) : Prop :=
  ∃ w : G.cod ⟶ F.cod, diag f ≫ w = F.mor

/-- Diagonal criterion for epimorphisms in `Freyd T`. -/
def DiagEpi {T : Type u} [Category.{v} T] {F G : Freyd T} (f : F ⟶ G) : Prop :=
  ∃ s : G.dom ⟶ F.dom, s ≫ diag f = G.mor

/-- Diagonal criterion for isomorphisms in `Freyd T`. -/
def DiagIso {T : Type u} [Category.{v} T] {F G : Freyd T} (f : F ⟶ G) : Prop :=
  DiagMono f ∧ DiagEpi f

/-- Factorization as an isomorphism followed by a Freyd identity-right square `(u, 𝟙 G.cod)`. -/
def IsFreydIdRightFactor {T : Type u} [Category.{v} T] {F G : Freyd T} (f : F ⟶ G) : Prop :=
  ∃ (u : F.dom ⟶ G.dom) (hu : u ≫ G.mor = diag f)
    (e : F ≅ ⟨F.dom, G.cod, diag f⟩),
    f = e.hom ≫ ofCommSq (F := ⟨F.dom, G.cod, diag f⟩) (G := G) u (𝟙 G.cod)
      (hu.trans (Category.comp_id (diag f)).symm)

/-- Factorization as a Freyd identity-left square `(𝟙 F.dom, v)` followed by an isomorphism. -/
def IsFreydIdLeftFactor {T : Type u} [Category.{v} T] {F G : Freyd T} (f : F ⟶ G) : Prop :=
  ∃ (v : F.cod ⟶ G.cod) (hv : F.mor ≫ v = diag f)
    (e : ⟨F.dom, G.cod, diag f⟩ ≅ G),
    f = ofCommSq (F := F) (G := ⟨F.dom, G.cod, diag f⟩) (𝟙 F.dom) v
      ((Category.id_comp (diag f)).trans hv.symm) ≫ e.hom

/-- Pointwise weak-exactness test for a short complex in `Freyd T`. -/
def DiagShortExact {T : Type u} [Category.{v} T] [Preadditive T]
    (S : ShortComplex (Freyd T)) : Prop :=
  S.f ≫ S.g = 0 ∧ DiagMono S.f ∧ DiagEpi S.g ∧
  ∀ (X : T) (y : X ⟶ S.X₂.dom), y ≫ diag S.g = 0 →
    ∃ x : X ⟶ S.X₁.dom, x ≫ diag S.f = y ≫ S.X₂.mor

/-- Weak-kernel triangle test for a short complex in `Freyd T`. -/
def TriKernelShortExact {T : Type u} [Category.{v} T] [Preadditive T]
    [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] (S : ShortComplex (Freyd T)) : Prop :=
  S.f ≫ S.g = 0 ∧ DiagMono S.f ∧ DiagEpi S.g ∧
  ∀ (K : T) (k : K ⟶ S.X₂.dom) (h : S.X₃.cod ⟶ K⟦(1 : ℤ)⟧),
    Triangle.mk k (diag S.g) h ∈ distTriang T →
    ∃ r : K ⟶ S.X₁.dom, r ≫ diag S.f = k ≫ S.X₂.mor

/-- Weak-cokernel triangle test for a short complex in `Freyd T`. -/
def TriCokernelShortExact {T : Type u} [Category.{v} T] [Preadditive T]
    [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] (S : ShortComplex (Freyd T)) : Prop :=
  S.f ≫ S.g = 0 ∧ DiagMono S.f ∧ DiagEpi S.g ∧
  ∀ (Q : T) (c : S.X₂.cod ⟶ Q) (h : Q ⟶ S.X₁.dom⟦(1 : ℤ)⟧),
    Triangle.mk (diag S.f) c h ∈ distTriang T →
    ∃ r' : S.X₃.cod ⟶ Q, diag S.g ≫ r' = S.X₂.mor ≫ c

/-- Canonical distinguished-triangle form of a short exact sequence in `Freyd T`. -/
def CanonicalTriShortExact {T : Type u} [Category.{v} T] [Preadditive T]
    [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] (S : ShortComplex (Freyd T)) : Prop :=
  ∃ (Q : T) (c : S.X₂.cod ⟶ Q) (h : Q ⟶ S.X₁.dom⟦(1 : ℤ)⟧),
    Triangle.mk (diag S.f) c h ∈ distTriang T ∧
    ∃ (u₁ : S.X₁.dom ⟶ S.X₂.dom) (hu₁ : u₁ ≫ S.X₂.mor = diag S.f)
      (e₁ : S.X₁ ≅ ⟨S.X₁.dom, S.X₂.cod, diag S.f⟩)
      (e₃ : ⟨S.X₂.dom, Q, S.X₂.mor ≫ c⟩ ≅ S.X₃),
      S.f = e₁.hom ≫ ofCommSq (F := ⟨S.X₁.dom, S.X₂.cod, diag S.f⟩) (G := S.X₂) u₁ (𝟙 S.X₂.cod)
        (hu₁.trans (Category.comp_id (diag S.f)).symm) ∧
      S.g = ofCommSq (F := S.X₂) (G := ⟨S.X₂.dom, Q, S.X₂.mor ≫ c⟩) (𝟙 S.X₂.dom) c
        (Category.id_comp (S.X₂.mor ≫ c)) ≫ e₃.hom

/-- Middle object of the upper-triangular extension of `C` by `A` induced by `v : C.dom ⟶ A.cod`. -/
noncomputable def extObj {T : Type u} [Category.{v} T] [Preadditive T]
    [HasBinaryBiproducts T] (A C : Freyd T) (v : C.dom ⟶ A.cod) : Freyd T :=
  ⟨A.dom ⊞ C.dom, A.cod ⊞ C.cod,
    biprod.desc (A.mor ≫ biprod.inl) (biprod.lift v C.mor)⟩

/-- Inclusion `A ⟶ extObj A C v`. -/
noncomputable def extInl {T : Type u} [Category.{v} T] [Preadditive T]
    [HasBinaryBiproducts T] (A C : Freyd T) (v : C.dom ⟶ A.cod) :
    A ⟶ extObj A C v :=
  ofCommSq biprod.inl biprod.inl (biprod.inl_desc (A.mor ≫ biprod.inl) (biprod.lift v C.mor))

/-- Projection `extObj A C v ⟶ C`. -/
noncomputable def extSnd {T : Type u} [Category.{v} T] [Preadditive T]
    [HasBinaryBiproducts T] (A C : Freyd T) (v : C.dom ⟶ A.cod) :
    extObj A C v ⟶ C :=
  ofCommSq biprod.snd biprod.snd
    (biprod.hom_ext' _ _
      (((Category.assoc biprod.inl biprod.snd C.mor).symm.trans
          (congrArg (· ≫ C.mor) (biprod.inl_snd : biprod.inl ≫ biprod.snd = 0))).trans
        (zero_comp.trans
          (((congrArg (A.mor ≫ ·) (biprod.inl_snd : biprod.inl ≫ biprod.snd = 0)).trans
              comp_zero).symm.trans
            ((Category.assoc A.mor biprod.inl biprod.snd).symm.trans
              ((congrArg (· ≫ biprod.snd)
                  (biprod.inl_desc (A.mor ≫ biprod.inl) (biprod.lift v C.mor)).symm).trans
                (Category.assoc biprod.inl _ biprod.snd))))))
      (((Category.assoc biprod.inr biprod.snd C.mor).symm.trans
          (congrArg (· ≫ C.mor) (biprod.inr_snd : biprod.inr ≫ biprod.snd = 𝟙 C.dom))).trans
        ((Category.id_comp C.mor).trans
          ((biprod.lift_snd v C.mor).symm.trans
            ((congrArg (· ≫ biprod.snd)
                (biprod.inr_desc (A.mor ≫ biprod.inl) (biprod.lift v C.mor)).symm).trans
              (Category.assoc biprod.inr _ biprod.snd))))))

/-- Short complex `0 → A → extObj A C v → C → 0`. -/
noncomputable def extSC {T : Type u} [Category.{v} T] [Preadditive T]
    [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    [Pretriangulated T] (A C : Freyd T) (v : C.dom ⟶ A.cod) :
    ShortComplex (Freyd T) :=
  ShortComplex.mk (extInl A C v) (extSnd A C v)
    (freydHomExt
      ((freydCompEq (extInl A C v) (extSnd A C v)
          (rfl : (extObj A C v).mor ≫ biprod.snd = diag (extSnd A C v))).trans
        ((Category.assoc A.mor biprod.inl biprod.snd).trans
          ((congrArg (A.mor ≫ ·) (biprod.inl_snd : biprod.inl ≫ biprod.snd = 0)).trans
            comp_zero))))

/-- Main theorem characterizing the Freyd envelope `Freyd T` of any triangulated category `T`,
its abelian structure, universal property, monomorphisms, epimorphisms, isomorphisms, short exact
sequences, and extensions (with splitting criterion). -/
theorem main :
    ∀ {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
      [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
      [Pretriangulated T] [IsTriangulated T],
      -- 1. Equivalence of commutative squares with equal diagonal
      (∀ {F G : Freyd T} (u₁ u₂ : F.dom ⟶ G.dom) (v₁ v₂ : F.cod ⟶ G.cod)
          (h₁ : u₁ ≫ G.mor = F.mor ≫ v₁) (h₂ : u₂ ≫ G.mor = F.mor ≫ v₂),
          ofCommSq u₁ v₁ h₁ = ofCommSq u₂ v₂ h₂ ↔ F.mor ≫ v₁ = F.mor ≫ v₂) ∧
      -- 2. Abelian structure on Freyd T (on instPreadditiveFreyd T)
      HasZeroObject (Freyd T) ∧
      HasFiniteProducts (Freyd T) ∧
      HasKernels (Freyd T) ∧
      HasCokernels (Freyd T) ∧
      IsNormalMonoCategory (Freyd T) ∧
      IsNormalEpiCategory (Freyd T) ∧
      -- 3. Properties of the embedding T ⥤ Freyd T
      (emb T).Full ∧ (emb T).Faithful ∧ (emb T).Additive ∧
      (∀ (T' : Triangle T) (hT' : T' ∈ distTriang T),
        ((shortComplexOfDistTriangle T' hT').map (emb T)).Exact) ∧
      (∀ X : T, Projective ((emb T).obj X) ∧ Injective ((emb T).obj X)) ∧
      -- 4. Universal property for homological functors into abelian categories
      (∀ {B : Type uB} [Category.{vB} B] [Abelian B] (H : T ⥤ B)
          [H.Additive] [H.IsHomological],
          ∃ (G : Freyd T ⥤ B) (_ : G.Additive)
            (_ : PreservesFiniteLimits G) (_ : PreservesFiniteColimits G)
            (e₀ : emb T ⋙ G ≅ H),
            ∀ (G' : Freyd T ⥤ B) [G'.Additive]
              [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
              (e : emb T ⋙ G' ≅ H),
              ∃! η : G' ≅ G,
                ∀ X : T, η.hom.app ((emb T).obj X) ≫ e₀.hom.app X = e.hom.app X) ∧
      -- 5. Characterizations of monomorphisms
      (∀ {F G : Freyd T} (f : F ⟶ G), Mono f ↔ DiagMono f) ∧
      (∀ {F G : Freyd T} (f : F ⟶ G),
          Mono f ↔ ∀ (K : T) (k : K ⟶ F.dom) (h : G.cod ⟶ K⟦(1 : ℤ)⟧),
            Triangle.mk k (diag f) h ∈ distTriang T → k ≫ F.mor = 0) ∧
      (∀ {F G : Freyd T} (f : F ⟶ G), Mono f ↔ IsFreydIdRightFactor f) ∧
      -- 6. Characterizations of epimorphisms
      (∀ {F G : Freyd T} (f : F ⟶ G), Epi f ↔ DiagEpi f) ∧
      (∀ {F G : Freyd T} (f : F ⟶ G),
          Epi f ↔ ∀ (Q : T) (c : G.cod ⟶ Q) (h : Q ⟶ F.dom⟦(1 : ℤ)⟧),
            Triangle.mk (diag f) c h ∈ distTriang T → G.mor ≫ c = 0) ∧
      (∀ {F G : Freyd T} (f : F ⟶ G), Epi f ↔ IsFreydIdLeftFactor f) ∧
      -- 7. Characterizations of isomorphisms
      (∀ {F G : Freyd T} (f : F ⟶ G), IsIso f ↔ DiagIso f) ∧
      (∀ {F G : Freyd T} (f : F ⟶ G),
          IsIso f ↔ ∃ (s : G.dom ⟶ F.dom) (w : G.cod ⟶ F.cod)
            (h : s ≫ F.mor = G.mor ≫ w),
            f ≫ ofCommSq s w h = 𝟙 F ∧ ofCommSq s w h ≫ f = 𝟙 G) ∧
      -- 8. Characterizations of short exact sequences
      (∀ S : ShortComplex (Freyd T), S.ShortExact ↔ DiagShortExact S) ∧
      (∀ S : ShortComplex (Freyd T), S.ShortExact ↔ TriKernelShortExact S) ∧
      (∀ S : ShortComplex (Freyd T), S.ShortExact ↔ TriCokernelShortExact S) ∧
      (∀ S : ShortComplex (Freyd T), S.ShortExact ↔ CanonicalTriShortExact S) ∧
      -- 9. Explicit classification and splitting criterion for extensions
      (∀ (A C : Freyd T) (K : T) (k : K ⟶ C.dom) (h : C.cod ⟶ K⟦(1 : ℤ)⟧),
          Triangle.mk k C.mor h ∈ distTriang T →
          (∀ (u : K ⟶ A.dom) (v : C.dom ⟶ A.cod), k ≫ v = u ≫ A.mor →
            (extSC A C v).ShortExact ∧
            ((∃ r : extObj A C v ⟶ A, extInl A C v ≫ r = 𝟙 A) ↔
              ∃ t : C.dom ⟶ A.dom, k ≫ t ≫ A.mor = k ≫ v)) ∧
          (∀ (S : ShortComplex (Freyd T)), S.ShortExact →
            ∀ (e₁ : S.X₁ ≅ A) (e₃ : S.X₃ ≅ C),
              ∃ (u : K ⟶ A.dom) (v : C.dom ⟶ A.cod) (_ : k ≫ v = u ≫ A.mor)
                (e : S ≅ extSC A C v),
                e.hom.τ₁ = e₁.hom ∧ e.hom.τ₃ = e₃.hom)) := by
  sorry

end OMA.S_mo_459582

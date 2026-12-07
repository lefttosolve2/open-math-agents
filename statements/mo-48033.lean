import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.HopfAlgebra.Basic

open CategoryTheory TensorProduct

namespace OMA.S_mo_48033

universe u

/-- A finite-dimensional linear representation of an affine group scheme `G = Spec A` over a
field `k`, given as a finite-dimensional right comodule over the commutative Hopf `k`-algebra
`A = O(G)`. -/
structure Rep (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] where
  /-- Underlying `k`-vector space of the representation. -/
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  [finite : Module.Finite k V]
  /-- Right `A`-comodule coaction `V →ₗ[k] V ⊗[k] A`. -/
  coact : V →ₗ[k] V ⊗[k] A
  /-- Right counitality `(id ⊗ ε) ∘ coact = id`. -/
  counit_coact :
    (TensorProduct.rid k V).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := A)).lTensor V ∘ₗ coact = LinearMap.id
  /-- Coassociativity `assoc ∘ (coact ⊗ id) ∘ coact = (id ⊗ Δ) ∘ coact`. -/
  coassoc_coact :
    (TensorProduct.assoc k V A A).toLinearMap ∘ₗ coact.rTensor A ∘ₗ coact =
      (Coalgebra.comul (R := k) (A := A)).lTensor V ∘ₗ coact

instance instAddCommGroupRep {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (M : Rep k A) : AddCommGroup M.V :=
  M.addCommGroup

instance instModuleRep {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (M : Rep k A) : Module k M.V :=
  M.module

instance instFiniteRep {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (M : Rep k A) : Module.Finite k M.V :=
  M.finite

/-- A morphism of finite-dimensional representations (`A`-comodule `k`-linear map). -/
structure RepHom {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (M N : Rep k A) where
  /-- Underlying `k`-linear map. -/
  hom : M.V →ₗ[k] N.V
  /-- Compatibility with the right `A`-coactions. -/
  comm : hom.rTensor A ∘ₗ M.coact = N.coact ∘ₗ hom

instance instCategoryRep (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] :
    Category (Rep k A) where
  Hom M N := RepHom M N
  id M :=
    { hom := LinearMap.id
      comm := (congrArg (· ∘ₗ M.coact) (LinearMap.rTensor_id A M.V)).trans
        (LinearMap.id_comp M.coact) }
  comp {M _ _} f g :=
    { hom := g.hom ∘ₗ f.hom
      comm :=
        (congrArg (· ∘ₗ M.coact) (LinearMap.rTensor_comp A g.hom f.hom)).trans
          ((LinearMap.comp_assoc _ _ _).trans
            ((congrArg (g.hom.rTensor A ∘ₗ ·) f.comm).trans
              ((LinearMap.comp_assoc _ _ _).symm.trans
                ((congrArg (· ∘ₗ f.hom) g.comm).trans (LinearMap.comp_assoc _ _ _))))) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance instAddCommGroupRepHom {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    (M N : Rep k A) : AddCommGroup (RepHom M N) :=
  let rT : (M.V →ₗ[k] N.V) →ₗ[k] M.V ⊗[k] A →ₗ[k] N.V ⊗[k] A := LinearMap.rTensorHom A
  let inj : Function.Injective (@RepHom.hom k A _ _ _ M N) :=
    fun {f g} h => match f, g, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  letI : Zero (RepHom M N) :=
    ⟨⟨0, (congrArg (· ∘ₗ M.coact) (map_zero rT)).trans
      ((LinearMap.zero_comp M.coact).trans (LinearMap.comp_zero N.coact).symm)⟩⟩
  letI : Add (RepHom M N) :=
    ⟨fun f g => ⟨f.hom + g.hom,
      (congrArg (· ∘ₗ M.coact) (map_add rT f.hom g.hom)).trans
        ((LinearMap.add_comp _ _ _).trans
          ((congrArg₂ (· + ·) f.comm g.comm).trans (LinearMap.comp_add _ _ _).symm))⟩⟩
  letI : Neg (RepHom M N) :=
    ⟨fun f => ⟨-f.hom,
      (congrArg (· ∘ₗ M.coact) (map_neg rT f.hom)).trans
        ((LinearMap.neg_comp _ _).trans
          ((congrArg Neg.neg f.comm).trans (LinearMap.comp_neg _ _).symm))⟩⟩
  letI : Sub (RepHom M N) :=
    ⟨fun f g => ⟨f.hom - g.hom,
      (congrArg (· ∘ₗ M.coact) (map_sub rT f.hom g.hom)).trans
        ((LinearMap.sub_comp _ _ _).trans
          ((congrArg₂ (· - ·) f.comm g.comm).trans (LinearMap.comp_sub _ _ _).symm))⟩⟩
  letI : SMul ℕ (RepHom M N) :=
    ⟨fun n f => ⟨n • f.hom,
      (congrArg (· ∘ₗ M.coact) (map_nsmul rT n f.hom)).trans
        ((LinearMap.smul_comp _ _ _).trans
          ((congrArg (n • ·) f.comm).trans (LinearMap.comp_smul _ _ _).symm))⟩⟩
  letI : SMul ℤ (RepHom M N) :=
    ⟨fun z f => ⟨z • f.hom,
      (congrArg (· ∘ₗ M.coact) (map_zsmul rT z f.hom)).trans
        ((LinearMap.smul_comp _ _ _).trans
          ((congrArg (z • ·) f.comm).trans (LinearMap.comp_smul _ _ _).symm))⟩⟩
  inj.addCommGroup RepHom.hom rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance instPreadditiveRep (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] :
    Preadditive (Rep k A) where
  homGroup M N := instAddCommGroupRepHom M N
  add_comp P _ R f f' g :=
    let extPR : ∀ {a b : RepHom P R}, a.hom = b.hom → a = b :=
      fun {a b} e => match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    extPR (LinearMap.comp_add (RepHom.hom f) (RepHom.hom f') (RepHom.hom g))
  comp_add P _ R f g g' :=
    let extPR : ∀ {a b : RepHom P R}, a.hom = b.hom → a = b :=
      fun {a b} e => match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    extPR (LinearMap.add_comp (RepHom.hom f) (RepHom.hom g') (RepHom.hom g))

instance instLinearRep (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] :
    Linear k (Rep k A) where
  homModule M N :=
    let rT : (M.V →ₗ[k] N.V) →ₗ[k] M.V ⊗[k] A →ₗ[k] N.V ⊗[k] A := LinearMap.rTensorHom A
    let inj : Function.Injective (@RepHom.hom k A _ _ _ M N) :=
      fun {f g} h => match f, g, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    letI : SMul k (M ⟶ N) :=
      ⟨fun (r : k) (f : RepHom M N) => RepHom.mk (r • f.hom)
        ((congrArg (· ∘ₗ M.coact) (map_smul rT r f.hom)).trans
          ((LinearMap.smul_comp _ _ _).trans
            ((congrArg (r • ·) f.comm).trans (LinearMap.comp_smul _ _ _).symm)))⟩
    let homAdd : (M ⟶ N) →+ (M.V →ₗ[k] N.V) :=
      { toFun := RepHom.hom, map_zero' := rfl, map_add' := fun _ _ => rfl }
    Function.Injective.module k homAdd inj (fun _ _ => rfl)
  smul_comp P _ R r f g :=
    let extPR : ∀ {a b : RepHom P R}, a.hom = b.hom → a = b :=
      fun {a b} e => match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    extPR (LinearMap.comp_smul (RepHom.hom g) r (RepHom.hom f))
  comp_smul P _ R f r g :=
    let extPR : ∀ {a b : RepHom P R}, a.hom = b.hom → a = b :=
      fun {a b} e => match a, b, e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    extPR (LinearMap.smul_comp r (RepHom.hom g) (RepHom.hom f))

/-- The trivial one-dimensional representation `1_G` (the tensor unit of `Rep_k(G)`). -/
noncomputable def trivialRep (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] : Rep k A where
  V := k
  coact := (TensorProduct.mk k k A).flip 1
  counit_coact :=
    LinearMap.ext_ring
      ((congrArg (TensorProduct.rid k k)
        (congrArg ((1 : k) ⊗ₜ[k] ·) (Bialgebra.counit_one (R := k) (A := A)))).trans
        (one_smul k (1 : k)))
  coassoc_coact :=
    LinearMap.ext_ring
      (congrArg ((1 : k) ⊗ₜ[k] ·) (Bialgebra.comul_one (R := k) (A := A))).symm

/-- An affine group scheme `G = Spec A` over a field `k` is pro-unipotent if every nonzero
finite-dimensional representation of `G` admits a nonzero `G`-invariant vector. -/
def IsProUnipotent (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] : Prop :=
  ∀ M : Rep k A, Nontrivial M.V → ∃ v : M.V, v ≠ 0 ∧ M.coact v = v ⊗ₜ[k] (1 : A)

/-- Suppose `Rep_k(G)` and `Rep_k(H)` are neutral Tannakian categories of finite-dimensional
representations of affine group schemes `G = Spec A` and `H = Spec B` over a field `k`, and
`F : Rep_k(G) ≌ Rep_k(H)` is an equivalence of `k`-linear abelian categories sending the
trivial representation `1_G` to `1_H` (not assumed to be a tensor equivalence). If `G` is
pro-unipotent, are `G` and `H` necessarily isomorphic over `k`? -/
theorem main :
    ∀ (k A B : Type u) [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B],
      IsProUnipotent k A →
      ∀ (F : Rep k A ≌ Rep k B) [F.functor.Additive] [F.functor.Linear k],
        Nonempty (F.functor.obj (trivialRep k A) ≅ trivialRep k B) →
        Nonempty (A ≃ₐc[k] B) := by
  sorry

end OMA.S_mo_48033

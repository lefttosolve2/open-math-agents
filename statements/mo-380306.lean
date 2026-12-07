import Mathlib

/-!
# Abelianness of the category of Yetter-Drinfeld modules over a Hopf algebra

Source: https://mathoverflow.net/questions/380306

Let `k` be a field and `H` a Hopf algebra over `k`. A (left-left) Yetter-Drinfeld
module over `H` is a `k`-vector space `M` equipped with a left `H`-module
structure (extending the `k`-action) and a left `H`-comodule structure
`coact : M →ₗ[k] H ⊗[k] M` satisfying the Yetter-Drinfeld compatibility condition:
for all `h ∈ H` and `m ∈ M`,
`coact (h • m) = ∑ h_{(1)} m_{(-1)} S(h_{(3)}) ⊗ (h_{(2)} • m_{(0)})`,
where `S` is the antipode of `H`.

We formalize the category `YDModule k H` of Yetter-Drinfeld modules and `H`-linear,
`H`-colinear morphisms, and state in `main` that `YDModule k H` is always an
abelian category.
-/

namespace OMA.S_mo_380306

universe u v w

/-- Scalar multiplication by `H` on `M` as a `k`-bilinear map `H →ₗ[k] M →ₗ[k] M`. -/
def actLinearMap (k : Type u) (H : Type v) (M : Type w)
    [CommRing k] [Ring H] [Algebra k H] [AddCommGroup M] [Module k M] [Module H M]
    [IsScalarTower k H M] : H →ₗ[k] (M →ₗ[k] M) where
  toFun h :=
    { toFun := fun m => h • m
      map_add' := fun x y => smul_add h x y
      map_smul' := fun c x => by
        dsimp
        calc h • (c • x) = h • ((algebraMap k H c) • x) := by rw [algebraMap_smul]
        _ = (h * algebraMap k H c) • x := by rw [← mul_smul]
        _ = (algebraMap k H c * h) • x := by rw [← Algebra.commutes c h]
        _ = (c • h) • x := by rw [← Algebra.smul_def c h]
        _ = c • (h • x) := smul_assoc c h x }
  map_add' h₁ h₂ := by ext m; exact add_smul h₁ h₂ m
  map_smul' c h := by ext m; exact smul_assoc c h m

/-- Two-sided multiplication `x ↦ a * x * S(b)` on `H` as a `k`-bilinear family. -/
def conjMulMap (k : Type u) (H : Type v) [CommRing k] [Ring H] [HopfAlgebra k H] :
    H →ₗ[k] H →ₗ[k] (H →ₗ[k] H) where
  toFun a :=
    { toFun := fun b => ((LinearMap.mul k H).flip (HopfAlgebraStruct.antipode k b)).comp
        (LinearMap.mul k H a)
      map_add' := fun b₁ b₂ => by
        ext x
        simp [map_add]
      map_smul' := fun c b => by
        ext x
        simp [map_smul] }
  map_add' a₁ a₂ := by
    ext b x
    simp
  map_smul' c a := by
    ext b x
    simp

/-- Packaging `TensorProduct.map` as a `k`-bilinear map on endomorphisms. -/
def tensorMapBilinear (k : Type u) (M : Type v) (N : Type w)
    [CommRing k] [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N] :
    (M →ₗ[k] M) →ₗ[k] (N →ₗ[k] N) →ₗ[k] (TensorProduct k M N →ₗ[k] TensorProduct k M N) where
  toFun f :=
    { toFun := fun g => TensorProduct.map f g
      map_add' := fun g₁ g₂ => by
        apply TensorProduct.ext'
        intro x y
        simp [TensorProduct.tmul_add]
      map_smul' := fun c g => by
        apply TensorProduct.ext'
        intro x y
        simp [TensorProduct.tmul_smul] }
  map_add' f₁ f₂ := LinearMap.ext fun g => TensorProduct.ext' fun x y => by
    simp [TensorProduct.add_tmul]
  map_smul' c f := LinearMap.ext fun g => TensorProduct.ext' fun x y => by
    simp [TensorProduct.smul_tmul]

/-- Inner trilinear building block for the Yetter-Drinfeld conjugation operator. -/
def ydInner (k : Type u) (H : Type v) (M : Type w) [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M] (a : H) :
    H →ₗ[k] H →ₗ[k] (TensorProduct k H M →ₗ[k] TensorProduct k H M) where
  toFun b := (tensorMapBilinear k H M).flip (actLinearMap k H M b) ∘ₗ conjMulMap k H a
  map_add' b₁ b₂ := by ext c; simp [map_add]
  map_smul' r b := by ext c; simp [map_smul]

/-- Middle lift of `ydInner` over the second tensor factor `H ⊗[k] H`. -/
def ydMid (k : Type u) (H : Type v) (M : Type w) [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M] :
    H →ₗ[k] (TensorProduct k H H →ₗ[k] (TensorProduct k H M →ₗ[k] TensorProduct k H M)) where
  toFun a := TensorProduct.lift (ydInner k H M a)
  map_add' a₁ a₂ := by
    apply TensorProduct.ext'
    intro b c
    apply LinearMap.ext
    intro u
    simp [ydInner]
  map_smul' r a := by
    apply TensorProduct.ext'
    intro b c
    apply LinearMap.ext
    intro u
    simp [ydInner]

/-- The Yetter-Drinfeld conjugation operator mapping `x ⊗ m` to `h_{(1)} x S(h_{(3)}) ⊗ (h_{(2)} • m)`. -/
def ydConj (k : Type u) (H : Type v) (M : Type w) [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M] (h : H) :
    TensorProduct k H M →ₗ[k] TensorProduct k H M :=
  TensorProduct.lift (ydMid k H M)
    (LinearMap.lTensor H (CoalgebraStruct.comul (R := k)) (CoalgebraStruct.comul (R := k) h))

/-- A (left-left) Yetter-Drinfeld module over a Hopf algebra `H` over a field `k`. -/
structure YDModule (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H] where
  carrier : Type (max u v)
  [addCommGroup : AddCommGroup carrier]
  [moduleK : Module k carrier]
  [moduleH : Module H carrier]
  [scalarTower : IsScalarTower k H carrier]
  coact : carrier →ₗ[k] TensorProduct k H carrier
  coassoc : ↑(TensorProduct.assoc k H H carrier) ∘ₗ
      LinearMap.rTensor carrier (CoalgebraStruct.comul (R := k)) ∘ₗ coact =
    LinearMap.lTensor H coact ∘ₗ coact
  counit : LinearMap.rTensor carrier (CoalgebraStruct.counit (R := k)) ∘ₗ coact =
    (TensorProduct.mk k k carrier) 1
  yd_compat : ∀ (h : H) (m : carrier), coact (h • m) = ydConj k H carrier h (coact m)

instance {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (M : YDModule k H) : AddCommGroup M.carrier := M.addCommGroup

instance {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (M : YDModule k H) : Module k M.carrier := M.moduleK

instance {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (M : YDModule k H) : Module H M.carrier := M.moduleH

instance {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (M : YDModule k H) : IsScalarTower k H M.carrier := M.scalarTower

/-- A morphism of Yetter-Drinfeld modules is a `k`-linear map preserving the `H`-action and `H`-coaction. -/
structure YDHom {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (M N : YDModule k H) where
  toLinearMap : M.carrier →ₗ[k] N.carrier
  map_smul_H' : ∀ (h : H) (m : M.carrier), toLinearMap (h • m) = h • toLinearMap m
  map_coact' : LinearMap.lTensor H toLinearMap ∘ₗ M.coact = N.coact ∘ₗ toLinearMap

instance {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] :
    CategoryTheory.Category (YDModule k H) where
  Hom := YDHom
  id M :=
    { toLinearMap := LinearMap.id
      map_smul_H' := fun _ _ => rfl
      map_coact' := by simp [LinearMap.lTensor_id] }
  comp f g :=
    { toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
      map_smul_H' := fun h m => by simp [f.map_smul_H', g.map_smul_H']
      map_coact' := by
        rw [LinearMap.lTensor_comp, LinearMap.comp_assoc, f.map_coact', ← LinearMap.comp_assoc,
          g.map_coact', LinearMap.comp_assoc] }
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; dsimp; congr 1

/-- Every category of Yetter-Drinfeld modules over a Hopf algebra over a field is abelian. -/
theorem main :
    ∀ (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H],
      Nonempty (CategoryTheory.Abelian (YDModule k H)) := by
  sorry

end OMA.S_mo_380306

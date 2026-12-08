import OMAStatements.S_mo_241754
import Mathlib

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
universe u

variable {X Y Z : Scheme.{u}}

lemma pullGlobal_add (f : Y ⟶ X) (F : X.Modules) (s t : Γ(F, ⊤)) :
    pullGlobal f F (s + t) = pullGlobal f F s + pullGlobal f F t := by
  unfold pullGlobal
  exact map_add _ _ _

lemma pullGlobal_smul (f : Y ⟶ X) (F : X.Modules) (r : Γ(X, ⊤)) (s : Γ(F, ⊤)) :
    pullGlobal f F (r • s) = (f.appTop r) • pullGlobal f F s := by
  unfold pullGlobal
  exact Hom.app_smul _ _ _

lemma pullGlobal_natural (f : Y ⟶ X) {F G : X.Modules} (φ : F ⟶ G) (s : Γ(F, ⊤)) :
    ((pullback f).map φ).app ⊤ (pullGlobal f F s) = pullGlobal f G (φ.app ⊤ s) := by
  unfold pullGlobal
  have := (pullbackPushforwardAdjunction f).unit.naturality φ
  have h2 := congrArg (fun ψ => ψ.app ⊤ s) this
  simp only [Hom.comp_app] at h2
  exact h2.symm

lemma pullGlobal_congr {f g : Y ⟶ X} (h : f = g) (F : X.Modules) (s : Γ(F, ⊤)) :
    ((pullbackCongr h).hom.app F).app ⊤ (pullGlobal f F s) = pullGlobal g F s := by
  subst h
  simp [pullbackCongr]

lemma pullGlobal_comp (f : Z ⟶ Y) (g : Y ⟶ X) (F : X.Modules) (s : Γ(F, ⊤)) :
    ((pullbackComp f g).hom.app F).app ⊤ (pullGlobal f _ (pullGlobal g F s)) =
      pullGlobal (f ≫ g) F s := by
  have h := CategoryTheory.unit_conjugateEquiv ((pullbackPushforwardAdjunction g).comp
    (pullbackPushforwardAdjunction f)) (pullbackPushforwardAdjunction (f ≫ g))
    (pullbackComp f g).inv F
  rw [conjugateEquiv_pullbackComp_inv] at h
  have h2 := congrArg (fun ψ => ψ.app ⊤ s) h
  simp only [Hom.comp_app, Adjunction.comp_unit_app, pushforwardComp_hom_app_app] at h2
  have h3 : ((pullbackComp f g).inv.app F).app ⊤ (pullGlobal (f ≫ g) F s) =
      pullGlobal f _ (pullGlobal g F s) := by
    unfold pullGlobal
    exact h2.symm
  rw [← h3]
  change ((pullbackComp f g).inv.app F ≫ (pullbackComp f g).hom.app F).app ⊤ _ = _
  rw [Iso.inv_hom_id_app]
  rfl

/-- maps out of a pullback are determined through the unit -/
lemma pull_ext (f : Y ⟶ X) {F : X.Modules} {G : Y.Modules} (φ φ' : (pullback f).obj F ⟶ G)
    (h : (pullbackPushforwardAdjunction f).unit.app F ≫ (pushforward f).map φ =
      (pullbackPushforwardAdjunction f).unit.app F ≫ (pushforward f).map φ') : φ = φ' := by
  apply (pullbackPushforwardAdjunction f).homEquiv _ _ |>.injective
  simpa [Adjunction.homEquiv_unit] using h

lemma pull_lift (f : Y ⟶ X) {F : X.Modules} {G : Y.Modules} (ψ : F ⟶ (pushforward f).obj G) :
    ∃ φ : (pullback f).obj F ⟶ G,
      (pullbackPushforwardAdjunction f).unit.app F ≫ (pushforward f).map φ = ψ := by
  refine ⟨((pullbackPushforwardAdjunction f).homEquiv _ _).symm ψ, ?_⟩
  have := ((pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply ψ
  rwa [Adjunction.homEquiv_unit] at this

variable {A : Type u} [CommRing A]

set_option maxHeartbeats 1000000 in
lemma tilde_ext {M : Type u} [AddCommGroup M] [Module A M] {N : (affineSpec A).Modules}
    (ψ ψ' : tilde (R := CommRingCat.of A) (ModuleCat.of A M) ⟶ N)
    (h : ∀ m : M, ψ.app ⊤ (tildeGlobal (A := A) m) = ψ'.app ⊤ (tildeGlobal (A := A) m)) :
    ψ = ψ' := by
  have hi := ((tilde.adjunction (R := CommRingCat.of A)).homEquiv (ModuleCat.of A M) N).injective
  apply hi
  erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact h m

set_option maxHeartbeats 1000000 in
lemma tilde_lift {M : Type u} [AddCommGroup M] [Module A M] {N : (affineSpec A).Modules}
    (g : M →+ Γ(N, ⊤))
    (hg : ∀ (a : A) (m : M), g (a • m) = scaleGlobal (F := N) a (g m)) :
    ∃ ψ : tilde (R := CommRingCat.of A) (ModuleCat.of A M) ⟶ N,
      ∀ m : M, ψ.app ⊤ (tildeGlobal (A := A) m) = g m := by
  let g' : ModuleCat.of A M ⟶ (moduleSpecΓFunctor (R := CommRingCat.of A)).obj N :=
    ModuleCat.ofHom (Y := ↑((moduleSpecΓFunctor (R := CommRingCat.of A)).obj N))
      { toFun := fun m => (show ↑Γ(N, ⊤) from g m), map_add' := g.map_add, map_smul' := hg }
  refine ⟨((tilde.adjunction (R := CommRingCat.of A)).homEquiv (ModuleCat.of A M) N).symm g',
    fun m => ?_⟩
  have := ((tilde.adjunction (R := CommRingCat.of A)).homEquiv (ModuleCat.of A M) N).apply_symm_apply g'
  erw [Adjunction.homEquiv_unit] at this
  exact congrArg (fun q => q.hom m) this


variable {B : Type u} [CommRing B]

lemma scaleGlobal_eq {F : (affineSpec B).Modules} (b : B) (s : Γ(F, ⊤)) :
    scaleGlobal b s = ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b) • s := rfl

lemma scaleGlobal_mul {F : (affineSpec B).Modules} (b b' : B) (s : Γ(F, ⊤)) :
    scaleGlobal (b * b') s = scaleGlobal b (scaleGlobal b' s) := by
  simp only [scaleGlobal_eq, map_mul, mul_smul]

lemma scaleGlobal_one {F : (affineSpec B).Modules} (s : Γ(F, ⊤)) :
    scaleGlobal (1 : B) s = s := by
  simp only [scaleGlobal_eq, map_one, one_smul]

lemma scaleGlobal_add {F : (affineSpec B).Modules} (b b' : B) (s : Γ(F, ⊤)) :
    scaleGlobal (b + b') s = scaleGlobal b s + scaleGlobal b' s := by
  simp only [scaleGlobal_eq, map_add, add_smul]

lemma scaleGlobal_add' {F : (affineSpec B).Modules} (b : B) (s t : Γ(F, ⊤)) :
    scaleGlobal b (s + t) = scaleGlobal b s + scaleGlobal b t := by
  simp only [scaleGlobal_eq, smul_add]

lemma scaleGlobal_app {F G : (affineSpec B).Modules} (φ : F ⟶ G) (b : B) (s : Γ(F, ⊤)) :
    φ.app ⊤ (scaleGlobal b s) = scaleGlobal b (φ.app ⊤ s) := by
  simp only [scaleGlobal_eq, Hom.app_smul]

lemma pullGlobal_scale (f : A →+* B) (F : (affineSpec A).Modules) (a : A) (s : Γ(F, ⊤)) :
    pullGlobal (mapSpec f) F (scaleGlobal a s) =
      scaleGlobal (f a) (pullGlobal (mapSpec f) F s) := by
  rw [scaleGlobal_eq, pullGlobal_smul, scaleGlobal_eq]
  congr 1
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
  exact (congrArg (fun q => q.hom a) this).symm

lemma pullTilde_ext (f : A →+* B) {M : Type u} [AddCommGroup M] [Module A M]
    {G : (affineSpec B).Modules}
    (φ φ' : (pullback (mapSpec f)).obj (tilde (R := CommRingCat.of A) (ModuleCat.of A M)) ⟶ G)
    (h : ∀ m : M, φ.app ⊤ (pullGlobal (mapSpec f) _ (tildeGlobal (A := A) m)) =
      φ'.app ⊤ (pullGlobal (mapSpec f) _ (tildeGlobal (A := A) m))) : φ = φ' := by
  apply pull_ext
  apply tilde_ext
  intro m
  exact h m

lemma pullTilde_lift (f : A →+* B) {M : Type u} [AddCommGroup M] [Module A M]
    {G : (affineSpec B).Modules} (g : M →+ Γ(G, ⊤))
    (hg : ∀ (a : A) (m : M), g (a • m) = scaleGlobal (f a) (g m)) :
    ∃ φ : (pullback (mapSpec f)).obj (tilde (R := CommRingCat.of A) (ModuleCat.of A M)) ⟶ G,
      ∀ m : M, φ.app ⊤ (pullGlobal (mapSpec f) _ (tildeGlobal (A := A) m)) = g m := by
  obtain ⟨ψ, hψ⟩ := tilde_lift (N := (pushforward (mapSpec f)).obj G) g (by
    intro a m
    refine (hg a m).trans ?_
    change _ = ((mapSpec f).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) •
      (show Γ(G, ⊤) from g m)
    rw [scaleGlobal_eq]
    congr 1
    have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)
    exact (congrArg (fun q => q.hom a) this))
  obtain ⟨φ, hφ⟩ := pull_lift (mapSpec f) ψ
  refine ⟨φ, fun m => ?_⟩
  have h1 := hψ m
  rw [← hφ] at h1
  exact h1

end OMA.Aux241754


namespace OMA.Aux241754
open scoped TensorProduct
universe u

section TS
variable {k C A M : Type u} [Field k] [CommRing C] [Algebra k C] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

/-- the bilinear action of `C ⊗ A` on `C ⊗ M` -/
noncomputable def tsm : (C ⊗[k] A) →ₗ[k] (C ⊗[k] M) →ₗ[k] (C ⊗[k] M) :=
  TensorProduct.curry ((TensorProduct.map (LinearMap.mul' k C)
    (TensorProduct.lift (Algebra.lsmul k k M : A →ₐ[k] Module.End k M).toLinearMap)) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k C A C M).toLinearMap)

@[simp] lemma tsm_tmul (c : C) (a : A) (c' : C) (m : M) :
    tsm (c ⊗ₜ[k] a) (c' ⊗ₜ[k] m) = (c * c') ⊗ₜ[k] (a • m) := by
  simp [tsm]

lemma tsm_mul (x y : C ⊗[k] A) (z : C ⊗[k] M) : tsm (x * y) z = tsm x (tsm y z) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp [add_mul, hx, hx']
  | tmul c a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp [mul_add, hy, hy']
    | tmul c' a' =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => rw [map_add, map_add, map_add, hz, hz']
      | tmul c'' m => simp [mul_assoc, mul_smul]

lemma tsm_one (z : C ⊗[k] M) : tsm (1 : C ⊗[k] A) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp [hz, hz']
  | tmul c m => simp [Algebra.TensorProduct.one_def]

noncomputable instance tmod : Module (C ⊗[k] A) (C ⊗[k] M) where
  smul x z := tsm x z
  one_smul z := tsm_one z
  mul_smul x y z := tsm_mul x y z
  smul_zero x := map_zero (tsm x)
  smul_add x z z' := map_add (tsm x) z z'
  add_smul x y z := by
    change tsm (x + y) z = tsm x z + tsm y z
    rw [map_add, LinearMap.add_apply]
  zero_smul z := by
    change tsm 0 z = 0
    rw [map_zero, LinearMap.zero_apply]

lemma tmod_smul_def (x : C ⊗[k] A) (z : C ⊗[k] M) : x • z = tsm x z := rfl

@[simp] lemma tmod_tmul (c : C) (a : A) (c' : C) (m : M) :
    (c ⊗ₜ[k] a) • (c' ⊗ₜ[k] m) = (c * c') ⊗ₜ[k] (a • m) := tsm_tmul c a c' m

instance tmod_tower : IsScalarTower k (C ⊗[k] A) (C ⊗[k] M) where
  smul_assoc r x z := by
    rw [tmod_smul_def, tmod_smul_def, LinearMap.map_smul, LinearMap.smul_apply]

end TS

end OMA.Aux241754


namespace OMA.Aux241754
open scoped TensorProduct
universe u

section Hopf
variable {k H V : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]

open TensorProduct in
lemma counit_tensor (y : H ⊗[k] V) :
    TensorProduct.map ((Algebra.linearMap k H) ∘ₗ Coalgebra.counit) LinearMap.id y =
      (1 : H) ⊗ₜ[k] (TensorProduct.lid k V (TensorProduct.map Coalgebra.counit LinearMap.id y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy', TensorProduct.tmul_add]
  | tmul h v =>
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

lemma stepR (z : (H ⊗[k] H) ⊗[k] V) :
    TensorProduct.map (LinearMap.mul' k H) LinearMap.id
      ((TensorProduct.assoc k H H V).symm
        (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id (TensorProduct.assoc k H H V z))) =
    TensorProduct.map ((LinearMap.mul' k H) ∘ₗ (HopfAlgebra.antipode k).rTensor H) LinearMap.id z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul x v =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [TensorProduct.add_tmul, map_add, hy, hy']
    | tmul a b => simp

lemma stepL (z : (H ⊗[k] H) ⊗[k] V) :
    TensorProduct.map (LinearMap.mul' k H) LinearMap.id
      ((TensorProduct.assoc k H H V).symm
        (TensorProduct.map LinearMap.id (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id)
          (TensorProduct.assoc k H H V z))) =
    TensorProduct.map ((LinearMap.mul' k H) ∘ₗ (HopfAlgebra.antipode k).lTensor H) LinearMap.id z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul x v =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [TensorProduct.add_tmul, map_add, hy, hy']
    | tmul a b => simp


/-- `S(v₋₁) v₀₋₁ ⊗ v₀₀ = 1 ⊗ v` -/
lemma hopfI1 (c : V →ₗ[k] H ⊗[k] V)
    (hcounit : ∀ v, TensorProduct.lid k V (TensorProduct.map Coalgebra.counit LinearMap.id (c v)) = v)
    (hcoassoc : ∀ v, TensorProduct.map LinearMap.id c (c v) =
      TensorProduct.assoc k H H V (TensorProduct.map Coalgebra.comul LinearMap.id (c v))) (v : V) :
    TensorProduct.map (LinearMap.mul' k H) LinearMap.id
      ((TensorProduct.assoc k H H V).symm
        (TensorProduct.map (HopfAlgebra.antipode k) c (c v))) = (1 : H) ⊗ₜ[k] v := by
  have e1 : TensorProduct.map (HopfAlgebra.antipode k) c (c v) =
      TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id
        (TensorProduct.map LinearMap.id c (c v)) := by
    conv_rhs => rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    simp only [LinearMap.comp_id, LinearMap.id_comp]
  rw [e1, hcoassoc, stepR, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    LinearMap.comp_assoc, HopfAlgebra.mul_antipode_rTensor_comul]
  rw [LinearMap.id_comp, counit_tensor, hcounit]

/-- `v₋₁ S(v₀₋₁) ⊗ v₀₀ = 1 ⊗ v` -/
lemma hopfI2 (c : V →ₗ[k] H ⊗[k] V)
    (hcounit : ∀ v, TensorProduct.lid k V (TensorProduct.map Coalgebra.counit LinearMap.id (c v)) = v)
    (hcoassoc : ∀ v, TensorProduct.map LinearMap.id c (c v) =
      TensorProduct.assoc k H H V (TensorProduct.map Coalgebra.comul LinearMap.id (c v))) (v : V) :
    TensorProduct.map (LinearMap.mul' k H) LinearMap.id
      ((TensorProduct.assoc k H H V).symm
        (TensorProduct.map LinearMap.id ((TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id) ∘ₗ c)
          (c v))) = (1 : H) ⊗ₜ[k] v := by
  have e1 : TensorProduct.map LinearMap.id
        ((TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id) ∘ₗ c) (c v) =
      TensorProduct.map LinearMap.id (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id)
        (TensorProduct.map LinearMap.id c (c v)) := by
    conv_rhs => rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    simp only [LinearMap.comp_id]
  rw [e1, hcoassoc, stepL, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    LinearMap.comp_assoc, HopfAlgebra.mul_antipode_lTensor_comul]
  rw [LinearMap.id_comp, counit_tensor, hcounit]

end Hopf
end OMA.Aux241754

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct

lemma TG_add {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M] (m m' : M) :
    tildeGlobal (A := A) (m + m') = tildeGlobal (A := A) m + tildeGlobal (A := A) m' :=
  (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A M) ⊤).hom.map_add m m'

lemma TG_smul {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M] (a : A) (m : M) :
    tildeGlobal (A := A) (a • m) = scaleGlobal a (tildeGlobal (A := A) m) :=
  (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A M) ⊤).hom.map_smul a m

lemma scaleGlobal_zero {B : Type u} [CommRing B] {F : (affineSpec B).Modules} (b : B) :
    scaleGlobal (F := F) b 0 = 0 := by
  simp only [scaleGlobal_eq, smul_zero]

lemma scaleGlobal_zero' {B : Type u} [CommRing B] {F : (affineSpec B).Modules} (s : Γ(F, ⊤)) :
    scaleGlobal (F := F) (0 : B) s = 0 := by
  simp only [scaleGlobal_eq, map_zero, zero_smul]

section PhiSec
variable {k C B M : Type u} [Field k] [CommRing C] [Algebra k C] [CommRing B] [Algebra k B]
  [AddCommGroup M] [Module k M] {G : (affineSpec B).Modules}

noncomputable def PhiG (ι : C →ₐ[k] B) (s : M →+ Γ(G, ⊤))
    (hs : ∀ (r : k) (v : M), s (r • v) = scaleGlobal (algebraMap k B r) (s v)) :
    C ⊗[k] M →+ Γ(G, ⊤) :=
  TensorProduct.liftAddHom
    { toFun := fun c =>
        { toFun := fun v => scaleGlobal (ι c) (s v)
          map_zero' := by rw [map_zero, scaleGlobal_zero]
          map_add' := fun v w => by rw [map_add, scaleGlobal_add'] }
      map_zero' := by ext v; simp only [map_zero, scaleGlobal_zero', AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, AddMonoidHom.zero_apply]
      map_add' := fun c d => by
        ext v; simp only [map_add, scaleGlobal_add, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          AddMonoidHom.add_apply] }
    (fun r c v => by
      show scaleGlobal (ι (r • c)) (s v) = scaleGlobal (ι c) (s (r • v))
      rw [hs, ← scaleGlobal_mul, _root_.map_smul, Algebra.smul_def, mul_comm])

variable (ι : C →ₐ[k] B) (s : M →+ Γ(G, ⊤))
    (hs : ∀ (r : k) (v : M), s (r • v) = scaleGlobal (algebraMap k B r) (s v))

@[simp] lemma PhiG_tmul (c : C) (v : M) : PhiG ι s hs (c ⊗ₜ[k] v) = scaleGlobal (ι c) (s v) :=
  TensorProduct.liftAddHom_tmul _ _ _ _

lemma PhiG_mulLeft (h : C) (z : C ⊗[k] M) :
    scaleGlobal (ι h) (PhiG ι s hs z) = PhiG ι s hs (TensorProduct.map (LinearMap.mul' k C)
      LinearMap.id ((TensorProduct.assoc k C C M).symm (h ⊗ₜ[k] z))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [scaleGlobal_zero]
  | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, scaleGlobal_add', hy, hy']
  | tmul c v => simp [scaleGlobal_mul]

lemma PhiG_app {G' : (affineSpec B).Modules} (χ : G ⟶ G') (s' : M →+ Γ(G', ⊤))
    (hs' : ∀ (r : k) (v : M), s' (r • v) = scaleGlobal (algebraMap k B r) (s' v))
    (hss : ∀ v, s' v = χ.app ⊤ (s v)) (z : C ⊗[k] M) :
    χ.app ⊤ (PhiG ι s hs z) = PhiG ι s' hs' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul c v => simp [scaleGlobal_app, hss]

end PhiSec

end OMA.Aux241754

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct

lemma TG_zero {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M] :
    tildeGlobal (A := A) (0 : M) = 0 :=
  (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A M) ⊤).hom.map_zero

lemma pullGlobal_zero {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) :
    pullGlobal f F 0 = 0 := by
  unfold pullGlobal; exact map_zero _

noncomputable def pullLift {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {M : Type u}
    [AddCommGroup M] [Module A M] {G : (affineSpec B).Modules} (g : M →+ Γ(G, ⊤))
    (hg : ∀ (a : A) (m : M), g (a • m) = scaleGlobal (f a) (g m)) :
    (pullback (mapSpec f)).obj (tilde (R := CommRingCat.of A) (ModuleCat.of A M)) ⟶ G :=
  Classical.choose (pullTilde_lift f g hg)

lemma pullLift_spec {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {M : Type u}
    [AddCommGroup M] [Module A M] {G : (affineSpec B).Modules} (g : M →+ Γ(G, ⊤))
    (hg : ∀ (a : A) (m : M), g (a • m) = scaleGlobal (f a) (g m)) (m : M) :
    (pullLift f g hg).app ⊤ (pullGlobal (mapSpec f) _ (tildeGlobal (A := A) m)) = g m :=
  Classical.choose_spec (pullTilde_lift f g hg) m

lemma mulLeft_one_tmul {k H A : Type u} [Field k] [CommRing H] [Algebra k H] [CommRing A]
    [Algebra k A] (g : H) (z : H ⊗[k] A) :
    TensorProduct.map (LinearMap.mul' k H) LinearMap.id ((TensorProduct.assoc k H H A).symm
      (g ⊗ₜ[k] z)) = (g ⊗ₜ[k] (1 : A)) * z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy', mul_add]
  | tmul h a => simp

section Concrete
variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (action : AlgebraAction k H A)

lemma act_counit (a : A) : TensorProduct.lid k A (TensorProduct.map Coalgebra.counit
    LinearMap.id (action.coact.toLinearMap a)) = a :=
  congrArg (fun f => f a) action.counit

lemma act_coassoc (a : A) : TensorProduct.map LinearMap.id action.coact.toLinearMap
    (action.coact.toLinearMap a) = TensorProduct.assoc k H H A
      (TensorProduct.map Coalgebra.comul LinearMap.id (action.coact.toLinearMap a)) :=
  congrArg (fun f => f a) action.coassoc

end Concrete
end OMA.Aux241754

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct

noncomputable def pullSS {B B' : Type u} [CommRing B] [CommRing B'] {M : Type u} [AddCommGroup M]
    {G : (affineSpec B).Modules} (g : affineSpec B' ⟶ affineSpec B) (s : M →+ Γ(G, ⊤)) :
    M →+ Γ((pullback g).obj G, ⊤) where
  toFun v := pullGlobal g G (s v)
  map_zero' := by rw [map_zero, pullGlobal_zero]
  map_add' v w := by rw [map_add, pullGlobal_add]

lemma pullSS_apply {B B' : Type u} [CommRing B] [CommRing B'] {M : Type u} [AddCommGroup M]
    {G : (affineSpec B).Modules} (g : affineSpec B' ⟶ affineSpec B) (s : M →+ Γ(G, ⊤)) (v : M) :
    pullSS g s v = pullGlobal g G (s v) := rfl

noncomputable def tGh (A : Type u) [CommRing A] (M : Type u) [AddCommGroup M] [Module A M] :
    M →+ Γ(tilde (R := CommRingCat.of A) (ModuleCat.of A M), ⊤) where
  toFun v := tildeGlobal (A := A) v
  map_zero' := TG_zero
  map_add' := TG_add

lemma tGh_apply {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M] (v : M) :
    tGh A M v = tildeGlobal (A := A) v := rfl

section Concrete2
variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (action : AlgebraAction k H A)

variable (k H A M) in
noncomputable def sP : M →+ Γ((pullback (proj k H A)).obj
    (tilde (R := CommRingCat.of A) (ModuleCat.of A M)), ⊤) where
  toFun v := pullGlobal (proj k H A) _ (tildeGlobal (A := A) v)
  map_zero' := by rw [TG_zero, pullGlobal_zero]
  map_add' v w := by rw [TG_add, pullGlobal_add]

noncomputable def tQ : M →+ Γ((pullback (act action)).obj
    (tilde (R := CommRingCat.of A) (ModuleCat.of A M)), ⊤) where
  toFun v := pullGlobal (act action) _ (tildeGlobal (A := A) v)
  map_zero' := by rw [TG_zero, pullGlobal_zero]
  map_add' v w := by rw [TG_add, pullGlobal_add]

lemma sP_apply (v : M) : sP k H A M v = pullGlobal (proj k H A) _ (tildeGlobal (A := A) v) := rfl

lemma sP_smul (a : A) (v : M) :
    sP k H A M (a • v) = scaleGlobal ((1 : H) ⊗ₜ[k] a) (sP k H A M v) := by
  show pullGlobal (proj k H A) _ (tildeGlobal (A := A) (a • v)) = _
  rw [TG_smul, pullGlobal_scale]
  rfl

lemma tQ_smul (a : A) (v : M) :
    tQ action (a • v) = scaleGlobal (action.coact a) (tQ action v) := by
  show pullGlobal (act action) _ (tildeGlobal (A := A) (a • v)) = _
  rw [TG_smul, pullGlobal_scale]
  rfl

lemma sP_k (r : k) (v : M) :
    sP k H A M (r • v) = scaleGlobal (algebraMap k (H ⊗[k] A) r) (sP k H A M v) := by
  rw [← algebraMap_smul A r v, sP_smul]
  congr 1
  exact (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := A)).commutes r

lemma tQ_k (r : k) (v : M) :
    tQ action (r • v) = scaleGlobal (algebraMap k (H ⊗[k] A) r) (tQ action v) := by
  rw [← algebraMap_smul A r v, tQ_smul]
  congr 1
  exact action.coact.commutes r

variable (k H A M) in
noncomputable def PhiP : H ⊗[k] M →+ Γ((pullback (proj k H A)).obj
    (tilde (R := CommRingCat.of A) (ModuleCat.of A M)), ⊤) :=
  PhiG Algebra.TensorProduct.includeLeft (sP k H A M) sP_k

noncomputable def ThQ : H ⊗[k] M →+ Γ((pullback (act action)).obj
    (tilde (R := CommRingCat.of A) (ModuleCat.of A M)), ⊤) :=
  PhiG Algebra.TensorProduct.includeLeft (tQ action) (tQ_k action)

noncomputable def PsQ (z : H ⊗[k] M) : Γ((pullback (act action)).obj
    (tilde (R := CommRingCat.of A) (ModuleCat.of A M)), ⊤) :=
  ThQ action (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id z)

lemma PhiP_smul (x : H ⊗[k] A) (y : H ⊗[k] M) :
    PhiP k H A M (x • y) = scaleGlobal x (PhiP k H A M y) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_smul, map_zero, scaleGlobal_zero']
  | add x x' hx hx' => rw [add_smul, map_add, hx, hx', scaleGlobal_add]
  | tmul h a =>
    induction y using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, scaleGlobal_zero]
    | add y y' hy hy' => rw [smul_add, map_add, hy, hy', map_add, scaleGlobal_add']
    | tmul h' v =>
      rw [tmod_tmul]
      simp only [PhiP, PhiG_tmul, sP_smul, ← scaleGlobal_mul]
      congr 1
      simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]

lemma PsQ_add (z z' : H ⊗[k] M) : PsQ action (z + z') = PsQ action z + PsQ action z' := by
  simp only [PsQ, map_add]

lemma PsQ_zero : PsQ action (0 : H ⊗[k] M) = 0 := by
  simp only [PsQ, map_zero]

lemma PsQ_smul (x : H ⊗[k] A) (y : H ⊗[k] M) :
    PsQ action (x • y) = scaleGlobal (TensorProduct.map (LinearMap.mul' k H) LinearMap.id
      ((TensorProduct.assoc k H H A).symm (TensorProduct.map (HopfAlgebra.antipode k)
        action.coact.toLinearMap x))) (PsQ action y) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_smul, PsQ_zero, map_zero, map_zero, map_zero, scaleGlobal_zero']
  | add x x' hx hx' => rw [add_smul, PsQ_add, hx, hx', map_add, map_add, map_add, scaleGlobal_add]
  | tmul h a =>
    induction y using TensorProduct.induction_on with
    | zero => rw [smul_zero, PsQ_zero, scaleGlobal_zero]
    | add y y' hy hy' => rw [smul_add, PsQ_add, hy, hy', PsQ_add, scaleGlobal_add']
    | tmul h' v =>
      rw [tmod_tmul]
      simp only [PsQ, ThQ, TensorProduct.map_tmul, PhiG_tmul, LinearMap.id_apply]
      rw [tQ_smul, ← scaleGlobal_mul, ← scaleGlobal_mul, mulLeft_one_tmul]
      congr 1
      rw [HopfAlgebra.antipode_mul_distrib]
      simp only [Algebra.TensorProduct.includeLeft_apply, AlgHom.toLinearMap_apply]
      rw [show (HopfAlgebra.antipode k h * HopfAlgebra.antipode k h') ⊗ₜ[k] (1 : A) =
        (HopfAlgebra.antipode k h ⊗ₜ[k] (1 : A)) * (HopfAlgebra.antipode k h' ⊗ₜ[k] (1 : A)) by
          simp [Algebra.TensorProduct.tmul_mul_tmul]]
      ring

lemma T_coact (a : A) : TensorProduct.map (LinearMap.mul' k H) LinearMap.id
      ((TensorProduct.assoc k H H A).symm (TensorProduct.map (HopfAlgebra.antipode k)
        action.coact.toLinearMap (action.coact a))) = (1 : H) ⊗ₜ[k] a :=
  hopfI1 action.coact.toLinearMap (act_counit action) (act_coassoc action) a

end Concrete2
end OMA.Aux241754

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct

section Forward
variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] {action : AlgebraAction k H A}

lemma tensorScalar_eq (x : H ⊗[k] A) (y : H ⊗[k] M) : tensorScalar (x ⊗ₜ[k] y) = x • y := rfl

variable (r : RationalModuleStructure action M)

noncomputable def phiR : (pullback (act action)).obj (tilde (R := CommRingCat.of A)
    (ModuleCat.of A M)) ⟶ (pullback (proj k H A)).obj (tilde (R := CommRingCat.of A)
    (ModuleCat.of A M)) :=
  pullLift action.coact.toRingHom ((PhiP k H A M).comp r.coact.toAddMonoidHom) (by
    intro a m
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [r.compatible, tensorScalar_eq, PhiP_smul]
    rfl)

lemma phiR_spec (m : M) : (phiR r).app ⊤ (tQ action m) = PhiP k H A M (r.coact m) :=
  pullLift_spec _ _ _ m

noncomputable def psiR : (pullback (proj k H A)).obj (tilde (R := CommRingCat.of A)
    (ModuleCat.of A M)) ⟶ (pullback (act action)).obj (tilde (R := CommRingCat.of A)
    (ModuleCat.of A M)) :=
  pullLift (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := A)).toRingHom
    { toFun := fun v => PsQ action (r.coact v)
      map_zero' := by rw [map_zero, PsQ_zero]
      map_add' := fun v w => by rw [map_add, PsQ_add] } (by
    intro a m
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [r.compatible, tensorScalar_eq, PsQ_smul, T_coact]
    rfl)

lemma psiR_spec (v : M) : (psiR r).app ⊤ (sP k H A M v) = PsQ action (r.coact v) :=
  pullLift_spec _ _ _ v

lemma psiR_PhiP (y : H ⊗[k] M) : (psiR r).app ⊤ (PhiP k H A M y) =
    ThQ action (TensorProduct.map (LinearMap.mul' k H) LinearMap.id
      ((TensorProduct.assoc k H H M).symm (TensorProduct.map LinearMap.id
        ((TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id) ∘ₗ r.coact) y))) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul h v =>
    simp only [PhiP, PhiG_tmul, scaleGlobal_app]
    erw [psiR_spec]
    rw [PsQ, ThQ, PhiG_mulLeft]
    simp

lemma phiR_ThQ (z : H ⊗[k] M) : (phiR r).app ⊤ (ThQ action z) =
    PhiP k H A M (TensorProduct.map (LinearMap.mul' k H) LinearMap.id
      ((TensorProduct.assoc k H H M).symm (TensorProduct.map LinearMap.id r.coact z))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul h v =>
    simp only [ThQ, PhiG_tmul, scaleGlobal_app]
    erw [phiR_spec]
    rw [PhiP, PhiG_mulLeft]
    simp

noncomputable def linR : (pullback (act action)).obj (tilde (R := CommRingCat.of A)
    (ModuleCat.of A M)) ≅ (pullback (proj k H A)).obj (tilde (R := CommRingCat.of A)
    (ModuleCat.of A M)) where
  hom := phiR r
  inv := psiR r
  hom_inv_id := by
    apply pullTilde_ext
    intro m
    show (psiR r).app ⊤ ((phiR r).app ⊤ (tQ action m)) = tQ action m
    rw [phiR_spec, psiR_PhiP, hopfI2 r.coact r.counit r.coassoc]
    simp only [ThQ, PhiG_tmul, Algebra.TensorProduct.includeLeft_apply]
    rw [← Algebra.TensorProduct.one_def, scaleGlobal_one]
  inv_hom_id := by
    apply pullTilde_ext
    intro m
    show (phiR r).app ⊤ ((psiR r).app ⊤ (sP k H A M m)) = sP k H A M m
    rw [psiR_spec, PsQ, phiR_ThQ]
    rw [← LinearMap.comp_apply (TensorProduct.map LinearMap.id r.coact), ← TensorProduct.map_comp,
      LinearMap.id_comp, LinearMap.comp_id, hopfI1 r.coact r.counit r.coassoc]
    simp only [PhiP, PhiG_tmul, Algebra.TensorProduct.includeLeft_apply]
    rw [← Algebra.TensorProduct.one_def, scaleGlobal_one]

end Forward
end OMA.Aux241754

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct

lemma pullTilde_ext' {A B : Type u} [CommRing A] [CommRing B] (g : affineSpec B ⟶ affineSpec A)
    {M : Type u} [AddCommGroup M] [Module A M] {G : (affineSpec B).Modules}
    (φ φ' : (pullback g).obj (tilde (R := CommRingCat.of A) (ModuleCat.of A M)) ⟶ G)
    (h : ∀ m : M, φ.app ⊤ (pullGlobal g _ (tildeGlobal (A := A) m)) =
      φ'.app ⊤ (pullGlobal g _ (tildeGlobal (A := A) m))) : φ = φ' := by
  apply pull_ext
  apply tilde_ext
  intro m
  exact h m

lemma TG_bijective {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M] :
    Function.Bijective (tildeGlobal (A := A) (M := M)) := by
  have : IsIso (tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A M) ⊤) := by
    exact tilde.isIso_toOpen_top (R := CommRingCat.of A) (M := ModuleCat.of A M)
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

lemma pullGlobal_comp_inv {X Y Z : Scheme.{u}} (f : Z ⟶ Y) (g : Y ⟶ X) (F : X.Modules)
    (s : Γ(F, ⊤)) :
    ((pullbackComp f g).inv.app F).app ⊤ (pullGlobal (f ≫ g) F s) =
      pullGlobal f _ (pullGlobal g F s) := by
  rw [← pullGlobal_comp f g F s]
  change ((pullbackComp f g).hom.app F ≫ (pullbackComp f g).inv.app F).app ⊤ _ = _
  rw [Iso.hom_inv_id_app]
  rfl

lemma pullIso_eval {W X Y : Scheme.{u}} {g h : X ⟶ W} {F : W.Modules} (f : Y ⟶ X)
    (L : (pullback g).obj F ≅ (pullback h).obj F) (s : Γ(F, ⊤)) :
    (pullIsoAlong f L).hom.app ⊤ (pullGlobal (f ≫ g) F s) =
      ((pullbackComp f h).hom.app F).app ⊤ (pullGlobal f _ (L.hom.app ⊤ (pullGlobal g F s))) := by
  simp only [pullIsoAlong, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Hom.comp_app]
  change ((pullbackComp f h).hom.app F).app ⊤ (((pullback f).map L.hom).app ⊤
    (((pullbackComp f g).inv.app F).app ⊤ (pullGlobal (f ≫ g) F s))) = _
  rw [pullGlobal_comp_inv, pullGlobal_natural]

section PG
variable {k C B B' M : Type u} [Field k] [CommRing C] [Algebra k C] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [AddCommGroup M] [Module k M] {G : (affineSpec B).Modules}

lemma pull_PhiG (f' : B →ₐ[k] B') (ι : C →ₐ[k] B) (s : M →+ Γ(G, ⊤))
    (hs : ∀ (r : k) (v : M), s (r • v) = scaleGlobal (algebraMap k B r) (s v))
    (s' : M →+ Γ((pullback (mapSpec f'.toRingHom)).obj G, ⊤))
    (hs' : ∀ (r : k) (v : M), s' (r • v) = scaleGlobal (algebraMap k B' r) (s' v))
    (hss : ∀ v, s' v = pullGlobal (mapSpec f'.toRingHom) G (s v)) (z : C ⊗[k] M) :
    pullGlobal (mapSpec f'.toRingHom) G (PhiG ι s hs z) = PhiG (f'.comp ι) s' hs' z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, pullGlobal_zero]
  | add y y' hy hy' => simp only [map_add, pullGlobal_add, hy, hy']
  | tmul c v => rw [PhiG_tmul, PhiG_tmul, hss, pullGlobal_scale]; rfl

end PG
end OMA.Aux241754

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct

section Gen
variable {k C B B' M : Type u} [Field k] [CommRing C] [Algebra k C] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [AddCommGroup M] [Module k M]

abbrev HS {G : (affineSpec B).Modules} (s : M →+ Γ(G, ⊤)) : Prop :=
  ∀ (r : k) (v : M), s (r • v) = scaleGlobal (algebraMap k B r) (s v)

noncomputable def pullS {G : (affineSpec B).Modules} (f' : B →ₐ[k] B') (s : M →+ Γ(G, ⊤)) :
    M →+ Γ((pullback (mapSpec f'.toRingHom)).obj G, ⊤) where
  toFun v := pullGlobal (mapSpec f'.toRingHom) G (s v)
  map_zero' := by rw [map_zero, pullGlobal_zero]
  map_add' v w := by rw [map_add, pullGlobal_add]

lemma pullS_apply {G : (affineSpec B).Modules} (f' : B →ₐ[k] B') (s : M →+ Γ(G, ⊤)) (v : M) :
    pullS f' s v = pullGlobal (mapSpec f'.toRingHom) G (s v) := rfl

lemma pullS_hs {G : (affineSpec B).Modules} (f' : B →ₐ[k] B') (s : M →+ Γ(G, ⊤))
    (hs : HS (k := k) s) : HS (k := k) (pullS f' s) := by
  intro r v
  show pullGlobal _ G (s (r • v)) = _
  rw [hs, pullGlobal_scale]
  congr 1
  exact f'.commutes r

noncomputable def appS {G G' : (affineSpec B).Modules} (χ : G ⟶ G') (s : M →+ Γ(G, ⊤)) :
    M →+ Γ(G', ⊤) where
  toFun v := χ.app ⊤ (s v)
  map_zero' := by rw [map_zero, map_zero]
  map_add' v w := by rw [map_add, map_add]

lemma appS_apply {G G' : (affineSpec B).Modules} (χ : G ⟶ G') (s : M →+ Γ(G, ⊤)) (v : M) :
    appS χ s v = χ.app ⊤ (s v) := rfl

lemma appS_hs {G G' : (affineSpec B).Modules} (χ : G ⟶ G') (s : M →+ Γ(G, ⊤))
    (hs : HS (k := k) s) : HS (k := k) (appS χ s) := by
  intro r v
  rw [appS_apply, appS_apply, hs, scaleGlobal_app]

lemma PhiG_hs {G : (affineSpec B).Modules} (ι : C →ₐ[k] B) (s : M →+ Γ(G, ⊤)) (hs : HS (k := k) s) :
    HS (k := k) (PhiG ι s hs) := by
  intro r z
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, scaleGlobal_zero]
  | add y y' hy hy' => rw [smul_add, map_add, map_add, hy, hy', scaleGlobal_add']
  | tmul c v =>
    rw [TensorProduct.smul_tmul', PhiG_tmul, PhiG_tmul, ← scaleGlobal_mul, _root_.map_smul,
      Algebra.smul_def]

lemma PhiG_congr_s {G : (affineSpec B).Modules} (ι : C →ₐ[k] B) (s s' : M →+ Γ(G, ⊤))
    (hs : HS (k := k) s) (hs' : HS (k := k) s') (h : ∀ v, s v = s' v) (z : C ⊗[k] M) :
    PhiG ι s hs z = PhiG ι s' hs' z := by
  have : s = s' := AddMonoidHom.ext h
  subst this
  rfl

end Gen

lemma mapSpec_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : mapSpec g ≫ mapSpec f = mapSpec (g.comp f) := by
  rw [← Spec.map_comp]; rfl

section SC
variable {k A B M : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

variable (M) in
noncomputable def sComp (g : affineSpec B ⟶ affineSpec A) :
    M →+ Γ((pullback g).obj (tilde (R := CommRingCat.of A) (ModuleCat.of A M)), ⊤) where
  toFun v := pullGlobal g _ (tildeGlobal (A := A) v)
  map_zero' := by rw [TG_zero, pullGlobal_zero]
  map_add' v w := by rw [TG_add, pullGlobal_add]

lemma sComp_apply (g : affineSpec B ⟶ affineSpec A) (v : M) :
    sComp M g v = pullGlobal g _ (tildeGlobal (A := A) v) := rfl

lemma sComp_hs (g : affineSpec B ⟶ affineSpec A) (fA : A →ₐ[k] B) (hg : g = mapSpec fA.toRingHom) :
    HS (k := k) (sComp M g) := by
  subst hg
  intro r v
  show pullGlobal _ _ (tildeGlobal (A := A) (r • v)) = _
  rw [← algebraMap_smul A r v, TG_smul, pullGlobal_scale]
  congr 1
  exact fA.commutes r

end SC

lemma chain4 {X : Scheme.{u}} {F1 F2 F3 F4 F5 : X.Modules} (a : F1 ⟶ F2) (b : F2 ⟶ F3)
    (c : F3 ⟶ F4) (d : F4 ⟶ F5) (x : Γ(F1, ⊤)) (y1 : Γ(F2, ⊤)) (y2 : Γ(F3, ⊤)) (y3 : Γ(F4, ⊤))
    (y4 : Γ(F5, ⊤)) (h1 : a.app ⊤ x = y1) (h2 : b.app ⊤ y1 = y2) (h3 : c.app ⊤ y2 = y3)
    (h4 : d.app ⊤ y3 = y4) : (a ≫ b ≫ c ≫ d).app ⊤ x = y4 := by
  rw [Hom.comp_app, Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h1, h2, h3, h4]

lemma gen_pt2 {B0 B1 B2 : Type u} [CommRing B0] [CommRing B1] [CommRing B2] {M : Type u}
    [AddCommGroup M] (f1 : affineSpec B2 ⟶ affineSpec B1) (g1 : affineSpec B1 ⟶ affineSpec B0)
    (f2 : affineSpec B2 ⟶ affineSpec B0) (h : f1 ≫ g1 = f2) {F : (affineSpec B0).Modules}
    (t : M → Γ(F, ⊤)) (s1 : M →+ Γ((pullback g1).obj F, ⊤)) (hs1 : ∀ w, s1 w = pullGlobal g1 F (t w))
    (s2 : M →+ Γ((pullback f2).obj F, ⊤)) (hs2 : ∀ w, s2 w = pullGlobal f2 F (t w)) (w : M) :
    appS ((pullbackCongr h).hom.app F) (appS ((pullbackComp f1 g1).hom.app F)
      (pullSS f1 s1)) w = s2 w := by
  rw [appS_apply, appS_apply, pullSS_apply, hs1, hs2, pullGlobal_comp, pullGlobal_congr]

lemma gen_pt {B0 B1 B2 : Type u} [CommRing B0] [CommRing B1] [CommRing B2] {M : Type u}
    [AddCommGroup M] (f1 : affineSpec B2 ⟶ affineSpec B1) (g1 : affineSpec B1 ⟶ affineSpec B0)
    (f2 : affineSpec B2 ⟶ affineSpec B0) (h : f1 ≫ g1 = f2) {F : (affineSpec B0).Modules}
    (t : M →+ Γ(F, ⊤)) (w : M) :
    appS ((pullbackCongr h).hom.app F) (appS ((pullbackComp f1 g1).hom.app F)
      (pullSS f1 (pullSS g1 t))) w = pullSS f2 t w := by
  rw [appS_apply, appS_apply, pullSS_apply, pullSS_apply, pullSS_apply, pullGlobal_comp,
    pullGlobal_congr]

end OMA.Aux241754

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct

section Gen2
variable {k C B B' M : Type u} [Field k] [CommRing C] [Algebra k C] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [AddCommGroup M] [Module k M]

lemma PhiG_app' {G G' : (affineSpec B).Modules} (χ : G ⟶ G') (ι : C →ₐ[k] B) (s : M →+ Γ(G, ⊤))
    (hs : HS (k := k) s) (z : C ⊗[k] M) :
    χ.app ⊤ (PhiG ι s hs z) = PhiG ι (appS χ s) (appS_hs χ s hs) z :=
  PhiG_app ι s hs χ _ _ (fun _ => rfl) z

lemma pull_PhiG' {G : (affineSpec B).Modules} (f' : B →ₐ[k] B') (ι : C →ₐ[k] B)
    (s : M →+ Γ(G, ⊤)) (hs : HS (k := k) s) (z : C ⊗[k] M) :
    pullGlobal (mapSpec f'.toRingHom) G (PhiG ι s hs z) =
      PhiG (f'.comp ι) (pullS f' s) (pullS_hs f' s hs) z :=
  pull_PhiG f' ι s hs _ _ (fun _ => rfl) z

lemma pullS'_hs {G : (affineSpec B).Modules}
    (g : affineSpec B' ⟶ affineSpec B) (f' : B →ₐ[k] B')
    (hg : g = mapSpec f'.toRingHom) (s : M →+ Γ(G, ⊤)) (hs : HS (k := k) s) :
    HS (k := k) (pullSS g s) := by
  subst hg
  exact pullS_hs f' s hs

lemma pull_PhiG'' {G : (affineSpec B).Modules}
    (g : affineSpec B' ⟶ affineSpec B) (f' : B →ₐ[k] B')
    (hg : g = mapSpec f'.toRingHom) (ι : C →ₐ[k] B)
    (s : M →+ Γ(G, ⊤)) (hs : HS (k := k) s) (z : C ⊗[k] M) :
    pullGlobal g G (PhiG ι s hs z) =
      PhiG (f'.comp ι) (pullSS g s) (pullS'_hs g f' hg s hs) z := by
  subst hg
  exact pull_PhiG' f' ι s hs z

end Gen2

section Coc
variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (action : AlgebraAction k H A)

noncomputable def idAct : H ⊗[k] A →ₐ[k] H ⊗[k] (H ⊗[k] A) :=
  Algebra.TensorProduct.map (AlgHom.id k H) action.coact

lemma idAct_tmul (h : H) (a : A) : idAct action (h ⊗ₜ[k] a) = h ⊗ₜ[k] action.coact a := by
  simp [idAct]

noncomputable def iota1 : H →ₐ[k] H ⊗[k] (H ⊗[k] A) :=
  (idAct action).comp (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := A))

lemma iota1_apply (h : H) : iota1 action h = h ⊗ₜ[k] (1 : H ⊗[k] A) := by
  simp [iota1, idAct_tmul]

variable (k H A) in
noncomputable abbrev iota2 : H →ₐ[k] H ⊗[k] (H ⊗[k] A) :=
  (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H ⊗[k] A)).comp
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := A))

variable (k H A) in
noncomputable abbrev iota3 : H →ₐ[k] H ⊗[k] (H ⊗[k] A) :=
  (mulTimesId k H A).comp (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := A))

variable (k H A M) in
lemma hs5 : HS (k := k) (sComp M (mulTimesIdSpec k H A ≫ proj k H A)) :=
  sComp_hs _ ((mulTimesId k H A).comp (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := A)))
    (by rw [mapSpec_comp]; rfl)

noncomputable def PhiT : H ⊗[k] (H ⊗[k] M) →+ Γ((pullback (mulTimesIdSpec k H A ≫ proj k H A)).obj
    (tilde (R := CommRingCat.of A) (ModuleCat.of A M)), ⊤) :=
  PhiG (iota1 action) (PhiG (iota2 k H A) (sComp M (mulTimesIdSpec k H A ≫ proj k H A)) (hs5 k H A M))
    (PhiG_hs _ _ _)

lemma PhiT_lhs (c : M →ₗ[k] H ⊗[k] M) (S : M →+ Γ((pullback (mulTimesIdSpec k H A ≫
    proj k H A)).obj (tilde (R := CommRingCat.of A) (ModuleCat.of A M)), ⊤)) (hS : HS (k := k) S)
    (hSv : ∀ v, S v = PhiG (iota2 k H A) (sComp M (mulTimesIdSpec k H A ≫ proj k H A))
      (hs5 k H A M) (c v)) (y : H ⊗[k] M) :
    PhiG (iota1 action) S hS y = PhiT action (TensorProduct.map LinearMap.id c y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul h v => simp only [PhiT, TensorProduct.map_tmul, PhiG_tmul, hSv, LinearMap.id_apply]

lemma PhiT_aux (X : H ⊗[k] H) (v : M) :
    scaleGlobal (Algebra.TensorProduct.assoc k k k H H A (X ⊗ₜ[k] (1 : A)))
      (sComp M (mulTimesIdSpec k H A ≫ proj k H A) v) =
    PhiT action (TensorProduct.assoc k H H M (X ⊗ₜ[k] v)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero, scaleGlobal_zero']
  | add y y' hy hy' => simp only [TensorProduct.add_tmul, map_add, scaleGlobal_add, hy, hy']
  | tmul x x' =>
    simp only [PhiT, TensorProduct.assoc_tmul, PhiG_tmul, ← scaleGlobal_mul,
      Algebra.TensorProduct.assoc_tmul]
    congr 1
    simp [Algebra.TensorProduct.tmul_mul_tmul, iota1_apply]

lemma PhiT_rhs (y : H ⊗[k] M) :
    PhiG (iota3 k H A) (sComp M (mulTimesIdSpec k H A ≫ proj k H A)) (hs5 k H A M) y =
      PhiT action (TensorProduct.assoc k H H M (TensorProduct.map Coalgebra.comul LinearMap.id y)) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul h v =>
    rw [PhiG_tmul, TensorProduct.map_tmul, LinearMap.id_apply, ← PhiT_aux]
    rfl

lemma pull23_PhiP (y : H ⊗[k] M) : pullGlobal (proj23 k H A) _ (PhiP k H A M y) =
    PhiG (iota2 k H A) (pullSS (proj23 k H A) (sP k H A M))
      (pullS'_hs _ (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H ⊗[k] A)) rfl _ sP_k) y :=
  pull_PhiG'' _ (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H ⊗[k] A)) rfl _ _ _ y

lemma pullTA_PhiP (y : H ⊗[k] M) : pullGlobal (idTimesAct action) _ (PhiP k H A M y) =
    PhiG (iota1 action) (pullSS (idTimesAct action) (sP k H A M))
      (pullS'_hs _ (idAct action) rfl _ sP_k) y :=
  pull_PhiG'' _ (idAct action) rfl _ _ _ y

lemma S4_pt (hPM : proj23 k H A ≫ proj k H A = mulTimesIdSpec k H A ≫ proj k H A) (w : M) :
    appS ((pullbackCongr hPM).hom.app _)
      (appS ((pullbackComp (proj23 k H A) (proj k H A)).hom.app _)
        (pullSS (proj23 k H A) (sP k H A M))) w =
    sComp M (mulTimesIdSpec k H A ≫ proj k H A) w :=
  gen_pt2 _ _ _ hPM (fun x => tildeGlobal (A := A) x) (sP k H A M) (fun _ => rfl) _ (fun _ => rfl) w

end Coc
end OMA.Aux241754

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct

section Coc2
variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (action : AlgebraAction k H A)
  (L : (pullback (act action)).obj (tilde (R := CommRingCat.of A) (ModuleCat.of A M)) ≅
    (pullback (proj k H A)).obj (tilde (R := CommRingCat.of A) (ModuleCat.of A M)))
  (c : M →ₗ[k] H ⊗[k] M)

lemma rhs_eval (hc : ∀ m, L.hom.app ⊤ (tQ action m) = PhiP k H A M (c m))
    (hAA : idTimesAct action ≫ act action = mulTimesIdSpec k H A ≫ act action) (m : M) :
    ((pullbackCongr hAA).hom.app _ ≫
      (pullIsoAlong (mulTimesIdSpec k H A) L).hom).app ⊤
      (pullGlobal (idTimesAct action ≫ act action) _ (tildeGlobal (A := A) m)) =
    PhiT action (TensorProduct.assoc k H H M (TensorProduct.map Coalgebra.comul LinearMap.id
      (c m))) := by
  rw [Hom.comp_app, ConcreteCategory.comp_apply, pullGlobal_congr, pullIso_eval]
  have hc' := hc m
  change L.hom.app ⊤ (pullGlobal (act action) _ (tildeGlobal (A := A) m)) = _ at hc'
  rw [hc', PhiP, pull_PhiG', PhiG_app', ← PhiT_rhs]
  apply PhiG_congr_s
  intro v
  rw [appS_apply]
  exact pullGlobal_comp _ _ _ _

lemma T3_val (hc : ∀ m, L.hom.app ⊤ (tQ action m) = PhiP k H A M (c m))
    (v : M) :
    (pullIsoAlong (proj23 k H A) L).hom.app ⊤
      (pullSS (proj23 k H A ≫ act action) (tGh A M) v) =
    PhiG (iota2 k H A) (appS ((pullbackComp (proj23 k H A) (proj k H A)).hom.app _)
      (pullSS (proj23 k H A) (sP k H A M)))
      (appS_hs _ _ (pullS'_hs _ (Algebra.TensorProduct.includeRight (R := k) (A := H)
        (B := H ⊗[k] A)) rfl _ sP_k)) (c v) := by
  rw [pullSS_apply, tGh_apply, pullIso_eval]
  have hc'' := hc v
  change L.hom.app ⊤ (pullGlobal (act action) _ (tildeGlobal (A := A) v)) = _ at hc''
  rw [hc'', pull23_PhiP]
  exact PhiG_app' _ _ _ _ _

lemma T1_val (hc : ∀ m, L.hom.app ⊤ (tQ action m) = PhiP k H A M (c m))
    (m : M) :
    (pullIsoAlong (idTimesAct action) L).hom.app ⊤
      (pullGlobal (idTimesAct action ≫ act action) _ (tildeGlobal (A := A) m)) =
    PhiG (iota1 action) (appS ((pullbackComp (idTimesAct action) (proj k H A)).hom.app _)
      (pullSS (idTimesAct action) (sP k H A M)))
      (appS_hs _ _ (pullS'_hs _ (idAct action)
        rfl _ sP_k)) (c m) := by
  rw [pullIso_eval]
  have hc' := hc m
  change L.hom.app ⊤ (pullGlobal (act action) _ (tildeGlobal (A := A) m)) = _ at hc'
  rw [hc', pullTA_PhiP]
  exact PhiG_app' _ _ _ _ _

lemma S4_val (hc : ∀ m, L.hom.app ⊤ (tQ action m) = PhiP k H A M (c m))
    (hPA : idTimesAct action ≫ proj k H A = proj23 k H A ≫ act action)
    (hPM : proj23 k H A ≫ proj k H A = mulTimesIdSpec k H A ≫ proj k H A) (v : M) :
    appS ((pullbackCongr hPM).hom.app _) (appS (pullIsoAlong (proj23 k H A) L).hom
      (appS ((pullbackCongr hPA).hom.app _) (appS ((pullbackComp (idTimesAct action)
        (proj k H A)).hom.app _) (pullSS (idTimesAct action) (sP k H A M))))) v =
    PhiG (iota2 k H A) (sComp M (mulTimesIdSpec k H A ≫ proj k H A)) (hs5 k H A M) (c v) := by
  rw [appS_apply, appS_apply, gen_pt2 _ _ _ hPA (fun x => tildeGlobal (A := A) x) (sP k H A M)
    (fun _ => rfl) (pullSS (proj23 k H A ≫ act action) (tGh A M)) (fun _ => rfl) v, T3_val action L c hc]
  refine (PhiG_app' _ _ _ _ _).trans ?_
  apply PhiG_congr_s
  exact S4_pt hPM

lemma lhs_eval (hc : ∀ m, L.hom.app ⊤ (tQ action m) = PhiP k H A M (c m))
    (hPA : idTimesAct action ≫ proj k H A = proj23 k H A ≫ act action)
    (hPM : proj23 k H A ≫ proj k H A = mulTimesIdSpec k H A ≫ proj k H A) (m : M) :
    ((pullIsoAlong (idTimesAct action) L).hom ≫
      (pullbackCongr hPA).hom.app _ ≫
      (pullIsoAlong (proj23 k H A) L).hom ≫
      (pullbackCongr hPM).hom.app _).app ⊤
      (pullGlobal (idTimesAct action ≫ act action) _ (tildeGlobal (A := A) m)) =
    PhiT action (TensorProduct.map LinearMap.id c (c m)) :=
  (chain4 _ _ _ _ _ _ _ _ _ (T1_val action L c hc m) (PhiG_app' _ _ _ _ _) (PhiG_app' _ _ _ _ _)
    (PhiG_app' _ _ _ _ _)).trans
    (PhiT_lhs action c _ _ (S4_val action L c hc hPA hPM) _)

end Coc2
end OMA.Aux241754

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct

section Rev
variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (action : AlgebraAction k H A)

variable (k H A M) in
noncomputable def omegaP : (pullback (proj k H A)).obj (tilde (R := CommRingCat.of A)
    (ModuleCat.of A M)) ⟶ tilde (R := CommRingCat.of (H ⊗[k] A)) (ModuleCat.of (H ⊗[k] A) (H ⊗[k] M)) :=
  pullLift (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := A)).toRingHom
    { toFun := fun v => tildeGlobal (A := H ⊗[k] A) ((1 : H) ⊗ₜ[k] v)
      map_zero' := by rw [TensorProduct.tmul_zero, TG_zero]
      map_add' := fun v w => by rw [TensorProduct.tmul_add, TG_add] } (by
    intro a m
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← TG_smul]
    congr 1
    simp)

lemma omegaP_sP (v : M) : (omegaP k H A M).app ⊤ (sP k H A M v) =
    tildeGlobal (A := H ⊗[k] A) ((1 : H) ⊗ₜ[k] v) :=
  pullLift_spec _ _ _ v

lemma omegaP_PhiP (y : H ⊗[k] M) : (omegaP k H A M).app ⊤ (PhiP k H A M y) =
    tildeGlobal (A := H ⊗[k] A) y := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, TG_zero]
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', TG_add]
  | tmul h v =>
    rw [PhiP, PhiG_tmul, scaleGlobal_app, omegaP_sP, ← TG_smul]
    congr 1
    simp

lemma PhiP_injective : Function.Injective (PhiP k H A M) := by
  intro y y' h
  apply (TG_bijective (A := H ⊗[k] A) (M := H ⊗[k] M)).1
  rw [← omegaP_PhiP, ← omegaP_PhiP, h]

lemma PhiP_surjective : Function.Surjective (PhiP k H A M) := by
  obtain ⟨Θ, hΘ⟩ := tilde_lift (N := (pullback (proj k H A)).obj (tilde (R := CommRingCat.of A)
    (ModuleCat.of A M))) (A := H ⊗[k] A) (M := H ⊗[k] M) (PhiP k H A M) (fun a y => PhiP_smul a y)
  have hid : omegaP k H A M ≫ Θ = 𝟙 _ := by
    apply pullTilde_ext
    intro v
    show Θ.app ⊤ ((omegaP k H A M).app ⊤ (sP k H A M v)) = sP k H A M v
    rw [omegaP_sP, hΘ, PhiP, PhiG_tmul, Algebra.TensorProduct.includeLeft_apply,
      ← Algebra.TensorProduct.one_def, scaleGlobal_one]
  intro x
  obtain ⟨y, hy⟩ := (TG_bijective (A := H ⊗[k] A) (M := H ⊗[k] M)).2 ((omegaP k H A M).app ⊤ x)
  refine ⟨y, ?_⟩
  rw [← hΘ, hy]
  change ((omegaP k H A M ≫ Θ).app ⊤) x = x
  rw [hid]
  rfl

end Rev
end OMA.Aux241754

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct

lemma iso_app_leftInv {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G) :
    Function.LeftInverse (e.inv.app ⊤) (e.hom.app ⊤) := fun x => by
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, e.hom_inv_id]
  rfl

lemma congrLift_spec {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {M : Type u}
    [AddCommGroup M] [Module A M] {G : (affineSpec B).Modules} (g : M →+ Γ(G, ⊤))
    (hg : ∀ (a : A) (m : M), g (a • m) = scaleGlobal (f a) (g m))
    (q : affineSpec B ⟶ affineSpec A) (hq : q = mapSpec f) (m : M) :
    ((pullbackCongr hq).hom.app _ ≫ pullLift f g hg).app ⊤
      (pullGlobal q _ (tildeGlobal (A := A) m)) = g m := by
  rw [Hom.comp_app, ConcreteCategory.comp_apply, pullGlobal_congr, pullLift_spec]

lemma congrLift_spec2 {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {M : Type u}
    [AddCommGroup M] [Module A M] {G : (affineSpec B).Modules} (g : M →+ Γ(G, ⊤))
    (hg : ∀ (a : A) (m : M), g (a • m) = scaleGlobal (f a) (g m))
    (q : affineSpec B ⟶ affineSpec A) (hq : q = mapSpec f)
    (s : M →+ Γ((pullback q).obj (tilde (R := CommRingCat.of A) (ModuleCat.of A M)), ⊤))
    (hs : ∀ v, s v = pullGlobal q _ (tildeGlobal (A := A) v)) (m : M) :
    ((pullbackCongr hq).hom.app _ ≫ pullLift f g hg).app ⊤ (s m) = g m := by
  rw [hs]
  exact congrLift_spec f g hg q hq m

lemma omega_gen {k C B M N : Type u} [Field k] [CommRing C] [Algebra k C] [CommRing B] [Algebra k B]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module B N] {G : (affineSpec B).Modules}
    (ω : G ⟶ tilde (R := CommRingCat.of B) (ModuleCat.of B N)) (ι : C →ₐ[k] B)
    (s : M →+ Γ(G, ⊤)) (hs : HS (k := k) s) (Ψ : C ⊗[k] M →+ N) (j : M → N)
    (hω : ∀ v, ω.app ⊤ (s v) = tildeGlobal (A := B) (j v))
    (hΨ : ∀ c v, Ψ (c ⊗ₜ[k] v) = ι c • j v) (z : C ⊗[k] M) :
    ω.app ⊤ (PhiG ι s hs z) = tildeGlobal (A := B) (Ψ z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, TG_zero]
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, TG_add]
  | tmul c v => rw [PhiG_tmul, scaleGlobal_app, hω, ← TG_smul, hΨ]

lemma omega_genT {k C C' B M : Type u} [Field k] [CommRing C] [Algebra k C] [CommRing C']
    [Algebra k C'] [CommRing B] [Algebra k B]
    [AddCommGroup M] [Module k M] [Module B (C ⊗[k] (C' ⊗[k] M))] {G : (affineSpec B).Modules}
    (ω : G ⟶ tilde (R := CommRingCat.of B) (ModuleCat.of B (C ⊗[k] (C' ⊗[k] M))))
    (ι : C →ₐ[k] B)
    (s : C' ⊗[k] M →+ Γ(G, ⊤)) (hs : HS (k := k) s) (j : C' ⊗[k] M → C ⊗[k] (C' ⊗[k] M))
    (hω : ∀ v, ω.app ⊤ (s v) = tildeGlobal (A := B) (j v))
    (hΨ : ∀ c v, c ⊗ₜ[k] v = ι c • j v) (z : C ⊗[k] (C' ⊗[k] M)) :
    ω.app ⊤ (PhiG ι s hs z) = tildeGlobal (A := B) z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, TG_zero]
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', TG_add]
  | tmul c v => rw [PhiG_tmul, scaleGlobal_app, hω, ← TG_smul, hΨ]

section Alg2
variable {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [Module k M]

lemma counit_aux (X : H ⊗[k] H) (v : M) :
    TensorProduct.lid k (H ⊗[k] M) (TensorProduct.map Coalgebra.counit LinearMap.id
      (TensorProduct.assoc k H H M (X ⊗ₜ[k] v))) =
    (TensorProduct.lid k H (TensorProduct.map Coalgebra.counit LinearMap.id X)) ⊗ₜ[k] v := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [TensorProduct.add_tmul, map_add, hy, hy']
  | tmul x x' => simp [TensorProduct.smul_tmul']

lemma counit_from_coassoc (c : M →ₗ[k] H ⊗[k] M)
    (hco : ∀ v, TensorProduct.map LinearMap.id c (c v) =
      TensorProduct.assoc k H H M (TensorProduct.map Coalgebra.comul LinearMap.id (c v))) (m : M) :
    c (TensorProduct.lid k M (TensorProduct.map Coalgebra.counit LinearMap.id (c m))) = c m := by
  have e1 : ∀ y : H ⊗[k] M, TensorProduct.lid k (H ⊗[k] M) (TensorProduct.map Coalgebra.counit
      LinearMap.id (TensorProduct.map LinearMap.id c y)) =
      c (TensorProduct.lid k M (TensorProduct.map Coalgebra.counit LinearMap.id y)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul h v => simp
  have e2 : ∀ y : H ⊗[k] M, TensorProduct.lid k (H ⊗[k] M) (TensorProduct.map Coalgebra.counit
      LinearMap.id (TensorProduct.assoc k H H M (TensorProduct.map Coalgebra.comul LinearMap.id y))) =
      y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul h v =>
      rw [TensorProduct.map_tmul, counit_aux]
      congr 1
      have := Coalgebra.rTensor_counit_comul (R := k) h
      simp only [LinearMap.rTensor] at this
      rw [this]
      simp
  rw [← e1, hco, e2]

end Alg2

section Rev2
variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (action : AlgebraAction k H A)

lemma tQ_injective : Function.Injective (tQ action (M := M)) := by
  let εA : H ⊗[k] A →ₐ[k] A := (Algebra.TensorProduct.lid k A).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k A))
  letI : Module (H ⊗[k] A) M := Module.compHom M εA.toRingHom
  obtain ⟨ω, hω⟩ := pullTilde_lift (M := M)
    (G := tilde (R := CommRingCat.of (H ⊗[k] A)) (ModuleCat.of (H ⊗[k] A) M))
    action.coact.toRingHom (tGh (H ⊗[k] A) M) (by
      intro a m
      rw [tGh_apply, tGh_apply, ← TG_smul]
      congr 1
      show a • m = εA (action.coact a) • m
      rw [show εA (action.coact a) = a from congrArg (fun f => f a) action.counit])
  intro m m' h
  apply (TG_bijective (A := H ⊗[k] A) (M := M)).1
  rw [← tGh_apply, ← tGh_apply, ← hω m, ← hω m']
  exact congrArg (ω.app ⊤) h

end Rev2
end OMA.Aux241754

namespace OMA.Aux241754
open AlgebraicGeometry CategoryTheory Scheme.Modules OMA.S_mo_241754
open scoped TensorProduct

section Fin
variable {k H A M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (action : AlgebraAction k H A)

variable (k H A) in
noncomputable abbrev f5 : A →ₐ[k] H ⊗[k] (H ⊗[k] A) :=
  (mulTimesId k H A).comp (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := A))

variable (k H A) in
lemma hg5 : mulTimesIdSpec k H A ≫ proj k H A = mapSpec (f5 k H A).toRingHom := by
  rw [mapSpec_comp]; rfl

variable (k H A M) in
noncomputable def jT : M →+ Γ(tilde (R := CommRingCat.of (H ⊗[k] (H ⊗[k] A)))
    (ModuleCat.of (H ⊗[k] (H ⊗[k] A)) (H ⊗[k] (H ⊗[k] M))), ⊤) where
  toFun v := tildeGlobal (A := H ⊗[k] (H ⊗[k] A)) ((1 : H) ⊗ₜ[k] ((1 : H) ⊗ₜ[k] v))
  map_zero' := by rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, TG_zero]
  map_add' v w := by rw [TensorProduct.tmul_add, TensorProduct.tmul_add, TG_add]

lemma jT_smul (a : A) (v : M) : jT k H A M (a • v) = scaleGlobal ((f5 k H A).toRingHom a) (jT k H A M v) := by
  show tildeGlobal _ = scaleGlobal _ (tildeGlobal _)
  rw [← TG_smul]
  congr 1
  simp [mulTimesId, Algebra.TensorProduct.one_def]

variable (k H A M) in
noncomputable def omegaT : (pullback (mulTimesIdSpec k H A ≫ proj k H A)).obj
    (tilde (R := CommRingCat.of A) (ModuleCat.of A M)) ⟶ tilde (R := CommRingCat.of (H ⊗[k] (H ⊗[k] A)))
    (ModuleCat.of (H ⊗[k] (H ⊗[k] A)) (H ⊗[k] (H ⊗[k] M))) :=
  (pullbackCongr (hg5 k H A)).hom.app _ ≫ pullLift (f5 k H A).toRingHom (jT k H A M) jT_smul

lemma omegaT_s5 (v : M) : (omegaT k H A M).app ⊤ (sComp M (mulTimesIdSpec k H A ≫ proj k H A) v) =
    tildeGlobal (A := H ⊗[k] (H ⊗[k] A)) ((1 : H) ⊗ₜ[k] ((1 : H) ⊗ₜ[k] v)) :=
  congrLift_spec2 _ _ _ _ (hg5 k H A) _ (fun w => sComp_apply _ w) v

lemma omegaT_inner (z : H ⊗[k] M) : (omegaT k H A M).app ⊤ (PhiG (iota2 k H A)
    (sComp M (mulTimesIdSpec k H A ≫ proj k H A)) (hs5 k H A M) z) =
    tildeGlobal (A := H ⊗[k] (H ⊗[k] A)) ((1 : H) ⊗ₜ[k] z) :=
  omega_gen (omegaT k H A M) (iota2 k H A) _ (hs5 k H A M)
    (TensorProduct.mk k H (H ⊗[k] M) 1).toAddMonoidHom
    (fun v => (1 : H) ⊗ₜ[k] ((1 : H) ⊗ₜ[k] v)) omegaT_s5 (fun h v => by simp) z

lemma iota1_smul (h : H) (z : H ⊗[k] M) :
    h ⊗ₜ[k] z = (iota1 action h) • ((1 : H) ⊗ₜ[k] z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => rw [TensorProduct.tmul_add, hy, hy', TensorProduct.tmul_add, smul_add]
  | tmul h' v => simp [iota1_apply]

lemma omegaT_PhiT' (y : H ⊗[k] (H ⊗[k] M)) :
    (omegaT k H A M).app ⊤ (PhiG (iota1 action) (PhiG (iota2 k H A)
    (sComp M (mulTimesIdSpec k H A ≫ proj k H A)) (hs5 k H A M)) (PhiG_hs _ _ _) y) =
    tildeGlobal (A := H ⊗[k] (H ⊗[k] A)) y :=
  omega_genT (omegaT k H A M) (iota1 action) _ _ (fun z => (1 : H) ⊗ₜ[k] z) omegaT_inner
    (fun h z => iota1_smul action h z) y

lemma PhiT_eq : PhiT action (M := M) = PhiG (iota1 action) (PhiG (iota2 k H A)
    (sComp M (mulTimesIdSpec k H A ≫ proj k H A)) (hs5 k H A M)) (PhiG_hs _ _ _) := rfl

lemma PhiT_injective : Function.Injective (PhiT action (M := M)) := by
  intro y y' h
  have h' : PhiG (iota1 action) (PhiG (iota2 k H A)
      (sComp M (mulTimesIdSpec k H A ≫ proj k H A)) (hs5 k H A M)) (PhiG_hs _ _ _) y =
      PhiG (iota1 action) (PhiG (iota2 k H A)
      (sComp M (mulTimesIdSpec k H A ≫ proj k H A)) (hs5 k H A M)) (PhiG_hs _ _ _) y' := by
    rw [← PhiT_eq]; exact h
  exact (TG_bijective (A := H ⊗[k] (H ⊗[k] A)) (M := H ⊗[k] (H ⊗[k] M))).1
    ((omegaT_PhiT' action y).symm.trans ((congrArg ((omegaT k H A M).app ⊤) h').trans
      (omegaT_PhiT' action y')))

section RevS
variable {action} (e : EquivariantSheafStructure action (tilde (R := CommRingCat.of A) (ModuleCat.of A M)))

noncomputable def cE (m : M) : H ⊗[k] M :=
  Classical.choose (PhiP_surjective (e.linearization.hom.app ⊤ (tQ action m)))

lemma cE_spec (m : M) : PhiP k H A M (cE e m) = e.linearization.hom.app ⊤ (tQ action m) :=
  Classical.choose_spec (PhiP_surjective (e.linearization.hom.app ⊤ (tQ action m)))

noncomputable def cL : M →ₗ[k] H ⊗[k] M where
  toFun := cE e
  map_add' m m' := PhiP_injective (by
    rw [map_add, cE_spec, cE_spec, cE_spec, map_add (tQ action), map_add])
  map_smul' r m := PhiP_injective (by
    rw [RingHom.id_apply, cE_spec, tQ_k, scaleGlobal_app, ← cE_spec, ← PhiP_smul, algebraMap_smul])

lemma cL_spec (m : M) : e.linearization.hom.app ⊤ (tQ action m) = PhiP k H A M (cL e m) :=
  (cE_spec e m).symm

lemma cL_compatible (a : A) (m : M) :
    cL e (a • m) = tensorScalar (action.coact a ⊗ₜ[k] cL e m) := PhiP_injective (by
  rw [tensorScalar_eq, PhiP_smul, ← cL_spec, ← cL_spec, tQ_smul, scaleGlobal_app])

lemma cL_coassoc (m : M) : TensorProduct.map LinearMap.id (cL e) (cL e m) =
    TensorProduct.assoc k H H M (TensorProduct.map Coalgebra.comul LinearMap.id (cL e m)) := by
  have key := congrArg (fun φ => φ.app ⊤ (pullGlobal (idTimesAct action ≫ act action) _
    (tildeGlobal (A := A) m))) e.cocycle
  exact PhiT_injective action ((lhs_eval action e.linearization (cL e) (cL_spec e) (projAct action)
    projMul m).symm.trans (key.trans (rhs_eval action e.linearization (cL e) (cL_spec e)
      (actAssoc action) m)))

lemma cL_injective : Function.Injective (cL e) := by
  intro m m' h
  apply tQ_injective action
  apply (iso_app_leftInv e.linearization).injective
  rw [cL_spec, cL_spec, h]

lemma cL_counit (m : M) :
    TensorProduct.lid k M (TensorProduct.map Coalgebra.counit LinearMap.id (cL e m)) = m :=
  cL_injective e (counit_from_coassoc (cL e) (cL_coassoc e) m)

noncomputable def rhoE : RationalModuleStructure action M :=
  ⟨cL e, cL_counit e, cL_coassoc e, cL_compatible e⟩

end RevS

noncomputable def eqS (r : RationalModuleStructure action M) :
    EquivariantSheafStructure action (tilde (R := CommRingCat.of A) (ModuleCat.of A M)) :=
  ⟨linR r, pullTilde_ext' _ _ _ (fun m =>
    (lhs_eval action (linR r) r.coact (phiR_spec r) (projAct action) projMul m).trans
      ((congrArg (PhiT action) (r.coassoc m)).trans
        (rhs_eval action (linR r) r.coact (phiR_spec r) (actAssoc action) m).symm))⟩

lemma rms_ext (r r' : RationalModuleStructure action M) (h : r.coact = r'.coact) : r = r' := by
  cases r; cases r'; cases h; rfl

noncomputable def theEquiv : RationalModuleStructure action M ≃
    EquivariantSheafStructure action (tilde (R := CommRingCat.of A) (ModuleCat.of A M)) where
  toFun := eqS action
  invFun := rhoE
  left_inv r := rms_ext action _ _ (LinearMap.ext fun m => PhiP_injective
    ((cE_spec (eqS action r) m).trans (phiR_spec r m)))
  right_inv e := by
    obtain ⟨lin, coc⟩ := e
    have h : linR (rhoE ⟨lin, coc⟩) = lin := Iso.ext (pullTilde_ext _ _ _ (fun m =>
      (phiR_spec (rhoE ⟨lin, coc⟩) m).trans (cE_spec ⟨lin, coc⟩ m)))
    show (⟨linR (rhoE ⟨lin, coc⟩), _⟩ : EquivariantSheafStructure action _) = ⟨lin, coc⟩
    congr 1

lemma theMatches (r : RationalModuleStructure action M) :
    MatchesCoaction action r (theEquiv action r) := by
  intro m n h v hm
  refine (phiR_spec r m).trans ?_
  rw [hm, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [PhiP, PhiG_tmul]
  rfl

end Fin
end OMA.Aux241754

theorem OMA.solution : type_of% @OMA.S_mo_241754.main := by
  intro k H A M _ _ _ _ _ _ _ _ _ action
  exact @Exists.intro _ _ (@OMA.Aux241754.theEquiv k H A M _ _ _ _ _ _ _
    (Module.compHom M (algebraMap k A)) (IsScalarTower.of_compHom k A M) action)
    (@OMA.Aux241754.theMatches k H A M _ _ _ _ _ _ _
    (Module.compHom M (algebraMap k A)) (IsScalarTower.of_compHom k A M) action)

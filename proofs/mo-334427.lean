import OMAStatements.S_mo_334427

namespace OMA.P_mo_334427

open CategoryTheory
open CategoryTheory.Limits
open OMA.S_mo_334427

universe u v

section Common

/-- Wrapper around `Shrink.{u} R` used to transfer `R`- and `k`-module structures to universe `u`
without polluting global instances on `Shrink`. -/
structure n (R : Type (u + 1)) [Small.{u} R] where
  val : Shrink.{u} R

namespace n

variable {k : Type u} [Field k] {R : Type (u + 1)} [Ring R] [Algebra k R] [Small.{u} R]

noncomputable def equiv : n.{u} R ≃ R :=
  ⟨fun s => (equivShrink R).symm s.val, fun r => ⟨equivShrink R r⟩,
    fun ⟨s⟩ => by simp, fun r => by simp⟩

noncomputable instance : AddCommGroup (n.{u} R) :=
  Equiv.addCommGroup (equiv (R := R))

@[simp]
lemma equiv_zero : equiv (0 : n.{u} R) = 0 := by
  change (equiv (R := R)) ((equiv (R := R)).symm 0) = 0
  exact (equiv (R := R)).apply_symm_apply 0

@[simp]
lemma equiv_add (x y : n.{u} R) : equiv (x + y) = equiv x + equiv y := by
  change (equiv (R := R)) ((equiv (R := R)).symm (equiv x + equiv y)) = equiv x + equiv y
  exact (equiv (R := R)).apply_symm_apply _

noncomputable instance : Module k (n.{u} R) where
  smul c s := equiv.symm (algebraMap k R c * equiv s)
  one_smul s := by
    apply equiv.injective
    change equiv (equiv.symm (algebraMap k R 1 * equiv s)) = equiv s
    simp
  mul_smul c₁ c₂ s := by
    apply equiv.injective
    change equiv (equiv.symm (algebraMap k R (c₁ * c₂) * equiv s)) =
      equiv (equiv.symm (algebraMap k R c₁ * equiv (equiv.symm (algebraMap k R c₂ * equiv s))))
    simp [map_mul, mul_assoc]
  smul_zero c := by
    apply equiv.injective
    change equiv (equiv.symm (algebraMap k R c * equiv 0)) = equiv 0
    simp
  smul_add c s₁ s₂ := by
    apply equiv.injective
    change equiv (equiv.symm (algebraMap k R c * equiv (s₁ + s₂))) =
      equiv (equiv.symm (algebraMap k R c * equiv s₁) + equiv.symm (algebraMap k R c * equiv s₂))
    simp [mul_add]
  add_smul c₁ c₂ s := by
    apply equiv.injective
    change equiv (equiv.symm (algebraMap k R (c₁ + c₂) * equiv s)) =
      equiv (equiv.symm (algebraMap k R c₁ * equiv s) + equiv.symm (algebraMap k R c₂ * equiv s))
    simp [map_add, add_mul]
  zero_smul s := by
    apply equiv.injective
    change equiv (equiv.symm (algebraMap k R 0 * equiv s)) = equiv 0
    simp

noncomputable instance : Module R (n.{u} R) where
  smul r s := equiv.symm (r * equiv s)
  one_smul s := by
    apply equiv.injective
    change equiv (equiv.symm (1 * equiv s)) = equiv s
    simp
  mul_smul r₁ r₂ s := by
    apply equiv.injective
    change equiv (equiv.symm ((r₁ * r₂) * equiv s)) =
      equiv (equiv.symm (r₁ * equiv (equiv.symm (r₂ * equiv s))))
    simp [mul_assoc]
  smul_zero r := by
    apply equiv.injective
    change equiv (equiv.symm (r * equiv 0)) = equiv 0
    simp
  smul_add r s₁ s₂ := by
    apply equiv.injective
    change equiv (equiv.symm (r * equiv (s₁ + s₂))) =
      equiv (equiv.symm (r * equiv s₁) + equiv.symm (r * equiv s₂))
    simp [mul_add]
  add_smul r₁ r₂ s := by
    apply equiv.injective
    change equiv (equiv.symm ((r₁ + r₂) * equiv s)) =
      equiv (equiv.symm (r₁ * equiv s) + equiv.symm (r₂ * equiv s))
    simp [add_mul]
  zero_smul s := by
    apply equiv.injective
    change equiv (equiv.symm (0 * equiv s)) = equiv 0
    simp

@[simp]
lemma equiv_smul_k (c : k) (s : n.{u} R) :
    equiv (c • s) = algebraMap k R c * equiv s :=
  equiv.apply_symm_apply _

@[simp]
lemma equiv_smul_R (r : R) (s : n.{u} R) :
    equiv (r • s) = r * equiv s :=
  equiv.apply_symm_apply _

instance : SMulCommClass R k (n.{u} R) where
  smul_comm r c s := by
    apply equiv.injective
    simp only [equiv_smul_R, equiv_smul_k]
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc]

instance : SMulCommClass k R (n.{u} R) :=
  SMulCommClass.symm R k (n.{u} R)

end n

/-- Extension of scalars from `ModuleCat.{u} k` to `ModuleCat.{u} R` for a `u`-small
`k`-algebra `R : Type (u + 1)`, defined via `n R ⊗[k] M`. -/
noncomputable def ae {k : Type u} [Field k]
    (R : Type (u + 1)) [Ring R] [Algebra k R] [Small.{u} R] :
    ModuleCat.{u} k ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (TensorProduct k (n.{u} R) M)
  map {M N} f := ModuleCat.ofHom
    { toFun := TensorProduct.map (LinearMap.id : n.{u} R →ₗ[k] _) f.hom
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => by
        refine TensorProduct.induction_on x ?_ ?_ ?_
        · simp
        · intro s m
          change TensorProduct.map LinearMap.id f.hom ((r • s) ⊗ₜ[k] m) =
            r • TensorProduct.map LinearMap.id f.hom (s ⊗ₜ[k] m)
          simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
          exact (TensorProduct.smul_tmul' r s (f.hom m)).symm
        · intro a b ha hb
          simp only [smul_add, map_add, ha, hb] }
  map_id M := by
    ext x
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · simp
    · intro s m
      rfl
    · intro a b ha hb
      simp only [map_add, ha, hb]
  map_comp {M N P} f g := by
    ext x
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · simp
    · intro s m
      rfl
    · intro a b ha hb
      simp only [map_add, ha, hb]

/-- For a `u`-small `k`-algebra `R : Type (u + 1)`, `ae R` is left adjoint to
`ModuleCat.restrictScalars (algebraMap k R)`. -/
noncomputable def ap {k : Type u} [Field k]
    (R : Type (u + 1)) [Ring R] [Algebra k R] [Small.{u} R] :
    ae.{u} (k := k) R ⊣ ModuleCat.restrictScalars.{u} (algebraMap k R) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        { toFun := fun g =>
            ModuleCat.ofHom (X := M)
              (Y := (ModuleCat.restrictScalars.{u} (algebraMap k R)).obj N)
              { toFun := fun m => g (n.equiv.symm (1 : R) ⊗ₜ[k] m)
                map_add' := fun m₁ m₂ => by
                  let t₁ : (ae.{u} (k := k) R).obj M :=
                    n.equiv.symm (1 : R) ⊗ₜ[k] m₁
                  let t₂ : (ae.{u} (k := k) R).obj M :=
                    n.equiv.symm (1 : R) ⊗ₜ[k] m₂
                  have htmul :
                      (n.equiv.symm (1 : R) ⊗ₜ[k] (m₁ + m₂) :
                        (ae.{u} (k := k) R).obj M) = t₁ + t₂ :=
                    TensorProduct.tmul_add _ m₁ m₂
                  exact (congrArg g.hom htmul).trans (g.hom.map_add t₁ t₂)
                map_smul' := fun c m => by
                  let t : (ae.{u} (k := k) R).obj M :=
                    n.equiv.symm (1 : R) ⊗ₜ[k] m
                  have hsmul : g.hom ((algebraMap k R c) • t) =
                      (algebraMap k R c) • g.hom t := g.hom.map_smul _ _
                  change g.hom (n.equiv.symm (1 : R) ⊗ₜ[k] (c • m)) =
                    (algebraMap k R c) • g.hom t
                  rw [← hsmul]
                  congr 1
                  rw [← TensorProduct.smul_tmul]
                  rfl }
          invFun := fun h =>
            let bilin : n.{u} R →ₗ[k] M →ₗ[k]
                (ModuleCat.restrictScalars.{u} (algebraMap k R)).obj N :=
              { toFun := fun s =>
                  { toFun := fun m => n.equiv s • h m
                    map_add' := fun m₁ m₂ => by rw [map_add, smul_add]
                    map_smul' := fun c m => by
                      have hc : h (c • m) = (algebraMap k R c) • h m := h.hom.map_smul c m
                      change n.equiv s • h (c • m) =
                        (algebraMap k R c) • (n.equiv s • h m)
                      rw [hc, smul_smul, smul_smul, Algebra.commutes] }
                map_add' := fun s₁ s₂ => by
                  ext m
                  change n.equiv (s₁ + s₂) • h m =
                    n.equiv s₁ • h m + n.equiv s₂ • h m
                  rw [n.equiv_add, add_smul]
                map_smul' := fun c s => by
                  ext m
                  change n.equiv (c • s) • h m =
                    (algebraMap k R c) • (n.equiv s • h m)
                  rw [n.equiv_smul_k, mul_smul] }
            let lifted := TensorProduct.lift bilin
            ModuleCat.ofHom
              { toFun := fun x => lifted x
                map_add' := fun x y => map_add lifted x y
                map_smul' := fun r x => by
                  refine TensorProduct.induction_on x ?_ ?_ ?_
                  · change lifted (r • (0 : TensorProduct k (n.{u} R) M)) =
                      r • (lifted 0 : N)
                    rw [smul_zero, map_zero]
                    exact (smul_zero r).symm
                  · intro s m
                    change lifted ((r • s) ⊗ₜ[k] m) = r • lifted (s ⊗ₜ[k] m)
                    change n.equiv (r • s) • h m = r • (n.equiv s • h m)
                    rw [n.equiv_smul_R, mul_smul]
                  · intro a b ha hb
                    change lifted (r • (a + b)) = r • lifted (a + b)
                    rw [smul_add, map_add, map_add, smul_add]
                    exact congrArg₂ (· + ·) ha hb }
          left_inv := fun g => by
            ext x
            refine TensorProduct.induction_on x ?_ ?_ ?_
            · simp
            · intro s m
              let t : (ae.{u} (k := k) R).obj M :=
                n.equiv.symm (1 : R) ⊗ₜ[k] m
              have hsmul : g.hom (n.equiv s • t) =
                  n.equiv s • g.hom t := g.hom.map_smul _ _
              change n.equiv s • g.hom t = g.hom (s ⊗ₜ[k] m)
              rw [← hsmul]
              congr 1
              change (n.equiv s • n.equiv.symm (1 : R)) ⊗ₜ[k] m = s ⊗ₜ[k] m
              congr 1
              apply n.equiv.injective
              simp
            · intro a b ha hb
              exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm)
          right_inv := fun h => by
            ext m
            change n.equiv (n.equiv.symm (1 : R)) • h m = h m
            simp }
      homEquiv_naturality_left_symm := fun {M' M N} f h => by
        ext x
        refine TensorProduct.induction_on x ?_ ?_ ?_
        · exact (map_zero _).trans (map_zero _).symm
        · intro s m
          rfl
        · intro a b ha hb
          exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm)
      homEquiv_naturality_right := fun {M N N'} g h => by
        ext m
        rfl }

/-- The canonical isomorphism `comparisonFunctor F ⋙ restrictScalars (algebraMap k (End F)) ≅ F`. -/
noncomputable def ag {k : Type u} [Field k]
    {C : Type (u + 1)} [Category.{u} C]
    (F : C ⥤ ModuleCat.{u} k) :
    comparisonFunctor F ⋙ ModuleCat.restrictScalars.{u} (algebraMap k (End F)) ≅ F :=
  NatIso.ofComponents
    (fun X =>
      let UObj := (ModuleCat.restrictScalars.{u} (algebraMap k (End F))).obj
        ((comparisonFunctor F).obj X)
      { hom :=
          ModuleCat.ofHom (X := UObj) (Y := F.obj X)
            { toFun := fun v => v
              map_add' := fun _ _ => rfl
              map_smul' := fun c v => by
                change ((c • (𝟙 F : F ⟶ F)).app X) v = c • v
                simp
                rfl }
        inv :=
          ModuleCat.ofHom (X := F.obj X) (Y := UObj)
            { toFun := fun v => v
              map_add' := fun _ _ => rfl
              map_smul' := fun c v => by
                change c • v = ((c • (𝟙 F : F ⟶ F)).app X) v
                simp }
        hom_inv_id := by ext v; rfl
        inv_hom_id := by ext v; rfl })
    (fun _ => by ext v; rfl)

/-- `comparisonFunctor F` preserves zero morphisms whenever `F` is additive. -/
instance comparisonFunctor_preservesZeroMorphisms
    {k : Type u} [Field k]
    {C : Type (u + 1)} [Category.{u} C] [Preadditive C]
    (F : C ⥤ ModuleCat.{u} k) [F.Additive] :
    (comparisonFunctor F).PreservesZeroMorphisms where
  map_zero X Y := by
    ext v
    change (F.map (0 : X ⟶ Y)) v = 0
    rw [F.map_zero]
    rfl

/-- For any `k`-algebra `R : Type (u + 1)` and diagram `J`, `ModuleCat.restrictScalars` preserves
colimits of shape `J` whenever `AddCommGrpCat.{u}` has them. -/
lemma ac {k : Type u} [Field k]
    {R : Type (u + 1)} [Ring R] [Algebra k R]
    (J : Type*) [Category* J] [HasColimitsOfShape J AddCommGrpCat.{u}] :
    PreservesColimitsOfShape J (ModuleCat.restrictScalars.{u} (algebraMap k R)) := by
  have hcomp :
      ModuleCat.restrictScalars.{u} (algebraMap k R) ⋙
          forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u} ≅
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by ext; rfl)
  have : PreservesColimitsOfShape J
      (ModuleCat.restrictScalars.{u} (algebraMap k R) ⋙
        forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}) :=
    preservesColimitsOfShape_of_natIso hcomp.symm
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (ModuleCat.restrictScalars.{u} (algebraMap k R))
    (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})

/-- In `ModuleCat.{u} R` (for any ring `R : Type v`), an exact sequence `A -d→ B -e→ Q → 0`
exhibits `CokernelCofork.ofπ e hde` as a colimit cofork. -/
noncomputable def ak {R : Type v} [Ring R]
    {A B Q : ModuleCat.{u} R} (d : A ⟶ B) (e : B ⟶ Q)
    (hde : d ≫ e = 0)
    (hsurj : Function.Surjective e)
    (hker : ∀ b : B, e b = 0 → ∃ a : A, d a = b) :
    IsColimit (CokernelCofork.ofπ e hde) :=
  let hle : ∀ {W : ModuleCat.{u} R} (f : B ⟶ W), d ≫ f = 0 →
      LinearMap.ker e.hom ≤ LinearMap.ker f.hom := fun {W} f hf b hb => by
    rcases hker b hb with ⟨a, rfl⟩
    change (d ≫ f) a = 0
    rw [hf]
    rfl
  let desc : ∀ {W : ModuleCat.{u} R} (f : B ⟶ W), d ≫ f = 0 → (Q ⟶ W) := fun {W} f hf =>
    ModuleCat.ofHom
      ((Submodule.liftQ (LinearMap.ker e.hom) f.hom (hle f hf)).comp
        (LinearMap.quotKerEquivOfSurjective e.hom hsurj).symm.toLinearMap)
  have hdesc_apply : ∀ {W : ModuleCat.{u} R} (f : B ⟶ W) (hf : d ≫ f = 0) (b : B),
      desc f hf (e b) = f b := fun {W} f hf b => by
    change Submodule.liftQ (LinearMap.ker e.hom) f.hom (hle f hf)
      ((LinearMap.quotKerEquivOfSurjective e.hom hsurj).symm (e.hom b)) = f b
    have hq : (LinearMap.quotKerEquivOfSurjective e.hom hsurj).symm (e.hom b) =
        Submodule.Quotient.mk b := by
      apply (LinearMap.quotKerEquivOfSurjective e.hom hsurj).injective
      simp
    rw [hq]
    rfl
  CokernelCofork.IsColimit.ofπ e hde
    (fun {W} f hf => desc f hf)
    (fun {W} f hf => by
      ext b
      exact hdesc_apply f hf b)
    (fun {W} f hf m hm => by
      ext q
      rcases hsurj q with ⟨b, rfl⟩
      have h1 : m (e b) = f b := congrArg (fun (g : B ⟶ W) => g b) hm
      exact h1.trans (hdesc_apply f hf b).symm)

end Common

section Forward

lemma forward_dir
    {k : Type u} [Field k]
    {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
    (F : C ⥤ ModuleCat.{u} k) [F.Additive] [F.Linear k]
    (hSmall : Small.{u} (End F))
    (hEq : (comparisonFunctor F).IsEquivalence) :
    HasCoproducts.{u} C ∧
      HasCokernels C ∧
      F.IsRightAdjoint ∧
      (∀ (J : Type u), PreservesColimitsOfShape (Discrete J) F) ∧
      (∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F) ∧
      F.ReflectsIsomorphisms := by
  let Φ := comparisonFunctor F
  let U := ModuleCat.restrictScalars.{u} (algebraMap k (End F))
  have hIso : Φ ⋙ U ≅ F := ag F
  let e : C ≌ ModuleCat.{u} (End F) := Φ.asEquivalence
  have hCoprod : HasCoproducts.{u} C := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence e.functor
  have hCok : HasCokernels C := by
    have : HasColimitsOfShape WalkingParallelPair C :=
      Adjunction.hasColimitsOfShape_of_equivalence e.functor
    exact inferInstance
  have hAdj : F.IsRightAdjoint := by
    have : U.IsRightAdjoint := ⟨⟨ae.{u} (k := k) (End F),
      ⟨ap.{u} (k := k) (End F)⟩⟩⟩
    have : (Φ ⋙ U).IsRightAdjoint := inferInstance
    exact Functor.isRightAdjoint_of_iso hIso
  have hPresCoprod : ∀ (J : Type u), PreservesColimitsOfShape (Discrete J) F := fun J => by
    have : PreservesColimitsOfShape (Discrete J) U :=
      ac (k := k) (R := End F) (Discrete J)
    have : PreservesColimitsOfShape (Discrete J) (Φ ⋙ U) := inferInstance
    exact preservesColimitsOfShape_of_natIso hIso
  have hPresCok : ∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F := by
    intro X Y f
    have : PreservesColimitsOfShape WalkingParallelPair U :=
      ac (k := k) (R := End F) WalkingParallelPair
    have : PreservesColimit (parallelPair f 0) (Φ ⋙ U) := inferInstance
    exact preservesColimit_of_natIso (parallelPair f 0) hIso
  have hRefl : F.ReflectsIsomorphisms := ⟨fun {X Y} f hf => by
    have hnat : (Φ ⋙ U).map f = hIso.hom.app X ≫ F.map f ≫ hIso.inv.app Y := by
      rw [← hIso.hom.naturality_assoc f]
      simp
    have : IsIso ((Φ ⋙ U).map f) := by
      rw [hnat]
      infer_instance
    exact isIso_of_reflects_iso f (Φ ⋙ U)⟩
  exact ⟨hCoprod, hCok, hAdj, hPresCoprod, hPresCok, hRefl⟩

end Forward

section Backward

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
variable (F : C ⥤ ModuleCat.{u} k) [F.Additive] [F.Linear k]

section Representor

variable [F.IsRightAdjoint]

/-- Representing object `P := F.leftAdjoint.obj (ModuleCat.of k k)`. -/
noncomputable abbrev l : C :=
  F.leftAdjoint.obj (ModuleCat.of k k)

/-- Universal element `u₀ : F.obj P` corresponding to `1 : k` under the adjunction unit. -/
noncomputable def aa : F.obj (l F) :=
  ((Adjunction.ofIsRightAdjoint F).unit.app (ModuleCat.of k k)) (1 : k)

/-- Yoneda `k`-linear equivalence `(P ⟶ X) ≃ₗ[k] F.obj X` sending `f` to `F.map f u₀`. -/
noncomputable def o (X : C) : (l F ⟶ X) ≃ₗ[k] F.obj X :=
  let adj := Adjunction.ofIsRightAdjoint F
  { toFun := fun f => F.map f (aa F)
    invFun := fun v =>
      (adj.homEquiv (ModuleCat.of k k) X).symm
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k (F.obj X) v))
    map_add' := fun f g => by
      rw [F.map_add]
      rfl
    map_smul' := fun c f => by
      change (F.map (c • f)) (aa F) = c • F.map f (aa F)
      rw [F.map_smul]
      rfl
    left_inv := fun f => by
      dsimp only
      have h : ModuleCat.ofHom (LinearMap.toSpanSingleton k (F.obj X) (F.map f (aa F))) =
          adj.homEquiv (ModuleCat.of k k) X f := by
        ext
        have h1 : (adj.homEquiv (ModuleCat.of k k) X f) (1 : k) = F.map f (aa F) := by
          rw [adj.homEquiv_unit]
          rfl
        simp [LinearMap.toSpanSingleton_apply, h1]
      rw [h]
      exact (adj.homEquiv (ModuleCat.of k k) X).left_inv f
    right_inv := fun v => by
      have h : adj.homEquiv (ModuleCat.of k k) X
          ((adj.homEquiv (ModuleCat.of k k) X).symm
            (ModuleCat.ofHom (LinearMap.toSpanSingleton k (F.obj X) v))) =
          ModuleCat.ofHom (LinearMap.toSpanSingleton k (F.obj X) v) :=
        (adj.homEquiv (ModuleCat.of k k) X).right_inv _
      have h1 := congrArg (fun (g : ModuleCat.of k k ⟶ F.obj X) => g (1 : k)) h
      rw [adj.homEquiv_unit] at h1
      simpa [aa, LinearMap.toSpanSingleton_apply] using h1 }

@[simp]
lemma ao {X : C} (f : l F ⟶ X) :
    o F X f = F.map f (aa F) :=
  rfl

@[simp]
lemma repEquiv_id : o F (l F) (𝟙 (l F)) = aa F := by
  simp [ao]

lemma ah {X Y : C} (f : l F ⟶ X) (g : X ⟶ Y) :
    o F Y (f ≫ g) = F.map g (o F X f) := by
  simp [ao]

lemma ar {X Y : C} (v : F.obj X) (g : X ⟶ Y) :
    (o F X).symm v ≫ g = (o F Y).symm (F.map g v) := by
  apply (o F Y).injective
  rw [ah, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Yoneda bijection `End F ≃ (P ⟶ P)` proving `Small.{u} (End F)` and giving the action
of `End F` on `P`. -/
noncomputable def ab : End F ≃ (l F ⟶ l F) where
  toFun η := (o F (l F)).symm (η.app (l F) (aa F))
  invFun p :=
    { app := fun X =>
        ModuleCat.ofHom
          { toFun := fun v => o F X (p ≫ (o F X).symm v)
            map_add' := fun v w => by
              rw [map_add, Preadditive.comp_add, map_add]
            map_smul' := fun c v => by
              rw [map_smul, Linear.comp_smul, map_smul]
              rfl }
      naturality := fun {X Y} g => by
        ext v
        change o F Y (p ≫ (o F Y).symm (F.map g v)) =
          F.map g (o F X (p ≫ (o F X).symm v))
        rw [← ah, Category.assoc, ar] }
  left_inv η := by
    dsimp only
    refine NatTrans.ext ?_
    funext X
    ext v
    change o F X ((o F (l F)).symm (η.app (l F) (aa F)) ≫
      (o F X).symm v) = η.app X v
    rw [ah, LinearEquiv.apply_symm_apply]
    have hnat := congrArg (fun (g : F.obj (l F) ⟶ F.obj X) => g (aa F))
      (η.naturality ((o F X).symm v))
    change η.app X (F.map ((o F X).symm v) (aa F)) =
      F.map ((o F X).symm v) (η.app (l F) (aa F)) at hnat
    change F.map ((o F X).symm v) (η.app (l F) (aa F)) = η.app X v
    rw [← hnat]
    change η.app X (o F X ((o F X).symm v)) = η.app X v
    rw [LinearEquiv.apply_symm_apply]
  right_inv p := by
    change (o F (l F)).symm
      (o F (l F) (p ≫ (o F (l F)).symm (aa F))) = p
    rw [LinearEquiv.symm_apply_apply]
    have hid : (o F (l F)).symm (aa F) = 𝟙 (l F) := by
      apply (o F (l F)).injective
      simp
    rw [hid, Category.comp_id]

lemma as (η θ : End F) : ab F (η + θ) = ab F η + ab F θ := by
  change (o F (l F)).symm (η.app (l F) (aa F) +
    θ.app (l F) (aa F)) = _
  rw [map_add]
  rfl

lemma au (η θ : End F) : ab F (η * θ) = ab F η ≫ ab F θ := by
  apply (o F (l F)).injective
  rw [ah]
  have hmul : o F (l F) (ab F (η * θ)) =
      (NatTrans.app (θ ≫ η) (l F)) (aa F) :=
    (o F (l F)).apply_symm_apply _
  have hη : o F (l F) (ab F η) = η.app (l F) (aa F) :=
    (o F (l F)).apply_symm_apply _
  have hθ : o F (l F) (ab F θ) = θ.app (l F) (aa F) :=
    (o F (l F)).apply_symm_apply _
  rw [hmul, hη]
  have hnat := congrArg (fun (g : F.obj (l F) ⟶ F.obj (l F)) => g (aa F))
    (η.naturality (ab F θ))
  change η.app (l F) (θ.app (l F) (aa F)) =
    F.map (ab F θ) (η.app (l F) (aa F))
  rw [← hθ]
  exact hnat

lemma aq (η : End F) (v : F.obj (l F)) :
    (o F (l F)).symm (η.app (l F) v) =
      ab F η ≫ (o F (l F)).symm v := by
  apply (o F (l F)).injective
  rw [LinearEquiv.apply_symm_apply, ah]
  have hη : o F (l F) (ab F η) = η.app (l F) (aa F) :=
    (o F (l F)).apply_symm_apply _
  rw [hη]
  have hnat := congrArg (fun (g : F.obj (l F) ⟶ F.obj (l F)) => g (aa F))
    (η.naturality ((o F (l F)).symm v))
  have hv : F.map ((o F (l F)).symm v) (aa F) = v :=
    (o F (l F)).apply_symm_apply v
  calc
    η.app (l F) v = η.app (l F) (F.map ((o F (l F)).symm v) (aa F)) := by
      rw [hv]
    _ = F.map ((o F (l F)).symm v) (η.app (l F) (aa F)) := hnat

lemma an : Small.{u} (End F) :=
  Small.mk ⟨l F ⟶ l F, ⟨ab F⟩⟩

/-- For any `End F`-module `M`, morphisms `(comparisonFunctor F).obj P ⟶ M` correspond
bijectively to elements of `M` via evaluation at `u₀`. -/
noncomputable def ad (M : ModuleCat.{u} (End F)) :
    ((comparisonFunctor F).obj (l F) ⟶ M) ≃ M where
  toFun g := g (aa F)
  invFun m :=
    letI : Module (End F) (F.obj (l F)) := endModule F (l F)
    ModuleCat.ofHom
      { toFun := fun v => (ab F).symm ((o F (l F)).symm v) • m
        map_add' := fun v w => by
          have hadd : (ab F).symm ((o F (l F)).symm (v + w)) =
              (ab F).symm ((o F (l F)).symm v) +
                (ab F).symm ((o F (l F)).symm w) := by
            apply (ab F).injective
            rw [Equiv.apply_symm_apply, map_add, as,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rw [hadd, add_smul]
        map_smul' := fun η v => by
          have hmul : (ab F).symm ((o F (l F)).symm (η.app (l F) v)) =
              η * (ab F).symm ((o F (l F)).symm v) := by
            apply (ab F).injective
            rw [Equiv.apply_symm_apply, au, Equiv.apply_symm_apply,
              aq]
          change (ab F).symm ((o F (l F)).symm (η.app (l F) v)) • m =
            η • ((ab F).symm ((o F (l F)).symm v) • m)
          rw [hmul, mul_smul] }
  left_inv g := by
    ext v
    let η : End F := (ab F).symm ((o F (l F)).symm v)
    let u : (comparisonFunctor F).obj (l F) := aa F
    have hsmul : g.hom (η • u) = η • g.hom u := g.hom.map_smul η u
    change η • g.hom u = g.hom v
    rw [← hsmul]
    congr 1
    change η.app (l F) (aa F) = v
    have h1 : (o F (l F)).symm (η.app (l F) (aa F)) =
        (o F (l F)).symm v := by
      change ab F η = (o F (l F)).symm v
      exact (ab F).apply_symm_apply _
    exact (o F (l F)).symm.injective h1
  right_inv m := by
    change ((ab F).symm ((o F (l F)).symm (aa F))) • m = m
    have h1 : (ab F).symm ((o F (l F)).symm (aa F)) = 1 := by
      apply (ab F).injective
      rw [Equiv.apply_symm_apply]
      apply (o F (l F)).injective
      rw [LinearEquiv.apply_symm_apply]
      have h2 : o F (l F) (ab F 1) =
          (NatTrans.app (𝟙 F) (l F)) (aa F) :=
        (o F (l F)).apply_symm_apply _
      rw [h2]
      simp
    rw [h1, one_smul]

lemma aj (X : C) :
    Function.Bijective
      (fun (f : l F ⟶ X) => (comparisonFunctor F).map f) := by
  have hcomp :
      (ad F ((comparisonFunctor F).obj X)) ∘
          (fun (f : l F ⟶ X) => (comparisonFunctor F).map f) =
        o F X := by
    funext f
    rfl
  exact ((Equiv.bijective (ad F ((comparisonFunctor F).obj X))).of_comp_iff' _).mp
    (hcomp ▸ (o F X).bijective)

end Representor

omit [Preadditive C] [Linear k C] [F.Additive] [F.Linear k] in
lemma ai
    (hPresCoprod : ∀ (J : Type u), PreservesColimitsOfShape (Discrete J) F) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (comparisonFunctor F) := by
  let U := ModuleCat.restrictScalars.{u} (algebraMap k (End F))
  have : PreservesColimitsOfShape (Discrete I) F := hPresCoprod I
  have : PreservesColimitsOfShape (Discrete I) (comparisonFunctor F ⋙ U) :=
    preservesColimitsOfShape_of_natIso (ag F).symm
  have : PreservesColimitsOfShape (Discrete I) U :=
    ac (k := k) (R := End F) (Discrete I)
  have : ReflectsColimitsOfShape (Discrete I) U :=
    ⟨fun {K} => reflectsColimit_of_reflectsIsomorphisms K U⟩
  exact preservesColimitsOfShape_of_reflects_of_preserves (comparisonFunctor F) U

omit [Linear k C] [F.Additive] [F.Linear k] in
lemma am
    (hPresCok : ∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F)
    {X Y : C} (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0) (comparisonFunctor F) := by
  let U := ModuleCat.restrictScalars.{u} (algebraMap k (End F))
  have : PreservesColimit (parallelPair f 0) F := hPresCok f
  have : PreservesColimit (parallelPair f 0) (comparisonFunctor F ⋙ U) :=
    preservesColimit_of_natIso (parallelPair f 0) (ag F).symm
  have : PreservesColimitsOfShape WalkingParallelPair U :=
    ac (k := k) (R := End F) WalkingParallelPair
  have : ReflectsColimit (parallelPair f 0 ⋙ comparisonFunctor F) U :=
    reflectsColimit_of_reflectsIsomorphisms (parallelPair f 0 ⋙ comparisonFunctor F) U
  exact preservesColimit_of_reflects_of_preserves (comparisonFunctor F) U

section EquivalenceProof

variable [HasCoproducts.{u} C] [HasCokernels C] [F.IsRightAdjoint]
variable [F.ReflectsIsomorphisms]

omit [HasCokernels C] [F.ReflectsIsomorphisms] in
/-- `comparisonFunctor F` is fully faithful on morphisms out of any `u`-small copower of `P`. -/
lemma af
    (hPresCoprod : ∀ (J : Type u), PreservesColimitsOfShape (Discrete J) F)
    (I : Type u) (Y : C) :
    Function.Bijective
      (fun (f : ∐ (fun _ : I => l F) ⟶ Y) => (comparisonFunctor F).map f) := by
  have : PreservesColimitsOfShape (Discrete I) (comparisonFunctor F) :=
    ai F hPresCoprod I
  let Φ := comparisonFunctor F
  let hc : IsColimit (Φ.mapCocone (colimit.cocone (Discrete.functor (fun _ : I => l F)))) :=
    isColimitOfPreserves Φ (colimit.isColimit _)
  constructor
  · intro f₁ f₂ hf
    change Φ.map f₁ = Φ.map f₂ at hf
    apply Sigma.hom_ext
    intro i
    apply (aj F Y).1
    have hi : Φ.map (Sigma.ι (fun _ : I => l F) i ≫ f₁) =
        Φ.map (Sigma.ι (fun _ : I => l F) i ≫ f₂) := by
      rw [Φ.map_comp, Φ.map_comp, hf]
    simpa only [Functor.map_comp] using hi
  · intro g
    let family : I → (l F ⟶ Y) := fun i =>
      (Equiv.ofBijective _ (aj F Y)).symm
        (Φ.map (Sigma.ι (fun _ : I => l F) i) ≫ g)
    refine ⟨Sigma.desc family, ?_⟩
    apply hc.hom_ext
    intro ⟨i⟩
    change Φ.map (Sigma.ι (fun _ : I => l F) i) ≫ Φ.map (Sigma.desc family) =
      Φ.map (Sigma.ι (fun _ : I => l F) i) ≫ g
    rw [← Φ.map_comp, colimit.ι_desc]
    exact (Equiv.ofBijective _ (aj F Y)).apply_symm_apply _

/-- Canonical copower presentation `P^(J) -δ→ P^(I) -ε→ X → 0` for any `X : C`, with
`cokernel.desc δ ε hδε : cokernel δ ⟶ X` an isomorphism. -/
noncomputable def al
    (hPresCok : ∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F)
    (X : C) :
    Σ (I J : Type u) (δ : ∐ (fun _ : J => l F) ⟶ ∐ (fun _ : I => l F))
      (ε : ∐ (fun _ : I => l F) ⟶ X),
      { hδε : δ ≫ ε = 0 // IsIso (cokernel.desc δ ε hδε) } := by
  let I : Type u := F.obj X
  let P_I : C := ∐ (fun _ : I => l F)
  let ε : P_I ⟶ X := Sigma.desc (fun v : I => (o F X).symm v)
  have hε_surj : Function.Surjective (F.map ε) := by
    intro v
    refine ⟨F.map (Sigma.ι (fun _ : I => l F) v) (aa F), ?_⟩
    change (F.map (Sigma.ι (fun _ : I => l F) v) ≫ F.map ε) (aa F) = v
    rw [← F.map_comp, colimit.ι_desc]
    exact (o F X).apply_symm_apply v
  let J : Type u := { w : F.obj P_I // F.map ε w = 0 }
  let P_J : C := ∐ (fun _ : J => l F)
  let δ : P_J ⟶ P_I := Sigma.desc (fun j : J => (o F P_I).symm j.1)
  have hδε : δ ≫ ε = 0 := by
    apply Sigma.hom_ext
    intro j
    rw [Sigma.ι_desc_assoc, comp_zero]
    apply (o F X).injective
    rw [ah, LinearEquiv.apply_symm_apply, map_zero]
    exact j.2
  have hker : ∀ w : F.obj P_I, F.map ε w = 0 → ∃ z : F.obj P_J, F.map δ z = w := by
    intro w hw
    let j : J := ⟨w, hw⟩
    refine ⟨F.map (Sigma.ι (fun _ : J => l F) j) (aa F), ?_⟩
    change (F.map (Sigma.ι (fun _ : J => l F) j) ≫ F.map δ) (aa F) = w
    rw [← F.map_comp, colimit.ι_desc]
    exact (o F P_I).apply_symm_apply w
  have hFδε : F.map δ ≫ F.map ε = 0 := by
    rw [← F.map_comp, hδε, F.map_zero]
  haveI : PreservesColimit (parallelPair δ 0) F := hPresCok δ
  let hc1 : IsColimit (CokernelCofork.ofπ (F.map (cokernel.π δ))
      (by rw [← F.map_comp, cokernel.condition, Functor.map_zero])) :=
    isColimitCoforkMapOfIsColimit' F (cokernel.condition δ) (cokernelIsCokernel δ)
  let hc2 : IsColimit (CokernelCofork.ofπ (F.map ε) hFδε) :=
    ak (F.map δ) (F.map ε) hFδε hε_surj hker
  let isoF : F.obj (cokernel δ) ≅ F.obj X :=
    IsColimit.coconePointUniqueUpToIso hc1 hc2
  have hdesc_eq : F.map (cokernel.desc δ ε hδε) = isoF.hom := by
    apply hc1.hom_ext
    intro t
    cases t with
    | zero =>
      change F.map δ ≫ F.map (cokernel.π δ) ≫ F.map (cokernel.desc δ ε hδε) =
        F.map δ ≫ F.map (cokernel.π δ) ≫ isoF.hom
      have h0 : F.map δ ≫ F.map (cokernel.π δ) = 0 := by
        rw [← F.map_comp, cokernel.condition, F.map_zero]
      rw [← Category.assoc, ← Category.assoc, h0, zero_comp, zero_comp]
    | one =>
      change F.map (cokernel.π δ) ≫ F.map (cokernel.desc δ ε hδε) =
        F.map (cokernel.π δ) ≫ isoF.hom
      rw [← F.map_comp, cokernel.π_desc]
      exact (IsColimit.comp_coconePointUniqueUpToIso_hom hc1 hc2 WalkingParallelPair.one).symm
  have hIsoF : IsIso (F.map (cokernel.desc δ ε hδε)) := by
    rw [hdesc_eq]
    infer_instance
  have hIso : IsIso (cokernel.desc δ ε hδε) :=
    isIso_of_reflects_iso (cokernel.desc δ ε hδε) F
  exact ⟨I, J, δ, ε, ⟨hδε, hIso⟩⟩

lemma av
    (hPresCoprod : ∀ (J : Type u), PreservesColimitsOfShape (Discrete J) F)
    (hPresCok : ∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F) :
    (comparisonFunctor F).Faithful := by
  constructor
  intro X Y g₁ g₂ hg
  rcases al F hPresCok X with ⟨I, J, δ, ε, hδε, hIso⟩
  have hε_eq : ε ≫ g₁ = ε ≫ g₂ := by
    apply (af F hPresCoprod I Y).1
    simp [hg]
  have hπ : cokernel.π δ ≫ cokernel.desc δ ε hδε ≫ g₁ =
      cokernel.π δ ≫ cokernel.desc δ ε hδε ≫ g₂ := by
    simpa only [cokernel.π_desc_assoc] using hε_eq
  have hdesc : cokernel.desc δ ε hδε ≫ g₁ = cokernel.desc δ ε hδε ≫ g₂ :=
    (cancel_epi (cokernel.π δ)).mp hπ
  exact (cancel_epi (cokernel.desc δ ε hδε)).mp hdesc

lemma ax
    (hPresCoprod : ∀ (J : Type u), PreservesColimitsOfShape (Discrete J) F)
    (hPresCok : ∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F) :
    (comparisonFunctor F).Full := by
  refine ⟨fun {X Y} h => ?_⟩
  let Φ := comparisonFunctor F
  rcases al F hPresCok X with ⟨I, J, δ, ε, hδε, hIso⟩
  rcases (af F hPresCoprod I Y).2 (Φ.map ε ≫ h) with ⟨f, hf⟩
  change Φ.map f = Φ.map ε ≫ h at hf
  have hδf : δ ≫ f = 0 := by
    apply (af F hPresCoprod J Y).1
    calc
      Φ.map (δ ≫ f) = Φ.map δ ≫ Φ.map f := Φ.map_comp δ f
      _ = Φ.map δ ≫ Φ.map ε ≫ h := by rw [hf]
      _ = (Φ.map (δ ≫ ε)) ≫ h := by rw [← Category.assoc, ← Φ.map_comp]
      _ = Φ.map 0 ≫ h := by rw [hδε]
      _ = 0 := by simp
      _ = Φ.map 0 := by simp
  let g : X ⟶ Y := inv (cokernel.desc δ ε hδε) ≫ cokernel.desc δ f hδf
  refine ⟨g, ?_⟩
  have hεg : ε ≫ g = f := by
    have : ε = cokernel.π δ ≫ cokernel.desc δ ε hδε := (cokernel.π_desc δ ε hδε).symm
    rw [this, Category.assoc, IsIso.hom_inv_id_assoc, cokernel.π_desc]
  have hΦε : Φ.map ε ≫ Φ.map g = Φ.map ε ≫ h := by
    rw [← Φ.map_comp, hεg, hf]
  have hΦπ_epi : Epi (Φ.map (cokernel.π δ)) := by
    have : PreservesColimit (parallelPair δ 0) Φ := am F hPresCok δ
    have hΦcond : Φ.map δ ≫ Φ.map (cokernel.π δ) = 0 := by
      rw [← Φ.map_comp, cokernel.condition, Functor.map_zero]
    let hc : IsColimit (CokernelCofork.ofπ (Φ.map (cokernel.π δ)) hΦcond) :=
      isColimitCoforkMapOfIsColimit' Φ (cokernel.condition δ) (cokernelIsCokernel δ)
    exact ⟨fun {Z} m₁ m₂ hm => by
      apply hc.hom_ext
      intro j
      cases j with
      | zero =>
        change (Φ.map δ ≫ Φ.map (cokernel.π δ)) ≫ m₁ = (Φ.map δ ≫ Φ.map (cokernel.π δ)) ≫ m₂
        rw [hΦcond, zero_comp, zero_comp]
      | one => exact hm⟩
  have hΦε_epi : Epi (Φ.map ε) := by
    have : Φ.map ε = Φ.map (cokernel.π δ) ≫ Φ.map (cokernel.desc δ ε hδε) := by
      rw [← Φ.map_comp, cokernel.π_desc]
    rw [this]
    infer_instance
  exact (cancel_epi (Φ.map ε)).mp hΦε

omit [F.ReflectsIsomorphisms] in
lemma aw
    (hPresCoprod : ∀ (J : Type u), PreservesColimitsOfShape (Discrete J) F)
    (hPresCok : ∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F) :
    (comparisonFunctor F).EssSurj := by
  let Φ := comparisonFunctor F
  constructor
  intro M
  let I : Type u := M
  let P_I : C := ∐ (fun _ : I => l F)
  have : PreservesColimitsOfShape (Discrete I) Φ := ai F hPresCoprod I
  let hcI : IsColimit (Φ.mapCocone (colimit.cocone (Discrete.functor (fun _ : I => l F)))) :=
    isColimitOfPreserves Φ (colimit.isColimit _)
  let eM : Φ.obj P_I ⟶ M :=
    hcI.desc (Cocone.mk M (Discrete.natTrans fun ⟨m⟩ => (ad F M).symm m))
  have heM_ι : ∀ m : I, Φ.map (Sigma.ι (fun _ : I => l F) m) ≫ eM =
      (ad F M).symm m := fun m => hcI.fac _ ⟨m⟩
  have heM_surj : Function.Surjective eM := by
    intro m
    refine ⟨Φ.map (Sigma.ι (fun _ : I => l F) m) (aa F), ?_⟩
    change (Φ.map (Sigma.ι (fun _ : I => l F) m) ≫ eM) (aa F) = m
    rw [heM_ι m]
    exact (ad F M).apply_symm_apply m
  let J : Type u := { w : Φ.obj P_I // eM w = 0 }
  let P_J : C := ∐ (fun _ : J => l F)
  have : PreservesColimitsOfShape (Discrete J) Φ := ai F hPresCoprod J
  let hcJ : IsColimit (Φ.mapCocone (colimit.cocone (Discrete.functor (fun _ : J => l F)))) :=
    isColimitOfPreserves Φ (colimit.isColimit _)
  let dM : Φ.obj P_J ⟶ Φ.obj P_I :=
    hcJ.desc (Cocone.mk (Φ.obj P_I)
      (Discrete.natTrans fun ⟨j⟩ => (ad F (Φ.obj P_I)).symm j.1))
  have hdM_ι : ∀ j : J, Φ.map (Sigma.ι (fun _ : J => l F) j) ≫ dM =
      (ad F (Φ.obj P_I)).symm j.1 := fun j => hcJ.fac _ ⟨j⟩
  have hdMeM : dM ≫ eM = 0 := by
    apply hcJ.hom_ext
    intro ⟨j⟩
    change Φ.map (Sigma.ι (fun _ : J => l F) j) ≫ dM ≫ eM =
      Φ.map (Sigma.ι (fun _ : J => l F) j) ≫ 0
    rw [← Category.assoc, hdM_ι j, comp_zero]
    apply (ad F M).injective
    change eM (((ad F (Φ.obj P_I)).symm j.1) (aa F)) = 0
    have hj : ((ad F (Φ.obj P_I)).symm j.1) (aa F) = j.1 :=
      (ad F (Φ.obj P_I)).apply_symm_apply j.1
    rw [hj]
    exact j.2
  have hkerM : ∀ w : Φ.obj P_I, eM w = 0 → ∃ z : Φ.obj P_J, dM z = w := by
    intro w hw
    let j : J := ⟨w, hw⟩
    refine ⟨Φ.map (Sigma.ι (fun _ : J => l F) j) (aa F), ?_⟩
    change (Φ.map (Sigma.ι (fun _ : J => l F) j) ≫ dM) (aa F) = w
    rw [hdM_ι j]
    exact (ad F (Φ.obj P_I)).apply_symm_apply w
  rcases (af F hPresCoprod J P_I).2 dM with ⟨δ, hδ⟩
  change Φ.map δ = dM at hδ
  have : PreservesColimit (parallelPair δ 0) Φ := am F hPresCok δ
  have hΦcond : Φ.map δ ≫ Φ.map (cokernel.π δ) = 0 := by
    rw [← Φ.map_comp, cokernel.condition, Functor.map_zero]
  let hc1 : IsColimit (CokernelCofork.ofπ (Φ.map (cokernel.π δ)) hΦcond) :=
    isColimitCoforkMapOfIsColimit' Φ (cokernel.condition δ) (cokernelIsCokernel δ)
  have hΦδeM : Φ.map δ ≫ eM = 0 := by
    rw [hδ]
    exact hdMeM
  have hkerΦ : ∀ w : Φ.obj P_I, eM w = 0 → ∃ z : Φ.obj P_J, Φ.map δ z = w := by
    intro w hw
    rw [hδ]
    exact hkerM w hw
  let hc2 : IsColimit (CokernelCofork.ofπ eM hΦδeM) :=
    ak (Φ.map δ) eM hΦδeM heM_surj hkerΦ
  exact ⟨cokernel δ, ⟨IsColimit.coconePointUniqueUpToIso hc1 hc2⟩⟩

lemma backward_dir
    (hPresCoprod : ∀ (J : Type u), PreservesColimitsOfShape (Discrete J) F)
    (hPresCok : ∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F) :
    Small.{u} (End F) ∧ (comparisonFunctor F).IsEquivalence := by
  have hSmall : Small.{u} (End F) := an F
  have : (comparisonFunctor F).Faithful := av F hPresCoprod hPresCok
  have : (comparisonFunctor F).Full := ax F hPresCoprod hPresCok
  have : (comparisonFunctor F).EssSurj := aw F hPresCoprod hPresCok
  exact ⟨hSmall, { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }⟩

end EquivalenceProof

end Backward

end OMA.P_mo_334427

theorem OMA.solution : type_of% @OMA.S_mo_334427.main := by
  intro k _ C _ _ _ F _ _
  constructor
  · rintro ⟨hSmall, hEq⟩
    exact OMA.P_mo_334427.forward_dir F hSmall hEq
  · rintro ⟨hCoprod, hCok, hAdj, hPresCoprod, hPresCok, hRefl⟩
    have := hCoprod
    have := hCok
    have := hAdj
    have := hRefl
    exact OMA.P_mo_334427.backward_dir F hPresCoprod hPresCok

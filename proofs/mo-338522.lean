import OMAStatements.S_mo_338522

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped TensorProduct

universe u

section Elem

variable {R : Type u} [CommRing R] {A : Type u} [AddCommGroup A] [Module R A]
  {X : Type u} [AddCommGroup X] [Module R X]

/-- the map `a ↦ φ a ⊗ x` -/
def Ef (φ : A →ₗ[R] A) (x : X) : A →ₗ[R] A ⊗[R] X :=
  (TensorProduct.mk R A X).flip x ∘ₗ φ

@[simp] theorem Ef_apply (φ : A →ₗ[R] A) (x : X) (a : A) : Ef φ x a = φ a ⊗ₜ[R] x := rfl

theorem Ef_add_left (φ ψ : A →ₗ[R] A) (x : X) : Ef (φ + ψ) x = Ef φ x + Ef ψ x := by
  ext a; simp [TensorProduct.add_tmul]

theorem Ef_add_right (φ : A →ₗ[R] A) (x y : X) : Ef φ (x + y) = Ef φ x + Ef φ y := by
  ext a; simp [TensorProduct.tmul_add]

theorem Ef_smul_left (r : R) (φ : A →ₗ[R] A) (x : X) : Ef (r • φ) x = r • Ef φ x := by
  ext a; simp [TensorProduct.smul_tmul']

theorem Ef_zero_left (x : X) : Ef (0 : A →ₗ[R] A) x = 0 := by
  ext a; simp

theorem Ef_zero_right (φ : A →ₗ[R] A) : Ef φ (0 : X) = 0 := by
  ext a; simp

/-- every map `A → A ⊗ X` is a finite sum of maps `Ef φ x` -/
theorem Ef_rep [Module.Finite R A] [Module.Projective R A] (F : A →ₗ[R] A ⊗[R] X) :
    F ∈ AddSubmonoid.closure {G : A →ₗ[R] A ⊗[R] X | ∃ (φ : A →ₗ[R] A) (x : X), G = Ef φ x} := by
  obtain ⟨w, rfl⟩ := (dualTensorHom_bijective (R := R) (M := A) (N := A ⊗[R] X)).2 F
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul g y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b x =>
      apply AddSubmonoid.subset_closure
      refine ⟨dualTensorHom R A A (g ⊗ₜ[R] b), x, ?_⟩
      ext a
      simp [TensorProduct.smul_tmul']
    | add y₁ y₂ h₁ h₂ =>
      rw [TensorProduct.tmul_add, map_add]
      exact AddSubmonoid.add_mem _ h₁ h₂
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add]
    exact AddSubmonoid.add_mem _ h₁ h₂


variable (R A) in
/-- contraction `A ⊗ Hom(A, P) → P` -/
def evl (P : Type u) [AddCommGroup P] [Module R P] : A ⊗[R] (A →ₗ[R] P) →ₗ[R] P :=
  TensorProduct.lift LinearMap.applyₗ

@[simp] theorem evl_tmul (P : Type u) [AddCommGroup P] [Module R P] (b : A) (h : A →ₗ[R] P) :
    evl R A P (b ⊗ₜ[R] h) = h b := rfl

/-- the structure maps of an algebra for the monad `Hom(A, A ⊗ -)` -/
structure IsAlg (α : (A →ₗ[R] A ⊗[R] X) →ₗ[R] X) : Prop where
  unit : ∀ x, α (Ef LinearMap.id x) = x
  assoc : ∀ F : A →ₗ[R] A ⊗[R] (A →ₗ[R] A ⊗[R] X),
    α (evl R A (A ⊗[R] X) ∘ₗ F) = α ((α.lTensor A) ∘ₗ F)

/-- the action of an endomorphism of `A` on an algebra -/
def act (α : (A →ₗ[R] A ⊗[R] X) →ₗ[R] X) (φ : A →ₗ[R] A) (x : X) : X := α (Ef φ x)

theorem act_add_left (α : (A →ₗ[R] A ⊗[R] X) →ₗ[R] X) (φ ψ : A →ₗ[R] A) (x : X) :
    act α (φ + ψ) x = act α φ x + act α ψ x := by
  simp [act, Ef_add_left]

theorem act_add_right (α : (A →ₗ[R] A ⊗[R] X) →ₗ[R] X) (φ : A →ₗ[R] A) (x y : X) :
    act α φ (x + y) = act α φ x + act α φ y := by
  simp [act, Ef_add_right]

theorem act_zero_left (α : (A →ₗ[R] A ⊗[R] X) →ₗ[R] X) (x : X) : act α 0 x = 0 := by
  simp [act, Ef_zero_left]

theorem act_zero_right (α : (A →ₗ[R] A ⊗[R] X) →ₗ[R] X) (φ : A →ₗ[R] A) : act α φ 0 = 0 := by
  simp [act, Ef_zero_right]

theorem act_smul_left (α : (A →ₗ[R] A ⊗[R] X) →ₗ[R] X) (r : R) (φ : A →ₗ[R] A) (x : X) :
    act α (r • φ) x = r • act α φ x := by
  simp [act, Ef_smul_left]

theorem act_one (α : (A →ₗ[R] A ⊗[R] X) →ₗ[R] X) (h : IsAlg α) (x : X) :
    act α LinearMap.id x = x := h.unit x

theorem act_comp (α : (A →ₗ[R] A ⊗[R] X) →ₗ[R] X) (h : IsAlg α) (φ ψ : A →ₗ[R] A) (x : X) :
    act α (ψ ∘ₗ φ) x = act α φ (act α ψ x) := by
  have := h.assoc (Ef φ (Ef ψ x))
  have e1 : evl R A (A ⊗[R] X) ∘ₗ Ef φ (Ef ψ x) = Ef (ψ ∘ₗ φ) x := by
    ext a; simp
  have e2 : (α.lTensor A) ∘ₗ Ef φ (Ef ψ x) = Ef φ (act α ψ x) := by
    ext a; simp [act]
  rw [e1, e2] at this
  exact this

/-- the module structure over the opposite endomorphism ring of an algebra -/
noncomputable abbrev actModule (α : (A →ₗ[R] A ⊗[R] X) →ₗ[R] X) (h : IsAlg α) :
    Module (Module.End R A)ᵐᵒᵖ X :=
  letI : SMul (Module.End R A)ᵐᵒᵖ X := ⟨fun s x => act α s.unop x⟩
  Module.ofMinimalAxioms
    (fun s x y => act_add_right α s.unop x y)
    (fun s t x => act_add_left α s.unop t.unop x)
    (fun s t x => by
      show act α (s * t).unop x = act α s.unop (act α t.unop x)
      rw [MulOpposite.unop_mul]
      exact act_comp α h s.unop t.unop x)
    (fun x => by
      show act α (1 : (Module.End R A)ᵐᵒᵖ).unop x = x
      exact act_one α h x)

/-- a map that commutes with all the actions commutes with the structure maps -/
theorem hom_of_act [Module.Finite R A] [Module.Projective R A] {Y : Type u} [AddCommGroup Y]
    [Module R Y] (α : (A →ₗ[R] A ⊗[R] X) →ₗ[R] X) (β : (A →ₗ[R] A ⊗[R] Y) →ₗ[R] Y)
    (h : X →ₗ[R] Y) (H : ∀ (φ : A →ₗ[R] A) (x : X), h (α (Ef φ x)) = β (Ef φ (h x)))
    (F : A →ₗ[R] A ⊗[R] X) : h (α F) = β ((h.lTensor A) ∘ₗ F) := by
  have hF := Ef_rep F
  induction hF using AddSubmonoid.closure_induction with
  | mem G hG =>
    obtain ⟨φ, x, rfl⟩ := hG
    have e : (h.lTensor A) ∘ₗ Ef φ x = Ef φ (h x) := by
      ext a; simp
    rw [e]
    exact H φ x
  | zero => simp
  | add G₁ G₂ _ _ h₁ h₂ =>
    rw [map_add, map_add, LinearMap.comp_add, map_add, h₁, h₂]

end Elem

section FromModule

variable {R : Type u} [CommRing R] {A : Type u} [AddCommGroup A] [Module R A]
  {M : Type u} [AddCommGroup M] [Module R M] [Module (Module.End R A)ᵐᵒᵖ M]
  [IsScalarTower R (Module.End R A)ᵐᵒᵖ M]

variable (R A M) in
/-- the action of `End A` on a right module, as a bilinear map -/
noncomputable def actM : Module.End R A →ₗ[R] M →ₗ[R] M where
  toFun φ :=
    { toFun := fun m => MulOpposite.op φ • m
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun r m => by
        simp only [RingHom.id_apply]
        exact smul_comm _ _ _ }
  map_add' φ ψ := by
    ext m
    simp [add_smul]
  map_smul' r φ := by
    ext m
    simp [smul_assoc]

@[simp] theorem actM_apply (φ : Module.End R A) (m : M) :
    actM R A M φ m = MulOpposite.op φ • m := rfl

variable (R A M) in
/-- the contraction `A^* ⊗ (A ⊗ M) → M` -/
noncomputable def Lam : Module.Dual R A ⊗[R] (A ⊗[R] M) →ₗ[R] M :=
  TensorProduct.lift
    ((TensorProduct.lift.equiv (RingHom.id R) A M M).toLinearMap ∘ₗ
      ((LinearMap.llcomp R A (Module.End R A) (M →ₗ[R] M)) (actM R A M)) ∘ₗ
      ((TensorProduct.mk R (Module.Dual R A) A).compr₂ (dualTensorHom R A A)))

theorem Lam_tmul (g : Module.Dual R A) (b : A) (m : M) :
    Lam R A M (g ⊗ₜ[R] (b ⊗ₜ[R] m)) =
      MulOpposite.op (dualTensorHom R A A (g ⊗ₜ[R] b)) • m := rfl

variable (R A M) in
/-- the structure map on a right module -/
noncomputable def αM [Module.Finite R A] [Module.Projective R A] :
    (A →ₗ[R] A ⊗[R] M) →ₗ[R] M :=
  Lam R A M ∘ₗ (dualTensorHomEquiv R A (A ⊗[R] M)).symm.toLinearMap

variable [Module.Finite R A] [Module.Projective R A]

theorem αM_dual (w : Module.Dual R A ⊗[R] (A ⊗[R] M)) :
    αM R A M (dualTensorHom R A (A ⊗[R] M) w) = Lam R A M w := by
  have e : (dualTensorHomEquiv R A (A ⊗[R] M)) w = dualTensorHom R A (A ⊗[R] M) w := rfl
  unfold αM
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← e, LinearEquiv.symm_apply_apply]

theorem αM_Ef (φ : A →ₗ[R] A) (m : M) : αM R A M (Ef φ m) = MulOpposite.op φ • m := by
  obtain ⟨w, rfl⟩ := (dualTensorHom_bijective (R := R) (M := A) (N := A)).2 φ
  induction w using TensorProduct.induction_on with
  | zero => simp [Ef_zero_left]
  | tmul g b =>
    have e : Ef (dualTensorHom R A A (g ⊗ₜ[R] b)) m =
        dualTensorHom R A (A ⊗[R] M) (g ⊗ₜ[R] (b ⊗ₜ[R] m)) := by
      ext a
      simp [TensorProduct.smul_tmul']
    rw [e, αM_dual, Lam_tmul]
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add, Ef_add_left, map_add, h₁, h₂, MulOpposite.op_add, add_smul]

theorem isAlg_αM : IsAlg (αM R A M) where
  unit m := by
    rw [αM_Ef]
    have : (LinearMap.id : A →ₗ[R] A) = (1 : Module.End R A) := rfl
    rw [this, MulOpposite.op_one, one_smul]
  assoc F := by
    have hF := Ef_rep F
    induction hF using AddSubmonoid.closure_induction with
    | mem F hF =>
      obtain ⟨φ, G, rfl⟩ := hF
      have key : ∀ G : A →ₗ[R] A ⊗[R] M,
          αM R A M (G ∘ₗ φ) = MulOpposite.op φ • αM R A M G := by
        intro G
        have hG := Ef_rep G
        induction hG using AddSubmonoid.closure_induction with
        | mem G hG =>
          obtain ⟨ψ, m, rfl⟩ := hG
          have e3 : Ef ψ m ∘ₗ φ = Ef (ψ ∘ₗ φ) m := by
            ext a; simp
          rw [e3, αM_Ef, αM_Ef, ← mul_smul]
          rfl
        | zero => simp
        | add G₁ G₂ _ _ h₁ h₂ =>
          rw [LinearMap.add_comp, map_add, map_add, h₁, h₂, smul_add]
      have e1 : evl R A (A ⊗[R] M) ∘ₗ Ef φ G = G ∘ₗ φ := by
        ext a; simp
      have e2 : ((αM R A M).lTensor A) ∘ₗ Ef φ G = Ef φ (αM R A M G) := by
        ext a; simp
      rw [e1, e2, αM_Ef]
      exact key G
    | zero => simp
    | add F₁ F₂ _ _ h₁ h₂ =>
      rw [LinearMap.comp_add, LinearMap.comp_add, map_add, map_add, h₁, h₂]

end FromModule

section Bridge

variable {R : Type u} [CommRing R] {A : Type u} [AddCommGroup A] [Module R A]

noncomputable abbrev TT (R : Type u) [CommRing R] (A : Type u) [AddCommGroup A] [Module R A] :
    Monad (ModuleCat.{u} R) := (ihom.adjunction (ModuleCat.of R A)).toMonad

/-- elements of `T X` as linear maps -/
noncomputable def oL (X : ModuleCat.{u} R) :
    (A →ₗ[R] A ⊗[R] ↑X) ≃ₗ[R] ↑((TT R A).obj X) :=
  (ModuleCat.homLinearEquiv (R := R) (S := R)
    (M := ModuleCat.of R A) (N := ModuleCat.of R A ⊗ X)).symm

@[simp] theorem oL_hom_apply (X : ModuleCat.{u} R) (F : A →ₗ[R] A ⊗[R] ↑X) (a : A) :
    ((oL X F).hom a) = F a := rfl

theorem TT_eta (X : ModuleCat.{u} R) (x : X) :
    ((TT R A).η.app X).hom x = oL X (Ef LinearMap.id x) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rfl

theorem TT_map (X Y : ModuleCat.{u} R) (f : X ⟶ Y) (F : A →ₗ[R] A ⊗[R] ↑X) :
    ((TT R A).map f).hom (oL X F) = oL Y ((f.hom.lTensor A) ∘ₗ F) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rfl

theorem TT_mu (X : ModuleCat.{u} R) (F : A →ₗ[R] A ⊗[R] (A →ₗ[R] A ⊗[R] ↑X)) :
    ((TT R A).μ.app X).hom (oL ((TT R A).obj X)
        (((LinearMap.lTensor A (oL X).toLinearMap)) ∘ₗ F)) = oL X (evl R A (A ⊗[R] ↑X) ∘ₗ F) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have key : ((ihom.ev (ModuleCat.of R A)).app (ModuleCat.of R A ⊗ X)).hom ∘ₗ
      (LinearMap.lTensor A (oL X).toLinearMap) = evl R A (A ⊗[R] ↑X) := by
    rw [ModuleCat.ihom_ev_app, ModuleCat.hom_ofHom]
    apply TensorProduct.ext'
    intro b h
    rfl
  exact congrArg (fun f => f (F a)) key


/-- structure map of an algebra, as a linear map out of `A →ₗ A ⊗ X` -/
noncomputable def αY (Y : Monad.Algebra (TT R A)) : (A →ₗ[R] A ⊗[R] ↑Y.A) →ₗ[R] ↑Y.A :=
  Y.a.hom ∘ₗ (oL (R := R) (A := A) Y.A).toLinearMap

theorem isAlg_αY (Y : Monad.Algebra (TT R A)) : IsAlg (αY Y) where
  unit x := by
    have h := congrArg (fun f => f.hom x) Y.unit
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [TT_eta] at h
    exact h
  assoc F := by
    have h := congrArg (fun f => f.hom (oL ((TT R A).obj Y.A)
        ((LinearMap.lTensor A (oL (R := R) (A := A) Y.A).toLinearMap) ∘ₗ F))) Y.assoc
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [TT_mu, TT_map] at h
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp] at h
    exact h

theorem αY_hom (Y Z : Monad.Algebra (TT R A)) (f : Y ⟶ Z) (F : A →ₗ[R] A ⊗[R] ↑Y.A) :
    f.f.hom (αY Y F) = αY Z ((f.f.hom.lTensor A) ∘ₗ F) := by
  have h := congrArg (fun g => g.hom (oL (R := R) (A := A) Y.A F)) f.h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [TT_map] at h
  exact h.symm

theorem hom_act (Y Z : Monad.Algebra (TT R A)) (f : Y ⟶ Z) (φ : A →ₗ[R] A) (x : Y.A) :
    f.f.hom (act (αY Y) φ x) = act (αY Z) φ (f.f.hom x) := by
  have e : (f.f.hom.lTensor A) ∘ₗ Ef φ x = Ef φ (f.f.hom x) := by
    ext a; simp
  rw [act, αY_hom, e]
  rfl

/-- the functor from algebras to modules over the opposite endomorphism ring -/
noncomputable def Psi : Monad.Algebra (TT R A) ⥤ ModuleCat.{u} (Module.End R A)ᵐᵒᵖ where
  obj Y := @ModuleCat.of (Module.End R A)ᵐᵒᵖ _ Y.A _ (actModule (αY Y) (isAlg_αY Y))
  map {Y Z} f :=
    letI := actModule (αY Y) (isAlg_αY Y)
    letI := actModule (αY Z) (isAlg_αY Z)
    ModuleCat.ofHom (R := (Module.End R A)ᵐᵒᵖ) (X := ModuleCat.of (Module.End R A)ᵐᵒᵖ Y.A)
      (Y := ModuleCat.of (Module.End R A)ᵐᵒᵖ Z.A)
      { toFun := f.f.hom
        map_add' := fun x y => map_add _ x y
        map_smul' := fun s x => hom_act Y Z f s.unop x }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- the structure map as a morphism of modules -/
noncomputable def aMk (X : ModuleCat.{u} R) (α : (A →ₗ[R] A ⊗[R] ↑X) →ₗ[R] ↑X) :
    (TT R A).obj X ⟶ X :=
  let f : ↑((TT R A).obj X) →ₗ[R] ↑X := α ∘ₗ (oL (R := R) (A := A) X).symm.toLinearMap
  ModuleCat.ofHom f

theorem aMk_hom (X : ModuleCat.{u} R) (α : (A →ₗ[R] A ⊗[R] ↑X) →ₗ[R] ↑X)
    (F : A →ₗ[R] A ⊗[R] ↑X) : (aMk (A := A) X α).hom (oL X F) = α F := by
  show α ((oL (R := R) (A := A) X).symm (oL X F)) = α F
  rw [LinearEquiv.symm_apply_apply]

/-- the algebra built from a structure map satisfying the algebra laws -/
noncomputable def mkAlg (X : ModuleCat.{u} R) (α : (A →ₗ[R] A ⊗[R] ↑X) →ₗ[R] ↑X)
    (h : IsAlg α) : Monad.Algebra (TT R A) where
  A := X
  a := aMk X α
  unit := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [TT_eta, aMk_hom]
    exact h.unit x
  assoc := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro G
    obtain ⟨F', rfl⟩ := (oL (R := R) (A := A) ((TT R A).obj X)).surjective G
    have hinv : (oL (R := R) (A := A) X).toLinearMap ∘ₗ (oL (R := R) (A := A) X).symm.toLinearMap
        = LinearMap.id := by
      ext y; simp
    have hF' : F' = (LinearMap.lTensor A (oL (R := R) (A := A) X).toLinearMap) ∘ₗ
        ((LinearMap.lTensor A (oL (R := R) (A := A) X).symm.toLinearMap) ∘ₗ F') := by
      rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, hinv, LinearMap.lTensor_id,
        LinearMap.id_comp]
    generalize (LinearMap.lTensor A (oL (R := R) (A := A) X).symm.toLinearMap) ∘ₗ F' = F at hF'
    subst hF'
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [TT_mu, TT_map]
    have hh : (aMk (A := A) X α).hom ∘ₗ (oL (R := R) (A := A) X).toLinearMap = α :=
      LinearMap.ext fun F => aMk_hom X α F
    have e : (LinearMap.lTensor A (aMk (A := A) X α).hom) ∘ₗ
        ((LinearMap.lTensor A (oL (R := R) (A := A) X).toLinearMap) ∘ₗ F) =
        (LinearMap.lTensor A α) ∘ₗ F := by
      rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, hh]
    rw [e, aMk_hom, aMk_hom]
    exact h.assoc F

theorem αY_mkAlg (X : ModuleCat.{u} R) (α : (A →ₗ[R] A ⊗[R] ↑X) →ₗ[R] ↑X) (h : IsAlg α) :
    αY (mkAlg X α h) = α := by
  ext F
  exact aMk_hom X α F

instance : (Psi (R := R) (A := A)).Faithful where
  map_injective {Y Z} f g hfg := by
    apply Monad.Algebra.Hom.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfg) x

theorem smul_eq_act (Y : Monad.Algebra (TT R A)) (r : R) (x : Y.A) :
    r • x = act (αY Y) (r • LinearMap.id) x := by
  rw [act_smul_left, act_one _ (isAlg_αY Y)]

/-- the underlying function of a morphism between the modules of algebras -/
noncomputable def hFun {Y Z : Monad.Algebra (TT R A)} (h : Psi.obj Y ⟶ Psi.obj Z) : Y.A → Z.A :=
  fun x => h.hom x

theorem hFun_add {Y Z : Monad.Algebra (TT R A)} (h : Psi.obj Y ⟶ Psi.obj Z) (x y : Y.A) :
    hFun h (x + y) = hFun h x + hFun h y :=
  map_add h.hom x y

theorem hFun_act {Y Z : Monad.Algebra (TT R A)} (h : Psi.obj Y ⟶ Psi.obj Z) (φ : A →ₗ[R] A)
    (x : Y.A) : hFun h (act (αY Y) φ x) = act (αY Z) φ (hFun h x) :=
  h.hom.map_smul (MulOpposite.op φ) x

instance [Module.Finite R A] [Module.Projective R A] : (Psi (R := R) (A := A)).Full where
  map_surjective {Y Z} h := by
    let g : ↑Y.A →ₗ[R] ↑Z.A :=
      { toFun := hFun h
        map_add' := hFun_add h
        map_smul' := fun r x => by
          rw [smul_eq_act, smul_eq_act, hFun_act]
          rfl }
    have hg : ∀ F : A →ₗ[R] A ⊗[R] ↑Y.A,
        g (αY Y F) = αY Z ((g.lTensor A) ∘ₗ F) :=
      hom_of_act (αY Y) (αY Z) g (fun φ x => hFun_act h φ x)
    refine ⟨⟨ModuleCat.ofHom g, ?_⟩, ?_⟩
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro G
      obtain ⟨F, rfl⟩ := (oL (R := R) (A := A) Y.A).surjective G
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [TT_map]
      exact (hg F).symm
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl

instance [Module.Finite R A] [Module.Projective R A] : (Psi (R := R) (A := A)).EssSurj where
  mem_essImage M := by
    let _ : Module R ↑M := Module.compHom ↑M (algebraMap R (Module.End R A)ᵐᵒᵖ)
    have : IsScalarTower R (Module.End R A)ᵐᵒᵖ ↑M :=
      IsScalarTower.of_algebraMap_smul (fun r x => rfl)
    refine ⟨mkAlg (A := A) (ModuleCat.of R ↑M) (αM R A ↑M) isAlg_αM, ⟨?_⟩⟩
    letI := actModule (αY (mkAlg (A := A) (ModuleCat.of R ↑M) (αM R A ↑M) isAlg_αM))
      (isAlg_αY (mkAlg (A := A) (ModuleCat.of R ↑M) (αM R A ↑M) isAlg_αM))
    let e : ↑(mkAlg (A := A) (ModuleCat.of R ↑M) (αM R A ↑M) isAlg_αM).A ≃ₗ[(Module.End R A)ᵐᵒᵖ] ↑M :=
      { toFun := fun x => x
        invFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun s x => by
          show act (αY (mkAlg (A := A) (ModuleCat.of R ↑M) (αM R A ↑M) isAlg_αM)) s.unop x =
            s • (id (α := ↑M) x)
          rw [act, αY_mkAlg]
          exact (αM_Ef (R := R) (A := A) (M := ↑M) s.unop x).trans
            (by rw [MulOpposite.op_unop]; rfl)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.toModuleIso

end Bridge

theorem OMA.solution : type_of% @OMA.S_mo_338522.main := by
  intro R _ A _ _ _ _
  have : (Psi (R := R) (A := A)).IsEquivalence := {}
  exact ⟨(Psi (R := R) (A := A)).asEquivalence⟩

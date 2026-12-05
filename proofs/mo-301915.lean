import OMAStatements.S_mo_301915

open CategoryTheory AlgebraicTopology OMA.S_mo_301915

namespace OMA.P_mo_301915

/-! ## Functoriality, FreeAbelianGroup, ShortComplex, and differential helpers -/

lemma freeAbelianGroup_hom_ext {α M : Type*} [AddCommGroup M]
    {f g : FreeAbelianGroup α →+ M}
    (h : ∀ a, f (FreeAbelianGroup.of a) = g (FreeAbelianGroup.of a)) : f = g :=
  FreeAbelianGroup.lift.symm.injective (funext h)

lemma freeAbelianGroup_lift_of {α M : Type*} [AddCommGroup M] (f : α → M) (a : α) :
    FreeAbelianGroup.lift f (FreeAbelianGroup.of a) = f a :=
  congrFun (FreeAbelianGroup.lift.left_inv f) a

lemma chainMap_comp {Z₁ Z₂ Z₃ : SSet.{0}} (φ : Z₁ ⟶ Z₂) (ψ : Z₂ ⟶ Z₃) :
    chainMap (φ ≫ ψ) = chainMap φ ≫ chainMap ψ := by
  dsimp only [chainMap, chainComplex]
  rw [Functor.whiskerRight_comp, Functor.map_comp]

lemma chainMap_id (Z : SSet.{0}) :
    chainMap (𝟙 Z) = 𝟙 (chainComplex Z) := by
  dsimp only [chainMap, chainComplex]
  simp

lemma homologyMap_comp {Z₁ Z₂ Z₃ : SSet.{0}} (φ : Z₁ ⟶ Z₂) (ψ : Z₂ ⟶ Z₃) (k : ℕ) :
    homologyMap (φ ≫ ψ) k = homologyMap φ k ≫ homologyMap ψ k := by
  dsimp only [homologyMap]
  rw [chainMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

lemma homologyMap_id (Z : SSet.{0}) (k : ℕ) :
    homologyMap (𝟙 Z) k = 𝟙 (homology Z k) := by
  dsimp only [homologyMap]
  rw [chainMap_id, HomologicalComplex.homologyMap_id]
  rfl

lemma injective_of_retract {A B : SSet.{0}} (g : A ⟶ B) (r : B ⟶ A) (hgr : g ≫ r = 𝟙 A) (k : ℕ) :
    Function.Injective (homologyMap g k) := by
  intro x y hxy
  have h1 := congrArg (homologyMap r k) hxy
  change (homologyMap g k ≫ homologyMap r k) x = (homologyMap g k ≫ homologyMap r k) y at h1
  rw [← homologyMap_comp, hgr, homologyMap_id] at h1
  exact h1

lemma surjective_of_section {A B : SSet.{0}} (g : A ⟶ B) (s : B ⟶ A) (hsg : s ≫ g = 𝟙 B) (k : ℕ) :
    Function.Surjective (homologyMap g k) := by
  intro y
  refine ⟨homologyMap s k y, ?_⟩
  change (homologyMap s k ≫ homologyMap g k) y = y
  rw [← homologyMap_comp, hsg, homologyMap_id]
  rfl

noncomputable def hcDescHomology {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    (K : ChainComplex C ℕ) (k : ℕ) [K.HasHomology k] {A : C}
    (φ : K.cycles k ⟶ A) (hφ : K.toCycles ((ComplexShape.down ℕ).prev k) k ≫ φ = 0) :
    K.homology k ⟶ A :=
  (K.sc k).descHomology φ hφ

lemma hcDescHomology_π {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    (K : ChainComplex C ℕ) (k : ℕ) [K.HasHomology k] {A : C}
    (φ : K.cycles k ⟶ A) (hφ : K.toCycles ((ComplexShape.down ℕ).prev k) k ≫ φ = 0) :
    K.homologyπ k ≫ hcDescHomology K k φ hφ = φ :=
  (K.sc k).π_descHomology φ hφ

lemma addCommGrp_finset_sum_apply {A B : AddCommGrpCat.{0}} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → (A ⟶ B)) (y : A) :
    (∑ i ∈ s, F i) y = ∑ i ∈ s, (F i) y := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (F a) y + (∑ i ∈ s, F i) y = _
    rw [ih]

lemma chainComplex_d_apply (Z : SSet.{0}) (n : ℕ)
    (y : ((Z ⋙ AddCommGrpCat.free.{0}).obj (Opposite.op (SimplexCategory.mk (n + 1))))) :
    ((chainComplex Z).d (n + 1) n) y =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        FreeAbelianGroup.map (Z.map (SimplexCategory.δ i).op)
          (y : FreeAbelianGroup (Z.obj (Opposite.op (SimplexCategory.mk (n + 1))))) := by
  change (((alternatingFaceMapComplex AddCommGrpCat.{0}).obj
    (Z ⋙ AddCommGrpCat.free.{0})).d (n + 1) n) y = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
  rw [addCommGrp_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

lemma chainComplex_d_of (Z : SSet.{0}) (n : ℕ)
    (x : Z.obj (Opposite.op (SimplexCategory.mk (n + 1)))) :
    ((chainComplex Z).d (n + 1) n)
      (FreeAbelianGroup.of x : FreeAbelianGroup (Z.obj (Opposite.op (SimplexCategory.mk (n + 1))))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        FreeAbelianGroup.of (Z.map (SimplexCategory.δ i).op x) := by
  exact chainComplex_d_apply Z n (FreeAbelianGroup.of x)

lemma chainMap_f_apply {Z₁ Z₂ : SSet.{0}} (φ : Z₁ ⟶ Z₂) (k : ℕ)
    (y : FreeAbelianGroup (Z₁.obj (Opposite.op (SimplexCategory.mk k)))) :
    ((chainMap φ).f k) y =
      FreeAbelianGroup.map (φ.app (Opposite.op (SimplexCategory.mk k))) y := by
  dsimp only [chainMap, chainComplex]
  rw [alternatingFaceMapComplex_map_f]
  rfl

/-! ## Constant-in-horizontal-direction bisimplicial sets -/

def mkBiSSet (A : SSet.{0}) : BiSSet where
  obj _ := A
  map _ := 𝟙 A
  map_id _ := rfl
  map_comp _ _ := by simp

def mkBiSSetMap {A B : SSet.{0}} (g : A ⟶ B) : mkBiSSet A ⟶ mkBiSSet B where
  app _ := g
  naturality _ _ _ := rfl

def diagMkIso (A : SSet.{0}) : diag (mkBiSSet A) ≅ A where
  hom :=
    { app := fun _ => 𝟙 _
      naturality := fun {_ _} _ => by dsimp [diag, mkBiSSet]; simp }
  inv :=
    { app := fun _ => 𝟙 _
      naturality := fun {_ _} _ => by dsimp [diag, mkBiSSet]; simp }
  hom_inv_id := by apply NatTrans.ext; funext m; dsimp [diag, mkBiSSet]; simp
  inv_hom_id := by apply NatTrans.ext; funext m; dsimp [diag, mkBiSSet]; simp

lemma diagMkIso_natural {A B : SSet.{0}} (g : A ⟶ B) :
    diagMap (mkBiSSetMap g) ≫ (diagMkIso B).hom = (diagMkIso A).hom ≫ g := by
  apply NatTrans.ext
  funext m
  dsimp [diag, diagMap, mkBiSSet, mkBiSSetMap, diagMkIso]
  simp

lemma injective_of_diag_mkBiSSet {A B : SSet.{0}} (g : A ⟶ B) (k : ℕ)
    (hinj : Function.Injective (homologyMap (diagMap (mkBiSSetMap g)) k)) :
    Function.Injective (homologyMap g k) := by
  have hinj1 : Function.Injective (homologyMap (diagMkIso A).inv k) :=
    injective_of_retract (diagMkIso A).inv (diagMkIso A).hom (diagMkIso A).inv_hom_id k
  have hinj2 : Function.Injective (homologyMap (diagMkIso B).hom k) :=
    injective_of_retract (diagMkIso B).hom (diagMkIso B).inv (diagMkIso B).hom_inv_id k
  have hcomp : homologyMap g k =
      homologyMap (diagMkIso A).inv k ≫
        homologyMap (diagMap (mkBiSSetMap g)) k ≫
          homologyMap (diagMkIso B).hom k := by
    rw [← homologyMap_comp, ← homologyMap_comp]
    congr 1
  rw [hcomp]
  intro x y hxy
  exact hinj1 (hinj (hinj2 hxy))

lemma surjective_of_diag_mkBiSSet {A B : SSet.{0}} (g : A ⟶ B) (k : ℕ)
    (hsurj : Function.Surjective (homologyMap (diagMap (mkBiSSetMap g)) k)) :
    Function.Surjective (homologyMap g k) := by
  have hsurj1 : Function.Surjective (homologyMap (diagMkIso A).inv k) :=
    surjective_of_section (diagMkIso A).inv (diagMkIso A).hom (diagMkIso A).hom_inv_id k
  have hsurj2 : Function.Surjective (homologyMap (diagMkIso B).hom k) :=
    surjective_of_section (diagMkIso B).hom (diagMkIso B).inv (diagMkIso B).inv_hom_id k
  have hcomp : homologyMap g k =
      homologyMap (diagMkIso A).inv k ≫
        homologyMap (diagMap (mkBiSSetMap g)) k ≫
          homologyMap (diagMkIso B).hom k := by
    rw [← homologyMap_comp, ← homologyMap_comp]
    congr 1
  rw [hcomp]
  exact hsurj2.comp (hsurj.comp hsurj1)

def colMkRetract {A B : SSet.{0}} (_g : A ⟶ B) (n : ℕ)
    (r : B.obj (Opposite.op (SimplexCategory.mk n)) ⟶ A.obj (Opposite.op (SimplexCategory.mk n))) :
    col (mkBiSSet B) n ⟶ col (mkBiSSet A) n where
  app _ := r
  naturality _ _ _ := rfl

lemma col_mkBiSSet_inj {A B : SSet.{0}} (g : A ⟶ B) (n k : ℕ)
    (r : B.obj (Opposite.op (SimplexCategory.mk n)) ⟶ A.obj (Opposite.op (SimplexCategory.mk n)))
    (hr : g.app (Opposite.op (SimplexCategory.mk n)) ≫ r = 𝟙 _) :
    Function.Injective (homologyMap (colMap (mkBiSSetMap g) n) k) := by
  refine injective_of_retract _ (colMkRetract g n r) ?_ k
  apply NatTrans.ext; funext m
  exact hr

lemma col_mkBiSSet_surj {A B : SSet.{0}} (g : A ⟶ B) (n k : ℕ)
    (s : B.obj (Opposite.op (SimplexCategory.mk n)) ⟶ A.obj (Opposite.op (SimplexCategory.mk n)))
    (hs : s ≫ g.app (Opposite.op (SimplexCategory.mk n)) = 𝟙 _) :
    Function.Surjective (homologyMap (colMap (mkBiSSetMap g) n) k) := by
  refine surjective_of_section _ (colMkRetract g n s) ?_ k
  apply NatTrans.ext; funext m
  exact hs

/-! ## Counterexample 1: Disproof of InjectiveProp via S^0 ↪ Δ^1 -/

def constSSet (T : Type 0) : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj T

def delta1 : SSet.{0} where
  obj m := m.unop ⟶ SimplexCategory.mk 1
  map {m₁ m₂} α := TypeCat.ofHom fun f => α.unop ≫ f
  map_id m := by ext f; rfl
  map_comp f g := by ext h; rfl

def constFin2 (m : SimplexCategoryᵒᵖ) (b : Fin 2) : delta1.obj m :=
  SimplexCategory.Hom.mk (OrderHom.const _ b)

def gInj : constSSet Bool ⟶ delta1 where
  app m := TypeCat.ofHom fun b => cond b (constFin2 m 1) (constFin2 m 0)
  naturality m₁ m₂ α := by
    ext b
    cases b <;> rfl

def rInj (n : ℕ) :
    delta1.obj (Opposite.op (SimplexCategory.mk n)) ⟶
      (constSSet Bool).obj (Opposite.op (SimplexCategory.mk n)) :=
  TypeCat.ofHom fun f => decide (f.toOrderHom 0 = 1)

lemma gInj_comp_rInj (n : ℕ) :
    gInj.app (Opposite.op (SimplexCategory.mk n)) ≫ rInj n = 𝟙 _ := by
  ext b
  cases b
  · change decide ((constFin2 (Opposite.op (SimplexCategory.mk n)) 0).toOrderHom 0 = 1) = false
    rfl
  · change decide ((constFin2 (Opposite.op (SimplexCategory.mk n)) 1).toOrderHom 0 = 1) = true
    rfl

lemma chainComplex_constBool_d_zero (m : ℕ) :
    (chainComplex (constSSet Bool)).d m 0 = 0 := by
  by_cases hm : m = 1
  · subst hm
    apply AddCommGrpCat.hom_ext
    apply freeAbelianGroup_hom_ext
    intro x
    change ((chainComplex (constSSet Bool)).d 1 0) (FreeAbelianGroup.of x) = 0
    rw [chainComplex_d_of, Fin.sum_univ_two]
    have h0 : (constSSet Bool).map (SimplexCategory.δ (0 : Fin 2)).op x = x := rfl
    have h1 : (constSSet Bool).map (SimplexCategory.δ (1 : Fin 2)).op x = x := rfl
    rw [h0, h1]
    simp; rfl
  · exact (chainComplex (constSSet Bool)).shape m 0 (by simp [ComplexShape.down, Ne.symm hm])

lemma not_injectiveProp : ¬ InjectiveProp := by
  intro hInj
  have hcol : ∀ n k : ℕ, Function.Injective (homologyMap (colMap (mkBiSSetMap gInj) n) k) :=
    fun n k => col_mkBiSSet_inj gInj n k (rInj n) (gInj_comp_rInj n)
  have hdiag0 : Function.Injective (homologyMap gInj 0) :=
    injective_of_diag_mkBiSSet gInj 0 (hInj (mkBiSSet (constSSet Bool)) (mkBiSSet delta1)
      (mkBiSSetMap gInj) hcol 0)
  let K := chainComplex (constSSet Bool)
  let L := chainComplex delta1
  let b0 : (constSSet Bool).obj (Opposite.op (SimplexCategory.mk 0)) := false
  let b1 : (constSSet Bool).obj (Opposite.op (SimplexCategory.mk 0)) := true
  let z0 : FreeAbelianGroup ((constSSet Bool).obj (Opposite.op (SimplexCategory.mk 0))) :=
    FreeAbelianGroup.of b1 - FreeAbelianGroup.of b0
  let z_hom : AddCommGrpCat.of ℤ ⟶ K.X 0 :=
    AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ℤ => n • z0) (fun a b => add_smul a b z0))
  have hzg : z_hom ≫ K.d 0 ((ComplexShape.down ℕ).next 0) = 0 := by
    rw [K.shape 0 _ (by simp [ComplexShape.down]), Limits.comp_zero]
  let z_cyc : AddCommGrpCat.of ℤ ⟶ K.cycles 0 := K.liftCycles z_hom _ rfl hzg
  let z_H : AddCommGrpCat.of ℤ ⟶ K.homology 0 := z_cyc ≫ K.homologyπ 0
  let evalFun : (constSSet Bool).obj (Opposite.op (SimplexCategory.mk 0)) → ℤ :=
    fun b => cond b (1 : ℤ) 0
  let eval : K.X 0 ⟶ AddCommGrpCat.of ℤ :=
    AddCommGrpCat.ofHom (FreeAbelianGroup.lift evalFun)
  have heval_d : K.toCycles ((ComplexShape.down ℕ).prev 0) 0 ≫ (K.iCycles 0 ≫ eval) = 0 := by
    rw [← Category.assoc, K.toCycles_i, chainComplex_constBool_d_zero, Limits.zero_comp]
  let evalH : K.homology 0 ⟶ AddCommGrpCat.of ℤ :=
    hcDescHomology K 0 (K.iCycles 0 ≫ eval) heval_d
  have hne : z_H 1 ≠ 0 := by
    intro h0
    have h1 : (z_H ≫ evalH) 1 = 0 := by
      change evalH (z_H 1) = 0; rw [h0, map_zero]
    have h2 : z_H ≫ evalH = z_hom ≫ eval := by
      calc z_H ≫ evalH
          = z_cyc ≫ (K.homologyπ 0 ≫ hcDescHomology K 0 (K.iCycles 0 ≫ eval) heval_d) :=
            Category.assoc _ _ _
        _ = (z_cyc ≫ K.iCycles 0) ≫ eval := by rw [hcDescHomology_π, ← Category.assoc]
        _ = z_hom ≫ eval := by rw [K.liftCycles_i]
    rw [h2] at h1
    change eval (z_hom 1) = 0 at h1
    have hz1 : z_hom 1 = z0 := one_zsmul z0
    rw [hz1] at h1
    have hev : eval z0 = 1 := by
      change (FreeAbelianGroup.lift evalFun) (FreeAbelianGroup.of b1 - FreeAbelianGroup.of b0) = 1
      rw [(FreeAbelianGroup.lift evalFun).map_sub, freeAbelianGroup_lift_of, freeAbelianGroup_lift_of]
      rfl
    rw [hev] at h1
    exact one_ne_zero h1
  let σ : delta1.obj (Opposite.op (SimplexCategory.mk 1)) := 𝟙 (SimplexCategory.mk 1)
  let σ_hom : AddCommGrpCat.of ℤ ⟶ L.X 1 :=
    AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ℤ => n • FreeAbelianGroup.of σ)
      (fun a b => add_smul a b _))
  have hbd : z_hom ≫ (chainMap gInj).f 0 = σ_hom ≫ L.d 1 0 := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    have hz1 : z_hom 1 = z0 := one_zsmul z0
    have hσ1 : σ_hom 1 = FreeAbelianGroup.of σ := one_zsmul (FreeAbelianGroup.of σ)
    have hstep1 : (z_hom ≫ (chainMap gInj).f 0) 1 =
        FreeAbelianGroup.of (constFin2 (Opposite.op (SimplexCategory.mk 0)) 1) -
          FreeAbelianGroup.of (constFin2 (Opposite.op (SimplexCategory.mk 0)) 0) := by
      change (chainMap gInj).f 0 (z_hom 1) = _
      rw [hz1]
      have hsub : ((chainMap gInj).f 0) z0 =
          ((chainMap gInj).f 0) (FreeAbelianGroup.of b1) -
            ((chainMap gInj).f 0) (FreeAbelianGroup.of b0) :=
        ((chainMap gInj).f 0).hom.map_sub (FreeAbelianGroup.of b1) (FreeAbelianGroup.of b0)
      rw [hsub, chainMap_f_apply, chainMap_f_apply,
        FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply]
      rfl
    have hstep2 : (σ_hom ≫ L.d 1 0) 1 =
        FreeAbelianGroup.of (constFin2 (Opposite.op (SimplexCategory.mk 0)) 1) -
          FreeAbelianGroup.of (constFin2 (Opposite.op (SimplexCategory.mk 0)) 0) := by
      change L.d 1 0 (σ_hom 1) = _
      rw [hσ1]
      dsimp only [L]
      rw [chainComplex_d_of, Fin.sum_univ_two]
      have hd0 : delta1.map (SimplexCategory.δ (0 : Fin 2)).op σ =
          constFin2 (Opposite.op (SimplexCategory.mk 0)) 1 := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
      have hd1 : delta1.map (SimplexCategory.δ (1 : Fin 2)).op σ =
          constFin2 (Opposite.op (SimplexCategory.mk 0)) 0 := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
      rw [hd0, hd1]
      simp [sub_eq_add_neg]; rfl
    have heq1 : (z_hom ≫ (chainMap gInj).f 0) 1 = (σ_hom ≫ L.d 1 0) 1 := hstep1.trans hstep2.symm
    have hzn : (z_hom ≫ (chainMap gInj).f 0) n = n • (z_hom ≫ (chainMap gInj).f 0) 1 := by
      have hmap := (z_hom ≫ (chainMap gInj).f 0).hom.map_zsmul n (1 : ℤ)
      rwa [smul_eq_mul, mul_one] at hmap
    have hσn : (σ_hom ≫ L.d 1 0) n = n • (σ_hom ≫ L.d 1 0) 1 := by
      have hmap := (σ_hom ≫ L.d 1 0).hom.map_zsmul n (1 : ℤ)
      rwa [smul_eq_mul, mul_one] at hmap
    change (z_hom ≫ (chainMap gInj).f 0) n = (σ_hom ≫ L.d 1 0) n
    rw [hzn, hσn, heq1]
  have hcyc_eq : z_cyc ≫ HomologicalComplex.cyclesMap (chainMap gInj) 0 =
      σ_hom ≫ L.toCycles 1 0 := by
    rw [← cancel_mono (L.iCycles 0), Category.assoc, Category.assoc,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.toCycles_i,
      ← Category.assoc, K.liftCycles_i]
    exact hbd
  have hzero : homologyMap gInj 0 (z_H 1) = 0 := by
    change (z_H ≫ HomologicalComplex.homologyMap (chainMap gInj) 0) 1 = 0
    have hcomp0 : z_H ≫ HomologicalComplex.homologyMap (chainMap gInj) 0 = 0 := by
      calc z_H ≫ HomologicalComplex.homologyMap (chainMap gInj) 0
          = z_cyc ≫ K.homologyπ 0 ≫ HomologicalComplex.homologyMap (chainMap gInj) 0 :=
            Category.assoc _ _ _
        _ = z_cyc ≫ HomologicalComplex.cyclesMap (chainMap gInj) 0 ≫ L.homologyπ 0 := by
            rw [HomologicalComplex.homologyπ_naturality]
        _ = (z_cyc ≫ HomologicalComplex.cyclesMap (chainMap gInj) 0) ≫ L.homologyπ 0 :=
            (Category.assoc _ _ _).symm
        _ = σ_hom ≫ (L.toCycles 1 0 ≫ L.homologyπ 0) := by
            rw [hcyc_eq, Category.assoc]
        _ = 0 := by rw [L.toCycles_comp_homologyπ, Limits.comp_zero]
    rw [hcomp0]
    rfl
  have hzero0 : homologyMap gInj 0 0 = 0 := (homologyMap gInj 0).hom.map_zero
  exact hne (hdiag0 (hzero.trans hzero0.symm))

/-! ## Counterexample 2: Disproof of SurjectiveProp via Δ^1 → S^1 -/

def circleSetoid (m : SimplexCategoryᵒᵖ) : Setoid (delta1.obj m) where
  r f g := f = g ∨ ((∀ i, f.toOrderHom i = f.toOrderHom 0) ∧ (∀ j, g.toOrderHom j = g.toOrderHom 0))
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by rintro x y (rfl | ⟨hx, hy⟩); exact Or.inl rfl; exact Or.inr ⟨hy, hx⟩
      trans := by
        rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy', hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩ }

def circle : SSet.{0} where
  obj m := Quotient (circleSetoid m)
  map {m₁ m₂} α := TypeCat.ofHom <| Quotient.lift
    (fun f => Quotient.mk (circleSetoid m₂) (delta1.map α f))
    (by
      intro f g hfg
      apply Quotient.sound
      rcases hfg with rfl | ⟨hf, hg⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨fun i => ?_, fun j => ?_⟩
        · exact hf (α.unop.toOrderHom i) |>.trans (hf (α.unop.toOrderHom 0)).symm
        · exact hg (α.unop.toOrderHom j) |>.trans (hg (α.unop.toOrderHom 0)).symm)
  map_id m := by
    ext x
    refine Quotient.inductionOn x fun f => ?_
    change Quotient.mk (circleSetoid m) (delta1.map (𝟙 m) f) = Quotient.mk (circleSetoid m) f
    have hid : delta1.map (𝟙 m) f = f := Category.id_comp (f : m.unop ⟶ SimplexCategory.mk 1)
    rw [hid]
  map_comp f g := by
    ext x
    refine Quotient.inductionOn x fun h => rfl

def gSurj : delta1 ⟶ circle where
  app m := TypeCat.ofHom (Quotient.mk (circleSetoid m))
  naturality _ _ _ := rfl

noncomputable def sSurj (n : ℕ) :
    circle.obj (Opposite.op (SimplexCategory.mk n)) ⟶
      delta1.obj (Opposite.op (SimplexCategory.mk n)) :=
  TypeCat.ofHom Quotient.out

lemma sSurj_comp_gSurj (n : ℕ) :
    sSurj n ≫ gSurj.app (Opposite.op (SimplexCategory.mk n)) = 𝟙 _ := by
  ext y
  exact Quotient.out_eq y

def h1ConeFun : delta1.obj (Opposite.op (SimplexCategory.mk 1)) →
    delta1.obj (Opposite.op (SimplexCategory.mk 2)) :=
  fun f => SimplexCategory.Hom.mk
    ⟨fun i => match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => f.toOrderHom 0
      | ⟨2, _⟩ => f.toOrderHom 1,
     by
       intro a b hab
       fin_cases a <;> fin_cases b
       · exact le_rfl
       · exact Fin.zero_le _
       · exact Fin.zero_le _
       · exact absurd hab (by decide)
       · exact le_rfl
       · exact f.toOrderHom.monotone (by decide)
       · exact absurd hab (by decide)
       · exact absurd hab (by decide)
       · exact le_rfl⟩

def h0ConeFun : delta1.obj (Opposite.op (SimplexCategory.mk 0)) →
    delta1.obj (Opposite.op (SimplexCategory.mk 1)) :=
  fun v => SimplexCategory.Hom.mk
    ⟨fun i => match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => v.toOrderHom 0,
     by
       intro a b hab
       fin_cases a <;> fin_cases b
       · exact le_rfl
       · exact Fin.zero_le _
       · exact absurd hab (by decide)
       · exact le_rfl⟩

lemma delta1_cone_homotopy :
    let K := chainComplex delta1
    let h1 : K.X 1 ⟶ K.X 2 := AddCommGrpCat.ofHom (FreeAbelianGroup.map h1ConeFun)
    let h0 : K.X 0 ⟶ K.X 1 := AddCommGrpCat.ofHom (FreeAbelianGroup.map h0ConeFun)
    h1 ≫ K.d 2 1 + K.d 1 0 ≫ h0 = 𝟙 (K.X 1) := by
  intro K h1 h0
  apply AddCommGrpCat.hom_ext
  apply freeAbelianGroup_hom_ext
  intro f
  change K.d 2 1 (FreeAbelianGroup.of (h1ConeFun f)) +
      h0 (K.d 1 0 (FreeAbelianGroup.of f)) = FreeAbelianGroup.of f
  dsimp only [K]
  rw [chainComplex_d_of, chainComplex_d_of, Fin.sum_univ_three, Fin.sum_univ_two]
  have hd0 : delta1.map (SimplexCategory.δ (0 : Fin 3)).op (h1ConeFun f) = f := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  have hd1 : delta1.map (SimplexCategory.δ (1 : Fin 3)).op (h1ConeFun f) =
      h0ConeFun (delta1.map (SimplexCategory.δ (0 : Fin 2)).op f) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  have hd2 : delta1.map (SimplexCategory.δ (2 : Fin 3)).op (h1ConeFun f) =
      h0ConeFun (delta1.map (SimplexCategory.δ (1 : Fin 2)).op f) := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
  rw [hd0, hd1, hd2]
  have h0_eval : ∀ x : FreeAbelianGroup (delta1.obj (Opposite.op (SimplexCategory.mk 0))),
      h0 x = FreeAbelianGroup.map h0ConeFun x := fun _ => rfl
  rw [h0_eval, map_add, map_zsmul, map_zsmul]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, pow_two,
    mul_neg, mul_one, neg_neg, one_zsmul, neg_one_zsmul, FreeAbelianGroup.map_of_apply]
  abel

lemma delta1_H1_eq_zero (x : (chainComplex delta1).homology 1) : x = 0 := by
  let K := chainComplex delta1
  let h1 : K.X 1 ⟶ K.X 2 := AddCommGrpCat.ofHom (FreeAbelianGroup.map h1ConeFun)
  let h0 : K.X 0 ⟶ K.X 1 := AddCommGrpCat.ofHom (FreeAbelianGroup.map h0ConeFun)
  have hnext1 : (ComplexShape.down ℕ).next 1 = 0 :=
    (ComplexShape.down ℕ).next_eq' (by simp [ComplexShape.down])
  have hi_d10 : K.iCycles 1 ≫ K.d 1 0 = 0 := by
    rw [← hnext1]; exact K.iCycles_d 1 _
  have hid : K.iCycles 1 = (K.iCycles 1 ≫ h1 ≫ K.toCycles 2 1) ≫ K.iCycles 1 := by
    calc K.iCycles 1
        = K.iCycles 1 ≫ 𝟙 (K.X 1) := (Category.comp_id _).symm
      _ = K.iCycles 1 ≫ (h1 ≫ K.d 2 1 + K.d 1 0 ≫ h0) := by rw [delta1_cone_homotopy]
      _ = K.iCycles 1 ≫ h1 ≫ K.d 2 1 + (K.iCycles 1 ≫ K.d 1 0) ≫ h0 := by
          simp [Preadditive.comp_add]
      _ = K.iCycles 1 ≫ h1 ≫ K.d 2 1 := by rw [hi_d10, Limits.zero_comp, add_zero]
      _ = (K.iCycles 1 ≫ h1 ≫ K.toCycles 2 1) ≫ K.iCycles 1 := by
          rw [Category.assoc, Category.assoc, K.toCycles_i]
  have hcyc : 𝟙 (K.cycles 1) = K.iCycles 1 ≫ h1 ≫ K.toCycles 2 1 :=
    (cancel_mono (K.iCycles 1)).mp (by simpa using hid)
  have hpi0 : K.homologyπ 1 = 0 := by
    calc K.homologyπ 1
        = 𝟙 (K.cycles 1) ≫ K.homologyπ 1 := (Category.id_comp _).symm
      _ = (K.iCycles 1 ≫ h1 ≫ K.toCycles 2 1) ≫ K.homologyπ 1 := by rw [hcyc]
      _ = K.iCycles 1 ≫ h1 ≫ (K.toCycles 2 1 ≫ K.homologyπ 1) := by simp [Category.assoc]
      _ = 0 := by rw [K.toCycles_comp_homologyπ, Limits.comp_zero, Limits.comp_zero]
  have hzero : 𝟙 (K.homology 1) = 0 := by
    rw [← cancel_epi (K.homologyπ 1), hpi0, Category.comp_id, Limits.comp_zero]
  have hx : (𝟙 (K.homology 1)) x = (0 : K.homology 1 ⟶ K.homology 1) x := congrArg (fun f => f x) hzero
  simpa using hx

def deg1Fun : circle.obj (Opposite.op (SimplexCategory.mk 1)) → ℤ :=
  Quotient.lift (fun f => if f.toOrderHom 0 = f.toOrderHom 1 then 0 else 1) (by
    intro f g hfg
    rcases hfg with rfl | ⟨hf, hg⟩
    · rfl
    · have hf1 := hf 1
      have hg1 := hg 1
      simp [hf1, hg1])

lemma not_surjectiveProp : ¬ SurjectiveProp := by
  intro hSurj
  have hcol : ∀ n k : ℕ, Function.Surjective (homologyMap (colMap (mkBiSSetMap gSurj) n) k) :=
    fun n k => col_mkBiSSet_surj gSurj n k (sSurj n) (sSurj_comp_gSurj n)
  have hdiag1 : Function.Surjective (homologyMap gSurj 1) :=
    surjective_of_diag_mkBiSSet gSurj 1 (hSurj (mkBiSSet delta1) (mkBiSSet circle)
      (mkBiSSetMap gSurj) hcol 1)
  let L := chainComplex circle
  let deg : L.X 1 ⟶ AddCommGrpCat.of ℤ := AddCommGrpCat.ofHom (FreeAbelianGroup.lift deg1Fun)
  have hdeg_d : ∀ m : ℕ, L.d m 1 ≫ deg = 0 := by
    intro m
    by_cases hm : m = 2
    · subst hm
      apply AddCommGrpCat.hom_ext
      apply freeAbelianGroup_hom_ext
      intro x
      refine Quotient.inductionOn x fun τ => ?_
      let qτ : circle.obj (Opposite.op (SimplexCategory.mk 2)) := Quotient.mk (circleSetoid _) τ
      change deg (L.d 2 1 (FreeAbelianGroup.of qτ)) = 0
      dsimp only [L]
      rw [chainComplex_d_of, Fin.sum_univ_three]
      let degFun : FreeAbelianGroup (circle.obj (Opposite.op (SimplexCategory.mk 1))) →+ ℤ :=
        FreeAbelianGroup.lift deg1Fun
      change degFun
          ((-1 : ℤ) ^ 0 • FreeAbelianGroup.of (circle.map (SimplexCategory.δ (0 : Fin 3)).op qτ) +
            (-1 : ℤ) ^ 1 • FreeAbelianGroup.of (circle.map (SimplexCategory.δ (1 : Fin 3)).op qτ) +
            (-1 : ℤ) ^ 2 • FreeAbelianGroup.of (circle.map (SimplexCategory.δ (2 : Fin 3)).op qτ)) = 0
      rw [degFun.map_add, degFun.map_add, degFun.map_zsmul, degFun.map_zsmul, degFun.map_zsmul]
      have hdeg_of : ∀ c : circle.obj (Opposite.op (SimplexCategory.mk 1)),
          degFun (FreeAbelianGroup.of c) = deg1Fun c := freeAbelianGroup_lift_of deg1Fun
      rw [hdeg_of, hdeg_of, hdeg_of]
      have hd0 : circle.map (SimplexCategory.δ (0 : Fin 3)).op qτ =
          Quotient.mk (circleSetoid _) (delta1.map (SimplexCategory.δ (0 : Fin 3)).op τ) := rfl
      have hd1 : circle.map (SimplexCategory.δ (1 : Fin 3)).op qτ =
          Quotient.mk (circleSetoid _) (delta1.map (SimplexCategory.δ (1 : Fin 3)).op τ) := rfl
      have hd2 : circle.map (SimplexCategory.δ (2 : Fin 3)).op qτ =
          Quotient.mk (circleSetoid _) (delta1.map (SimplexCategory.δ (2 : Fin 3)).op τ) := rfl
      rw [hd0, hd1, hd2]
      change (-1 : ℤ) ^ 0 • (if (SimplexCategory.δ (0 : Fin 3) ≫ τ).toOrderHom 0 =
              (SimplexCategory.δ (0 : Fin 3) ≫ τ).toOrderHom 1 then 0 else 1) +
          (-1 : ℤ) ^ 1 • (if (SimplexCategory.δ (1 : Fin 3) ≫ τ).toOrderHom 0 =
              (SimplexCategory.δ (1 : Fin 3) ≫ τ).toOrderHom 1 then 0 else 1) +
          (-1 : ℤ) ^ 2 • (if (SimplexCategory.δ (2 : Fin 3) ≫ τ).toOrderHom 0 =
              (SimplexCategory.δ (2 : Fin 3) ≫ τ).toOrderHom 1 then 0 else 1) = 0
      have h00 : (SimplexCategory.δ (0 : Fin 3) ≫ τ).toOrderHom 0 = τ.toOrderHom 1 := rfl
      have h01 : (SimplexCategory.δ (0 : Fin 3) ≫ τ).toOrderHom 1 = τ.toOrderHom 2 := rfl
      have h10 : (SimplexCategory.δ (1 : Fin 3) ≫ τ).toOrderHom 0 = τ.toOrderHom 0 := rfl
      have h11 : (SimplexCategory.δ (1 : Fin 3) ≫ τ).toOrderHom 1 = τ.toOrderHom 2 := rfl
      have h20 : (SimplexCategory.δ (2 : Fin 3) ≫ τ).toOrderHom 0 = τ.toOrderHom 0 := rfl
      have h21 : (SimplexCategory.δ (2 : Fin 3) ≫ τ).toOrderHom 1 = τ.toOrderHom 1 := rfl
      rw [h00, h01, h10, h11, h20, h21]
      have h0 : τ.toOrderHom 0 ≤ τ.toOrderHom 1 := τ.toOrderHom.monotone (by decide)
      have h1 : τ.toOrderHom 1 ≤ τ.toOrderHom 2 := τ.toOrderHom.monotone (by decide)
      rcases Fin.le_iff_val_le_val.mp h0 with h0'
      rcases Fin.le_iff_val_le_val.mp h1 with h1'
      generalize τ.toOrderHom 0 = a at h0 h0' ⊢
      generalize τ.toOrderHom 1 = b at h0 h1 h0' h1' ⊢
      generalize τ.toOrderHom 2 = c at h1 h1' ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h0' h1' ⊢
    · rw [L.shape m 1 (by simp [ComplexShape.down]; omega), Limits.zero_comp]
  have hdeg_cyc : L.toCycles ((ComplexShape.down ℕ).prev 1) 1 ≫ (L.iCycles 1 ≫ deg) = 0 := by
    rw [← Category.assoc, L.toCycles_i]
    exact hdeg_d _
  let degH : L.homology 1 ⟶ AddCommGrpCat.of ℤ :=
    hcDescHomology L 1 (L.iCycles 1 ≫ deg) hdeg_cyc
  let loop : circle.obj (Opposite.op (SimplexCategory.mk 1)) :=
    Quotient.mk (circleSetoid _) (𝟙 (SimplexCategory.mk 1))
  let loop_hom : AddCommGrpCat.of ℤ ⟶ L.X 1 :=
    AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ℤ => n • FreeAbelianGroup.of loop)
      (fun a b => add_smul a b _))
  have hloop_d : ∀ j : ℕ, loop_hom ≫ L.d 1 j = 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro n
      have hloop1 : loop_hom 1 = FreeAbelianGroup.of loop := one_zsmul (FreeAbelianGroup.of loop)
      have h10 : L.d 1 0 (loop_hom 1) = 0 := by
        rw [hloop1]
        dsimp only [L]
        rw [chainComplex_d_of, Fin.sum_univ_two]
        have hd0 : circle.map (SimplexCategory.δ (0 : Fin 2)).op loop =
            circle.map (SimplexCategory.δ (1 : Fin 2)).op loop := by
          apply Quotient.sound
          right
          refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> rfl
        rw [hd0]
        simp; rfl
      have hn : loop_hom n = n • loop_hom 1 := by
        have hmap := loop_hom.hom.map_zsmul n (1 : ℤ)
        rwa [smul_eq_mul, mul_one] at hmap
      change L.d 1 0 (loop_hom n) = 0
      rw [hn, map_zsmul, h10, smul_zero]
    · rw [L.shape 1 j (by simp [ComplexShape.down]; omega), Limits.comp_zero]
  let loop_cyc : AddCommGrpCat.of ℤ ⟶ L.cycles 1 :=
    L.liftCycles loop_hom _ rfl (hloop_d _)
  let loop_H : AddCommGrpCat.of ℤ ⟶ L.homology 1 := loop_cyc ≫ L.homologyπ 1
  have hne : loop_H 1 ≠ 0 := by
    intro h0
    have h1 : (loop_H ≫ degH) 1 = 0 := by
      change degH (loop_H 1) = 0; rw [h0, map_zero]
    have h2 : loop_H ≫ degH = loop_hom ≫ deg := by
      calc loop_H ≫ degH
          = loop_cyc ≫ (L.homologyπ 1 ≫ hcDescHomology L 1 (L.iCycles 1 ≫ deg) hdeg_cyc) :=
            Category.assoc _ _ _
        _ = (loop_cyc ≫ L.iCycles 1) ≫ deg := by rw [hcDescHomology_π, ← Category.assoc]
        _ = loop_hom ≫ deg := by rw [L.liftCycles_i]
    rw [h2] at h1
    change deg (loop_hom 1) = 0 at h1
    have hloop1 : loop_hom 1 = FreeAbelianGroup.of loop := one_zsmul (FreeAbelianGroup.of loop)
    rw [hloop1] at h1
    have hdeg1 : deg (FreeAbelianGroup.of loop) = 1 := by
      change (FreeAbelianGroup.lift deg1Fun) (FreeAbelianGroup.of loop) = 1
      rw [freeAbelianGroup_lift_of]
      rfl
    rw [hdeg1] at h1
    exact one_ne_zero h1
  rcases hdiag1 (loop_H 1) with ⟨x, hx⟩
  have hx0 : x = 0 := delta1_H1_eq_zero x
  rw [hx0, map_zero] at hx
  exact hne hx.symm

end OMA.P_mo_301915

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301915.main) :=
  fun h => h.elim OMA.P_mo_301915.not_surjectiveProp OMA.P_mo_301915.not_injectiveProp

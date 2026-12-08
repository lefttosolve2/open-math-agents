import OMAStatements.S_mo_36802

open CategoryTheory Limits HomologicalComplex
open OMA.S_mo_36802
open scoped Simplicial

namespace MoAux
universe u
variable {k : Type u} [CommRing k]
abbrev CA (k : Type u) [CommRing k] := SimplexCategory ⥤ CommAlgCat.{u} k
noncomputable abbrev KC (X : CA k) := (cochains k).obj X

lemma sum_app {M N : ModuleCat k} {J : Type*} (s : Finset J) (f : J → (M ⟶ N)) (x : M) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

lemma d_formula (X : CA k) (n : ℕ) (x : X.obj ⦋n⦌) :
    (KC X).d n (n+1) x =
      ∑ j : Fin (n+2), (-1 : ℤ) ^ (j : ℕ) • X.map (SimplexCategory.δ j) x := by
  let U : CosimplicialObject (ModuleCat k) := X ⋙ forget₂ (CommAlgCat k) (AlgCat k) ⋙ forget₂ (AlgCat k) (ModuleCat k)
  have h : (KC X).d n (n+1) = AlgebraicTopology.AlternatingCofaceMapComplex.objD U n :=
    CochainComplex.of_d (fun n => U.obj ⦋n⦌) (AlgebraicTopology.AlternatingCofaceMapComplex.objD U) n
  refine (congrArg (fun f : (KC X).X n ⟶ (KC X).X (n+1) => f x) h).trans ?_
  exact sum_app (M := (KC X).X n) (N := (KC X).X (n+1)) Finset.univ
    (fun j : Fin (n+2) => (-1 : ℤ) ^ (j : ℕ) • U.δ j) x

lemma d_zero (X : CA k) (x : X.obj ⦋0⦌) :
    (KC X).d 0 1 x = X.map (SimplexCategory.δ 0) x - X.map (SimplexCategory.δ 1) x := by
  rw [d_formula, Fin.sum_univ_two]
  simp [sub_eq_add_neg]; rfl

lemma cycle_bij {X Y : CA k} (f : X ⟶ Y) (hf : weakEquivalence k f) :
    Function.Bijective (cyclesMap ((cochains k).map f) 0) := by
  let K := KC X
  let L := KC Y
  let g := (cochains k).map f
  have : QuasiIso g := hf
  have hp : (ComplexShape.up ℕ).prev 0 = 0 := by simp
  have hK : IsIso (K.homologyπ 0) := K.isIso_homologyπ 0 0 hp (K.shape _ _ (by simp [ComplexShape.up]))
  have hL : IsIso (L.homologyπ 0) := L.isIso_homologyπ 0 0 hp (L.shape _ _ (by simp [ComplexShape.up]))
  have : IsIso (cyclesMap g 0) := by
    have h : cyclesMap g 0 ≫ L.homologyπ 0 = K.homologyπ 0 ≫ homologyMap g 0 := (homologyπ_naturality g 0).symm
    have : IsIso (cyclesMap g 0 ≫ L.homologyπ 0) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_right (cyclesMap g 0) (L.homologyπ 0)
  exact ConcreteCategory.bijective_of_isIso (cyclesMap g 0)

lemma iz_surj (X : CA k) (x : X.obj ⦋0⦌) (hx : (KC X).d 0 1 x = 0) :
    ∃ z : (KC X).cycles 0, (KC X).iCycles 0 z = x := by
  let g : ModuleCat.of k k ⟶ (KC X).X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  have hg : g ≫ (KC X).d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change ((KC X).d 0 1).hom ((t : k) • (x : (KC X).X 0)) = 0
    exact (map_smul ((KC X).d 0 1).hom (t : k) (x : (KC X).X 0)).trans
      ((congrArg (fun z : (KC X).X 1 => (t : k) • z) hx).trans (smul_zero _))
  refine ⟨(KC X).liftCycles g 1 (by simp) hg 1, ?_⟩
  have h := (KC X).liftCycles_i g 1 (by simp) hg
  have h' := congrArg (fun f : ModuleCat.of k k ⟶ (KC X).X 0 => f (1 : k)) h
  exact h'.trans (one_smul k x)

lemma iz_map {X Y : CA k} (f : X ⟶ Y) (z : (KC X).cycles 0) :
    (KC Y).iCycles 0 (cyclesMap ((cochains k).map f) 0 z) = f.app ⦋0⦌ ((KC X).iCycles 0 z) := by
  exact congrArg (fun g : (KC X).cycles 0 ⟶ (KC Y).X 0 => g z) (cyclesMap_i ((cochains k).map f) 0)

lemma z_surj {X Y : CA k} (f : X ⟶ Y) (hf : weakEquivalence k f) (y : Y.obj ⦋0⦌)
    (hy : (KC Y).d 0 1 y = 0) : ∃ x : X.obj ⦋0⦌, f.app ⦋0⦌ x = y := by
  obtain ⟨v, rfl⟩ := iz_surj Y y hy
  obtain ⟨w, rfl⟩ := (cycle_bij f hf).2 v
  exact ⟨_, (iz_map f w).symm⟩

lemma z_inj {X Y : CA k} (f : X ⟶ Y) (hf : weakEquivalence k f) (x y : X.obj ⦋0⦌)
    (hx : (KC X).d 0 1 x = 0) (hy : (KC X).d 0 1 y = 0) (h : f.app ⦋0⦌ x = f.app ⦋0⦌ y) : x = y := by
  obtain ⟨v, rfl⟩ := iz_surj X x hx
  obtain ⟨w, rfl⟩ := iz_surj X y hy
  rw [← iz_map, ← iz_map] at h
  exact congrArg ((KC X).iCycles 0) ((cycle_bij f hf).1 ((ModuleCat.mono_iff_injective _).mp inferInstance h))

noncomputable abbrev constC (T : Type u) [CommRing T] [Algebra k T] : CA k := (Functor.const _).obj (CommAlgCat.of k T)
noncomputable def cMap {T U : Type u} [CommRing T] [Algebra k T] [CommRing U] [Algebra k U] (f : T →ₐ[k] U) : constC (k:=k) T ⟶ constC U := (Functor.const _).map (CommAlgCat.ofHom f)
abbrev Dual (k : Type u) := TrivSqZeroExt k k
noncomputable def iMap : constC (k:=k) (Dual k) ⟶ constC k := cMap (TrivSqZeroExt.fstHom k k k)
noncomputable def sectionMap : constC (k:=k) k ⟶ constC (Dual k) := cMap (TrivSqZeroExt.inlAlgHom k k k)

lemma i_cof : cofibration k (iMap (k:=k)) := by
  intro X Y p hp
  have hw : weakEquivalence k p := hp.2
  constructor
  intro a b sq
  have hcomp : iMap (k:=k) ≫ sectionMap ≫ a = a := by
    apply NatTrans.ext
    funext n
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    have hcy (z : Dual k) : (KC X).d 0 1 (a.app ⦋0⦌ z) = 0 := by
      refine (d_zero X _).trans (sub_eq_zero.mpr ?_)
      exact (congrArg (fun f : CommAlgCat.of k (Dual k) ⟶ X.obj ⦋1⦌ => f z) (a.naturality (SimplexCategory.δ 0))).symm.trans
        (congrArg (fun f : CommAlgCat.of k (Dual k) ⟶ X.obj ⦋1⦌ => f z) (a.naturality (SimplexCategory.δ 1)))
    have h0 : a.app ⦋0⦌ (TrivSqZeroExt.inl x.fst) = a.app ⦋0⦌ x := by
      apply z_inj p hw _ _ (hcy _) (hcy _)
      have q := NatTrans.congr_app sq.w ⦋0⦌
      exact (congrArg (fun f : CommAlgCat.of k (Dual k) ⟶ Y.obj ⦋0⦌ => f (TrivSqZeroExt.inl x.fst)) q).trans
        (congrArg (fun f : CommAlgCat.of k (Dual k) ⟶ Y.obj ⦋0⦌ => f x) q).symm
    have q := a.naturality (SimplexCategory.const ⦋0⦌ n 0)
    exact (congrArg (fun f : CommAlgCat.of k (Dual k) ⟶ X.obj n => f (TrivSqZeroExt.inl x.fst)) q).trans
      ((congrArg (X.map (SimplexCategory.const ⦋0⦌ n 0)) h0).trans
        (congrArg (fun f : CommAlgCat.of k (Dual k) ⟶ X.obj n => f x) q).symm)
  refine ⟨⟨⟨sectionMap ≫ a, hcomp, ?_⟩⟩⟩
  have h : sectionMap ≫ iMap (k:=k) = 𝟙 _ := rfl
  exact (Category.assoc _ _ _).trans ((congrArg (sectionMap ≫ ·) sq.w).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) h).trans (Category.id_comp _))))

abbrev Tup (S : Type) (n : ℕ) := Fin (n+1) → S

def relSub (k : Type u) [CommRing k] {S : Type} (T : Set S) (n : ℕ) : Submodule k (Tup S n → k) where
  carrier := {f | ∀ x, ¬ T ⊆ Set.range x → f x = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb x hx := by change a x + b x = 0; rw [ha x hx, hb x hx, add_zero]
  smul_mem' a b hb x hx := by change a * b x = 0; rw [hb x hx, mul_zero]

abbrev Rel (k : Type u) [CommRing k] {S : Type} (T : Set S) (n : ℕ) := relSub k T n

def relMap {S : Type} (T : Set S) {n m : SimplexCategory} (f : n ⟶ m) : Rel k T n.len →ₗ[k] Rel k T m.len where
  toFun a := ⟨fun x => a.1 (x ∘ f.toOrderHom), fun _ hx => a.2 _ (fun h => hx (h.trans (Set.range_comp_subset_range _ _)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev T0 : Set Bool := {true}
abbrev T1 : Set (Fin 3) := {1, 2}
def injV (x : Bool) : Fin 3 := if x then 2 else 1

def res (n : ℕ) : Rel k T1 n →ₗ[k] Rel k T0 n where
  toFun a := ⟨fun x => a.1 (injV ∘ x), by
    intro x hx
    apply a.2
    intro h
    apply hx
    intro y hy
    obtain rfl : y = true := hy
    have h2 : (2 : Fin 3) ∈ T1 := by simp
    obtain ⟨i, hi⟩ := h h2
    exact ⟨i, by simpa [injV, Function.comp_apply] using hi⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev MM (k : Type u) [CommRing k] (n : ℕ) := Rel k T0 n × Rel k T1 n

def ms (n : ℕ) (a : Dual k) (x : MM k n) : MM k n := (a.fst • x.1 + a.snd • res n x.2, a.fst • x.2)

instance mmModule (n : ℕ) : Module (Dual k) (MM k n) where
  smul := ms n
  one_smul x := by change ms n (1 : Dual k) x = x; simp [ms]
  mul_smul a b x := by
    change ms n (a*b) x = ms n a (ms n b x)
    apply Prod.ext
    · apply Subtype.ext
      funext t
      change (a.fst * b.fst) * x.1.val t + (a.fst * b.snd + a.snd * b.fst) * x.2.val (injV ∘ t) =
        a.fst * (b.fst * x.1.val t + b.snd * x.2.val (injV ∘ t)) + a.snd * (b.fst * x.2.val (injV ∘ t))
      ring
    · exact mul_smul _ _ _
  smul_zero a := by change ms n a 0 = 0; simp [ms]
  smul_add a x y := by
    change ms n a (x+y) = ms n a x + ms n a y
    apply Prod.ext
    · simp only [ms, Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel
    · exact smul_add _ _ _
  add_smul a b x := by
    change ms n (a+b) x = ms n a x + ms n b x
    apply Prod.ext
    · simp only [ms, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Prod.fst_add, add_smul]; abel
    · exact add_smul _ _ _
  zero_smul x := by change ms n (0 : Dual k) x = 0; simp [ms]

def unopHom (R : Type u) [CommRing R] : Rᵐᵒᵖ →+* R where
  toFun := MulOpposite.unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := mul_comm b.unop a.unop

instance mmOp (n : ℕ) : Module (Dual k)ᵐᵒᵖ (MM k n) := Module.compHom _ (unopHom (Dual k))
instance mmCentral (n : ℕ) : IsCentralScalar (Dual k) (MM k n) where op_smul_eq_smul _ _ := rfl
instance mmComm (n : ℕ) : SMulCommClass (Dual k) (Dual k)ᵐᵒᵖ (MM k n) where
  smul_comm a b x := show a • (b.unop • x) = b.unop • (a • x) from by rw [← mul_smul, ← mul_smul, mul_comm]

instance mmTower (n : ℕ) : IsScalarTower k (Dual k) (MM k n) :=
  IsScalarTower.of_algebraMap_smul (fun a x => by
    change (a • x.1 + (0 : k) • res n x.2, a • x.2) = _
    simp; rfl)

instance mmTowerOp (n : ℕ) : IsScalarTower k (Dual k)ᵐᵒᵖ (MM k n) where
  smul_assoc a b x := show (a • b.unop) • x = a • (b.unop • x) from smul_assoc a b.unop x

def mmMap {n m : SimplexCategory} (f : n ⟶ m) : MM k n.len →ₗ[Dual k] MM k m.len where
  toFun x := (relMap T0 f x.1, relMap T1 f x.2)
  map_add' _ _ := rfl
  map_smul' a x := by
    change (relMap T0 f (ms n.len a x).1, relMap T1 f (ms n.len a x).2) = ms m.len a _
    apply Prod.ext
    · simp only [ms, map_add, map_smul]; rfl
    · exact map_smul (relMap T1 f) a.fst x.2

abbrev BR (k : Type u) [CommRing k] (n : ℕ) := TrivSqZeroExt (Dual k) (MM k n)

def brMap {n m : SimplexCategory} (f : n ⟶ m) : BR k n.len →ₐ[k] BR k m.len where
  toFun x := ⟨x.fst, mmMap f x.snd⟩
  map_add' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rfl
    · change mmMap f (a.fst • b.snd + b.fst • a.snd) = a.fst • mmMap f b.snd + b.fst • mmMap f a.snd
      rw [map_add, map_smul, map_smul]
  commutes' _ := rfl

noncomputable abbrev bObj : CA k where
  obj n := CommAlgCat.of k (BR k n.len)
  map f := CommAlgCat.ofHom (brMap f)
  map_id n := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl
  map_comp f g := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl

noncomputable abbrev wMap : constC (k:=k) (Dual k) ⟶ bObj where
  app n := CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k (Dual k) (MM k n.len))
  naturality _ _ f := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl

noncomputable abbrev pMap : bObj ⟶ constC (k:=k) (Dual k) where
  app n := CommAlgCat.ofHom (TrivSqZeroExt.fstHom k (Dual k) (MM k n.len))
  naturality _ _ f := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl

def evalM (n : ℕ) (x : MM k n) : k := x.1.1 (fun _ => true)

lemma res_eval (n : ℕ) (x : Rel k T1 n) : (res n x).1 (fun _ => true) = 0 := by
  apply x.2
  intro h
  have h1 : (1 : Fin 3) ∈ T1 := by simp
  obtain ⟨i, hi⟩ := h h1
  change (2 : Fin 3) = 1 at hi
  exact (by decide : (2 : Fin 3) ≠ 1) hi

lemma eval_ms (n : ℕ) (a : Dual k) (x : MM k n) : evalM n (a • x) = a.fst * evalM n x := by
  change a.fst * evalM n x + a.snd * (res n x.2).1 (fun _ => true) = _
  rw [res_eval, mul_zero, add_zero]

def detect (n : ℕ) : BR k n →ₐ[k] Dual k where
  toFun x := ⟨x.fst.fst, evalM n x.snd⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rfl
    · change evalM n (a.fst • b.snd) + evalM n (b.fst • a.snd) = a.fst.fst * evalM n b.snd + evalM n a.snd * b.fst.fst
      rw [eval_ms, eval_ms, mul_comm b.fst.fst]
  commutes' _ := rfl

noncomputable def detectMap : bObj ⟶ constC (k:=k) (Dual k) where
  app n := CommAlgCat.ofHom (detect n.len)
  naturality _ _ f := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl

def cone {S : Type} {n : ℕ} (b : S) (x : Tup S n) : Tup S (n+1) := Fin.cons b x

def relCone {S : Type} {T : Set S} {b : S} (hb : b ∉ T) (n : ℕ) : Rel k T (n+1) →ₗ[k] Rel k T n where
  toFun a := ⟨fun x => a.1 (cone b x), by
    intro x hx
    apply a.2
    intro h
    apply hx
    intro t ht
    obtain ⟨j,hj⟩ := h ht
    refine Fin.cases ?_ (fun i hi => ⟨i, hi⟩) j hj
    intro he
    have : b = t := by simpa [cone] using he
    exact (hb (this.symm ▸ ht)).elim⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tuple_face {S : Type} (n : ℕ) (i : Fin (n+2)) (b : S) (x : Tup S (n+1)) :
    cone b x ∘ (SimplexCategory.δ i.succ).toOrderHom = cone b (x ∘ (SimplexCategory.δ i).toOrderHom) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [cone, SimplexCategory.δ, Fin.succAbove]
  · change cone b x (i.succ.succAbove j.succ) = cone b (x ∘ i.succAbove) j.succ
    rw [Fin.succ_succAbove_succ]
    simp [cone]

lemma tuple_face_zero {S : Type} (n : ℕ) (b : S) (x : Tup S n) :
    cone b x ∘ (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom = x := by
  funext j
  change cone b x ((0 : Fin (n+2)).succAbove j) = x j
  simp [cone]

lemma diff_cone {S : Type} (b : S) (n : ℕ) (a : Tup S (n+1) → k) (x : Tup S (n+1)) :
    (∑ j : Fin (n+3), (-1 : ℤ) ^ (j : ℕ) • a (cone b x ∘ (SimplexCategory.δ j).toOrderHom)) +
    (∑ j : Fin (n+2), (-1 : ℤ) ^ (j : ℕ) • a (cone b (x ∘ (SimplexCategory.δ j).toOrderHom))) = a x := by
  rw [Fin.sum_univ_succ, tuple_face_zero]
  simp only [Fin.val_zero, pow_zero, one_zsmul, tuple_face, Fin.val_succ, pow_succ, mul_neg, mul_one,
    neg_zsmul, Finset.sum_neg_distrib]
  abel

lemma diff_cone_zero {S : Type} (b : S) (a : Tup S 0 → k) (x : Tup S 0) (h : a (fun _ => b) = 0) :
    (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • a (cone b x ∘ (SimplexCategory.δ j).toOrderHom)) = a x := by
  rw [Fin.sum_univ_two, tuple_face_zero]
  have e : cone b x ∘ (SimplexCategory.δ (1 : Fin 2)).toOrderHom = fun _ => b := by
    funext y
    have hy := @Subsingleton.elim (Fin 1) inferInstance y 0
    exact (congrArg (cone b x ∘ (SimplexCategory.δ (1 : Fin 2)).toOrderHom) hy).trans rfl
  rw [e, h]
  simp

noncomputable def coneHom {K : CochainComplex (ModuleCat k) ℕ} {f g : K ⟶ K}
    (H : ∀ n, K.X (n+1) ⟶ K.X n)
    (h0 : f.f 0 = K.d 0 1 ≫ H 0 + g.f 0)
    (hs : ∀ n, f.f (n+1) = K.d (n+1) (n+2) ≫ H (n+1) + H n ≫ K.d n (n+1) + g.f (n+1)) : Homotopy f g where
  hom i j := if h : j+1=i then h ▸ H j else 0
  zero i j w := dif_neg w
  comm i := by
    have hn (i : ℕ) : (ComplexShape.up ℕ).Rel i (i+1) := rfl
    rw [dNext_eq _ (hn i)]
    cases i with
    | zero =>
      rw [prevD_eq_zero _ _ (by simp [ComplexShape.up])]
      simpa using h0
    | succ n =>
      rw [prevD_eq _ (hn n)]
      simpa using hs n

def hBR (n : ℕ) : BR k (n+1) →ₗ[k] BR k n where
  toFun x := TrivSqZeroExt.inr (relCone (b := false) (by simp : false ∉ T0) n x.snd.1,
    relCone (b := (0 : Fin 3)) (by decide : (0 : Fin 3) ∉ T1) n x.snd.2)
  map_add' _ _ := by
    refine TrivSqZeroExt.ext ?_ ?_
    · exact (zero_add (0 : Dual k)).symm
    · rfl
  map_smul' c a := by
    refine TrivSqZeroExt.ext ?_ ?_
    · exact (smul_zero c).symm
    · rfl

noncomputable def hB (n : ℕ) : (KC (bObj (k:=k))).X (n+1) ⟶ (KC bObj).X n := ModuleCat.ofHom (hBR n)

def fstB (n : ℕ) : BR k n →ₗ[k] Dual k := (TrivSqZeroExt.fstHom k (Dual k) (MM k n)).toLinearMap

def e0 (n : ℕ) (t : Tup Bool n) : BR k n →ₗ[k] k where
  toFun a := a.snd.1.1 t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def e1 (n : ℕ) (t : Tup (Fin 3) n) : BR k n →ₗ[k] k where
  toFun a := a.snd.2.1 t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma b_ext (n : ℕ) {a b : BR k n} (h : fstB n a = fstB n b)
    (h0 : ∀ t, e0 n t a = e0 n t b) (h1 : ∀ t, e1 n t a = e1 n t b) : a = b :=
  TrivSqZeroExt.ext h (Prod.ext (Subtype.ext (funext h0)) (Subtype.ext (funext h1)))

lemma e0d (n : ℕ) (a : BR k n) (t : Tup Bool (n+1)) :
    e0 (n+1) t ((KC bObj).d n (n+1) a) =
      ∑ j : Fin (n+2), (-1 : ℤ) ^ (j : ℕ) • e0 n (t ∘ (SimplexCategory.δ j).toOrderHom) a := by
  have eq := d_formula (bObj (k:=k)) n a
  refine (congrArg (e0 (n+1) t) eq).trans ?_
  change e0 (n+1) t (∑ j : Fin (n+2), (-1 : ℤ) ^ (j : ℕ) • brMap (SimplexCategory.δ j) a) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact map_zsmul (e0 (n+1) t) _ _

lemma e1d (n : ℕ) (a : BR k n) (t : Tup (Fin 3) (n+1)) :
    e1 (n+1) t ((KC bObj).d n (n+1) a) =
      ∑ j : Fin (n+2), (-1 : ℤ) ^ (j : ℕ) • e1 n (t ∘ (SimplexCategory.δ j).toOrderHom) a := by
  have eq := d_formula (bObj (k:=k)) n a
  refine (congrArg (e1 (n+1) t) eq).trans ?_
  change e1 (n+1) t (∑ j : Fin (n+2), (-1 : ℤ) ^ (j : ℕ) • brMap (SimplexCategory.δ j) a) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact map_zsmul (e1 (n+1) t) _ _

lemma fst_dh (n : ℕ) (a : BR k n) : fstB (n+1) ((KC bObj).d n (n+1) (TrivSqZeroExt.inr a.snd)) = 0 := by
  have eq := d_formula (bObj (k:=k)) n (TrivSqZeroExt.inr a.snd)
  refine (congrArg (fstB (n+1)) eq).trans ?_
  change fstB (n+1) (∑ j : Fin (n+2), (-1 : ℤ) ^ (j : ℕ) • brMap (SimplexCategory.δ j) (TrivSqZeroExt.inr a.snd)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  exact (map_zsmul (fstB (n+1)) _ _).trans (smul_zero _)

lemma cone0_vanish (a : BR k 0) : e0 0 (fun _ => false) a = 0 := by
  apply a.snd.1.2
  intro h
  obtain ⟨i, hi⟩ := h (Set.mem_singleton true)
  cases hi

lemma cone1_vanish (a : BR k 0) : e1 0 (fun _ => (0 : Fin 3)) a = 0 := by
  apply a.snd.2.2
  intro h
  obtain ⟨i, hi⟩ := h (by simp : (1 : Fin 3) ∈ T1)
  exact (by decide : (0 : Fin 3) ≠ 1) hi

set_option maxHeartbeats 1000000 in
noncomputable def hEquiv : HomotopyEquiv (KC (constC (k:=k) (Dual k))) (KC bObj) where
  hom := (cochains k).map wMap
  inv := (cochains k).map pMap
  homotopyHomInvId := Homotopy.ofEq (by
    have hh : wMap (k:=k) ≫ pMap = 𝟙 _ := by
      apply NatTrans.ext
      funext n
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro x
      rfl
    exact ((cochains k).map_comp wMap pMap).symm.trans
      ((congrArg ((cochains k).map) hh).trans ((cochains k).map_id _)))
  homotopyInvHomId := Homotopy.symm (coneHom (K := KC bObj) hB (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply b_ext 0
    · change a.fst = 0 + a.fst
      exact (zero_add _).symm
    · intro t
      change e0 0 t a = e0 1 (cone false t) ((KC bObj).d 0 1 a) + 0
      exact ((add_zero _).trans ((e0d 0 a (cone false t)).trans
        (diff_cone_zero false (fun x => e0 0 x a) t (cone0_vanish a)))).symm
    · intro t
      change e1 0 t a = e1 1 (cone (0 : Fin 3) t) ((KC bObj).d 0 1 a) + 0
      exact ((add_zero _).trans ((e1d 0 a (cone 0 t)).trans
        (diff_cone_zero 0 (fun x => e1 0 x a) t (cone1_vanish a)))).symm) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply b_ext (n+1)
    · change a.fst = 0 + fstB (n+1) ((KC bObj).d n (n+1) (hBR n a)) + a.fst
      exact ((congrArg (fun v : Dual k => 0 + v + a.fst) (fst_dh n (hBR n a))).trans (by simp)).symm
    · intro t
      change e0 (n+1) t a = e0 (n+2) (cone false t) ((KC bObj).d (n+1) (n+2) a) +
        e0 (n+1) t ((KC bObj).d n (n+1) (hBR n a)) + 0
      exact ((add_zero _).trans ((congrArg₂ (fun x y : k => x + y)
        (e0d (n+1) a (cone false t)) (e0d n (hBR n a) t)).trans
        (diff_cone false n (fun x => e0 (n+1) x a) t))).symm
    · intro t
      change e1 (n+1) t a = e1 (n+2) (cone 0 t) ((KC bObj).d (n+1) (n+2) a) +
        e1 (n+1) t ((KC bObj).d n (n+1) (hBR n a)) + 0
      exact ((add_zero _).trans ((congrArg₂ (fun x y : k => x + y)
        (e1d (n+1) a (cone 0 t)) (e1d n (hBR n a) t)).trans
        (diff_cone 0 n (fun x => e1 (n+1) x a) t))).symm))

lemma w_we : weakEquivalence k (wMap (k:=k)) := by
  change QuasiIso ((cochains k).map wMap)
  exact hEquiv.quasiIso_hom

def v0 : Rel k T0 0 := ⟨fun t => if t 0 then 1 else 0, by
  intro t ht
  have ht' : t 0 = false := by
    cases h : t 0
    · rfl
    · exact (ht (fun _ hx => ⟨0, h.trans hx.symm⟩)).elim
  simp [ht']⟩

def v1 : Rel k T1 1 := ⟨fun t => if t 0 = 1 ∧ t 1 = 2 then 1 else if t 0 = 2 ∧ t 1 = 1 then -1 else 0, by
  intro t ht
  dsimp only
  split_ifs with h₁ h₂
  · exact (ht (by intro j hj; simp only [T1, Set.mem_insert_iff, Set.mem_singleton_iff] at hj; rcases hj with rfl | rfl; exact ⟨0, h₁.1⟩; exact ⟨1, h₁.2⟩)).elim
  · exact (ht (by intro j hj; simp only [T1, Set.mem_insert_iff, Set.mem_singleton_iff] at hj; rcases hj with rfl | rfl; exact ⟨1, h₂.2⟩; exact ⟨0, h₂.1⟩)).elim
  · rfl⟩

abbrev eps : Dual k := TrivSqZeroExt.inr 1
def bx : BR k 0 := TrivSqZeroExt.inr (v0, 0)
def by1 : BR k 1 := TrivSqZeroExt.inr (0, v1)
def eB : BR k 1 := TrivSqZeroExt.inl eps
def bmul (a b : BR k 1) : BR k 1 := a * b

set_option synthInstance.maxHeartbeats 200000 in
lemma bx_diff : @Eq (BR k 1) (((KC (bObj (k:=k))).d 0 1).hom (bx (k:=k))) (bmul eB by1) := by
  refine (d_zero (bObj (k:=k)) bx).trans ?_
  let m : MM k 1 := (0, v1 (k:=k))
  have hh : bmul (eB (k:=k)) by1 = (TrivSqZeroExt.inr (ms 1 (eps (k:=k)) m) : BR k 1) :=
    TrivSqZeroExt.inl_mul_inr (eps (k:=k)) m
  refine Eq.trans ?_ hh.symm
  apply b_ext 1
  · exact sub_zero (0 : Dual k)
  · intro t
    have hd0 : (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 = 1 := rfl
    have hd1 : (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 := rfl
    change (if t ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0) then (1 : k) else 0) - (if t ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0) then 1 else 0) =
      0 * (0 : k) + 1 * (if injV (t 0) = 1 ∧ injV (t 1) = 2 then 1 else if injV (t 0) = 2 ∧ injV (t 1) = 1 then -1 else 0)
    rw [hd0, hd1]
    cases h0 : t 0 <;> cases h1 : t 1 <;> simp [h0, h1, injV]
  · intro t
    change (0 : k) - 0 = 0 * (v1 (k:=k)).val t
    simp

set_option maxHeartbeats 1000000 in
lemma witness [Nontrivial k] : ∃ (A B C D : CosimplicialAlgebras k)
    (w : A ⟶ B) (i : A ⟶ C) (j : B ⟶ D) (w' : C ⟶ D),
    IsPushout w i j w' ∧ weakEquivalence k w ∧ cofibration k i ∧ ¬ weakEquivalence k w' := by
  let D : CA k := pushout (wMap (k:=k)) iMap
  let j : bObj ⟶ D := pushout.inl _ _
  let q : constC k ⟶ D := pushout.inr _ _
  have hP : IsPushout wMap iMap j q := IsPushout.of_hasPushout _ _
  refine ⟨_, _, _, D, wMap, iMap, j, q, hP, w_we, i_cof, ?_⟩
  intro hq
  have ce : wMap ≫ detectMap = iMap ≫ sectionMap (k:=k) := by
    apply NatTrans.ext
    funext n
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl
  let r : D ⟶ constC (Dual k) := pushout.desc detectMap sectionMap ce
  have hrj : j ≫ r = detectMap := pushout.inl_desc _ _ _
  have hrq : q ≫ r = sectionMap := pushout.inr_desc _ _ _
  have heps : j.app ⦋1⦌ (TrivSqZeroExt.inl (eps (k:=k))) = 0 := by
    have h := NatTrans.congr_app hP.w ⦋1⦌
    have hh := congrArg (fun f : CommAlgCat.of k (Dual k) ⟶ D.obj ⦋1⦌ => f (eps (k:=k))) h
    exact hh.trans (map_zero (q.app ⦋1⦌).hom)
  have hc : (KC D).d 0 1 (j.app ⦋0⦌ bx) = 0 := by
    have eq := ((cochains k).map j).comm 0 1
    have e := congrArg (fun f : (KC (bObj (k:=k))).X 0 ⟶ (KC D).X 1 => f bx) eq
    refine e.trans ?_
    change j.app ⦋1⦌ ((KC (bObj (k:=k))).d 0 1 bx) = 0
    refine (congrArg (j.app ⦋1⦌) (bx_diff (k:=k))).trans ?_
    refine (map_mul (j.app ⦋1⦌).hom (eB (k:=k)) (by1 (k:=k))).trans ?_
    exact (congrArg (fun z : D.obj ⦋1⦌ => z * j.app ⦋1⦌ (by1 (k:=k))) heps).trans (zero_mul _)
  obtain ⟨x, hx⟩ := z_surj q hq _ hc
  have h1 := congrArg (fun f : CommAlgCat.of k k ⟶ CommAlgCat.of k (Dual k) => f x) (NatTrans.congr_app hrq ⦋0⦌)
  have h2 := congrArg (fun f : bObj.obj ⦋0⦌ ⟶ CommAlgCat.of k (Dual k) => f bx) (NatTrans.congr_app hrj ⦋0⦌)
  have h3 := congrArg (r.app ⦋0⦌) hx
  have hz : (TrivSqZeroExt.inl x : Dual k) = TrivSqZeroExt.inr 1 := h1.symm.trans (h3.trans h2)
  exact zero_ne_one (congrArg (fun z : Dual k => z.snd) hz)

end MoAux

theorem OMA.solution : type_of% @OMA.S_mo_36802.main := by
  intro k hk
  constructor
  · intro h
    by_contra hn
    have : Subsingleton k := not_nontrivial_iff_subsingleton.mp hn
    obtain ⟨A, B, C, D, w, i, j, w', hp, hw, hi, hnw⟩ := h
    apply hnw
    have hs (X : MoAux.CA k) (n : SimplexCategory) : Subsingleton (X.obj n) := by
      rw [← subsingleton_iff_zero_eq_one]
      exact (map_zero (algebraMap k (X.obj n))).symm.trans ((congrArg (algebraMap k (X.obj n)) (Subsingleton.elim 0 1)).trans (map_one _))
    have : IsIso w' := (NatTrans.isIso_iff_isIso_app w').mpr fun n => by
      have := hs C n
      have := hs D n
      let e := AlgEquiv.ofBijective (w'.app n).hom ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
      refine ⟨⟨CommAlgCat.ofHom e.symm.toAlgHom, ?_, ?_⟩⟩
      · apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro x
        exact e.symm_apply_apply x
      · apply CommAlgCat.hom_ext
        apply AlgHom.ext
        intro x
        exact e.apply_symm_apply x
    change QuasiIso ((cochains k).map w')
    infer_instance
  · intro hn
    exact MoAux.witness
import OMAStatements.S_mo_481228

namespace OMA.Proof_mo_481228

open CategoryTheory CategoryTheory.Limits Simplicial SSet
open OMA.S_mo_481228

universe u

/-! ### 1. Finite-dimensional `ZMod 2`-vector spaces as a small category in `Type u` -/

/-- Standard `n`-dimensional vector space over `ZMod 2`. -/
abbrev Vec (n : ℕ) : Type := Fin n → ZMod 2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Skeletal small category of finite-dimensional `ZMod 2`-vector spaces in `Type u`. -/
structure FV : Type u where
  dim : ℕ

instance : SmallCategory FV.{u} where
  Hom a b := ULift.{u} (Vec a.dim →ₗ[ZMod 2] Vec b.dim)
  id _ := ULift.up LinearMap.id
  comp f g := ULift.up (g.down.comp f.down)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[local simp]
lemma fv_id_down (a : FV.{u}) : (𝟙 a : a ⟶ a).down = LinearMap.id := rfl

lemma fv_comp_down {a b c : FV.{u}} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).down = g.down.comp f.down := rfl

@[simp]
lemma fv_comp_apply {a b c : FV.{u}} (f : a ⟶ b) (g : b ⟶ c) (v : Vec a.dim) :
    (f ≫ g).down v = g.down (f.down v) := rfl

@[simp]
lemma fv_id_apply (a : FV.{u}) (v : Vec a.dim) : (𝟙 a : a ⟶ a).down v = v := rfl

lemma fv_hom_ext {a b : FV.{u}} {f g : a ⟶ b} (h : f.down = g.down) : f = g :=
  ULift.ext f g h

lemma fv_eqToHom_apply {a b : FV.{u}} (h : a = b) (v : Vec a.dim) (i : Fin b.dim) :
    (eqToHom h).down v i = v (Fin.cast (congrArg FV.dim h.symm) i) := by
  subst h
  rfl

lemma fv_injective_eqToHom {a b : FV.{u}} (h : a = b) :
    Function.Injective (eqToHom h).down := by
  subst h
  exact Function.injective_id

lemma fv_surjective_eqToHom {a b : FV.{u}} (h : a = b) :
    Function.Surjective (eqToHom h).down := by
  subst h
  exact Function.surjective_id

lemma fv_injective_of_isIso {a b : FV.{u}} (f : a ⟶ b) [IsIso f] :
    Function.Injective f.down := by
  intro x y hxy
  have hx : (inv f).down (f.down x) = x := congrArg (fun k => k.down x) (IsIso.hom_inv_id f)
  have hy : (inv f).down (f.down y) = y := congrArg (fun k => k.down y) (IsIso.hom_inv_id f)
  rw [← hx, ← hy, hxy]

lemma fv_surjective_of_isIso {a b : FV.{u}} (f : a ⟶ b) [IsIso f] :
    Function.Surjective f.down := fun y =>
  ⟨(inv f).down y, congrArg (fun k => k.down y) (IsIso.inv_hom_id f)⟩

@[local simp]
lemma fv_eqToHom_cancel {a b : FV.{u}} (h : a = b) (v : Vec a.dim) :
    (eqToHom h.symm).down ((eqToHom h).down v) = v := by
  subst h
  rfl

@[local simp]
lemma fv_eqToHom_cancel' {a b : FV.{u}} (h : a = b) (v : Vec b.dim) :
    (eqToHom h).down ((eqToHom h.symm).down v) = v := by
  subst h
  rfl

lemma fv_from_zero_eq {b : FV.{u}} (f g : (⟨0⟩ : FV.{u}) ⟶ b) : f = g := by
  apply fv_hom_ext
  ext i
  exact Fin.elim0 i

lemma fv_to_zero_eq {a : FV.{u}} (f g : a ⟶ (⟨0⟩ : FV.{u})) : f = g := by
  apply fv_hom_ext
  ext v i
  exact Fin.elim0 i

/-! ### 2. Nerve of `FV`, cofibration and fibration subcategories, and equivalences -/

/-- The `∞`-category `N(FV)` in `SSet.{u}`. -/
noncomputable abbrev C0 : SSet.{u} := nerve FV.{u}

/-- The cofibration subcomplex of `N(FV)` (all edges injective). -/
noncomputable def M0 : C0.{u}.Subcomplex where
  obj m := {s | ∀ ⦃i j : Fin (m.unop.len + 1)⦄ (h : i ≤ j),
    Function.Injective (s.map (homOfLE h)).down}
  map f _ hs _ _ h := hs (f.unop.toOrderHom.monotone h)

/-- The fibration subcomplex of `N(FV)` (all edges surjective). -/
noncomputable def E0 : C0.{u}.Subcomplex where
  obj m := {s | ∀ ⦃i j : Fin (m.unop.len + 1)⦄ (h : i ≤ j),
    Function.Surjective (s.map (homOfLE h)).down}
  map f _ hs _ _ h := hs (f.unop.toOrderHom.monotone h)

lemma nerveFunctor_comp_app {X : SSet.{u}} {A B : Cat.{u, u}}
    (η : X ⟶ nerveFunctor.obj A) (F : A ⟶ B) (m : SimplexCategoryᵒᵖ) (s : X.obj m) :
    (η ≫ nerveFunctor.map F).app m s = (η.app m s) ⋙ F.toFunctor :=
  rfl

lemma unit_counit_nerve (m : SimplexCategoryᵒᵖ) (s : C0.{u}.obj m) :
    (nerveAdjunction.unit.app C0.{u}).app m s ⋙
      (nerveAdjunction.counit.app (Cat.of FV.{u})).toFunctor = s := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (nerveAdjunction.right_triangle_components (Cat.of FV.{u})) m) s
  exact (nerveFunctor_comp_app (nerveAdjunction.unit.app (nerveFunctor.obj (Cat.of FV.{u})))
    (nerveAdjunction.counit.app (Cat.of FV.{u})) m s).symm.trans h

lemma unit_counit_obj (m : SimplexCategoryᵒᵖ) (s : C0.{u}.obj m)
    (i : Fin (m.unop.len + 1)) :
    (nerveAdjunction.counit.app (Cat.of FV.{u})).toFunctor.obj
      (((nerveAdjunction.unit.app C0.{u}).app m s).obj i) = s.obj i :=
  Functor.congr_obj (unit_counit_nerve m s) i

lemma unit_counit_map (m : SimplexCategoryᵒᵖ) (s : C0.{u}.obj m)
    {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    (nerveAdjunction.counit.app (Cat.of FV.{u})).toFunctor.map
      (((nerveAdjunction.unit.app C0.{u}).app m s).map (homOfLE h)) =
      eqToHom (unit_counit_obj m s i) ≫ s.map (homOfLE h) ≫
        eqToHom (unit_counit_obj m s j).symm :=
  Functor.congr_hom (unit_counit_nerve m s) (homOfLE h)

lemma inj_of_conj_eqToHom {a a' b b' : FV.{u}} (ha : a' = a) (hb : b = b')
    {f : a ⟶ b} (hf : Function.Injective (eqToHom ha ≫ f ≫ eqToHom hb).down) :
    Function.Injective f.down := by
  subst ha; subst hb
  exact hf

lemma surj_of_conj_eqToHom {a a' b b' : FV.{u}} (ha : a' = a) (hb : b = b')
    {f : a ⟶ b} (hf : Function.Surjective (eqToHom ha ≫ f ≫ eqToHom hb).down) :
    Function.Surjective f.down := by
  subst ha; subst hb
  exact hf

lemma subM0 : IsSubcategory C0.{u} M0.{u} := by
  let ε : hoFunctor.obj C0.{u} ⥤ FV.{u} :=
    (nerveAdjunction.counit.app (Cat.of FV.{u})).toFunctor
  refine ⟨Set.univ, fun _ _ f => Function.Injective (ε.map f).down, ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [ε.map_id]
    exact Function.injective_id
  · intro x y z f g hf hg
    rw [ε.map_comp]
    exact hg.comp hf
  · intro _ _ _ _
    exact ⟨Set.mem_univ _, Set.mem_univ _⟩
  · intro m s
    constructor
    · intro hs
      refine ⟨fun _ => Set.mem_univ _, fun i j h => ?_⟩
      change Function.Injective (ε.map _).down
      rw [unit_counit_map m s h]
      exact (fv_injective_eqToHom _).comp ((hs h).comp (fv_injective_eqToHom _))
    · rintro ⟨_, hs⟩ i j h
      have h1 : Function.Injective (ε.map
          (((nerveAdjunction.unit.app C0.{u}).app m s).map (homOfLE h))).down := hs h
      rw [unit_counit_map m s h] at h1
      exact inj_of_conj_eqToHom _ _ h1

lemma subE0 : IsSubcategory C0.{u} E0.{u} := by
  let ε : hoFunctor.obj C0.{u} ⥤ FV.{u} :=
    (nerveAdjunction.counit.app (Cat.of FV.{u})).toFunctor
  refine ⟨Set.univ, fun _ _ f => Function.Surjective (ε.map f).down, ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [ε.map_id]
    exact Function.surjective_id
  · intro x y z f g hf hg
    rw [ε.map_comp]
    exact hg.comp hf
  · intro _ _ _ _
    exact ⟨Set.mem_univ _, Set.mem_univ _⟩
  · intro m s
    constructor
    · intro hs
      refine ⟨fun _ => Set.mem_univ _, fun i j h => ?_⟩
      change Function.Surjective (ε.map _).down
      rw [unit_counit_map m s h]
      exact (fv_surjective_eqToHom _).comp ((hs h).comp (fv_surjective_eqToHom _))
    · rintro ⟨_, hs⟩ i j h
      have h1 : Function.Surjective (ε.map
          (((nerveAdjunction.unit.app C0.{u}).app m s).map (homOfLE h))).down := hs h
      rw [unit_counit_map m s h] at h1
      exact surj_of_conj_eqToHom _ _ h1

lemma memM0_obj (x : C0.{u} _⦋0⦌) : x ∈ M0.{u}.obj (Opposite.op ⦋0⦌) := by
  intro i j h
  have hij : i = j := Subsingleton.elim (α := Fin 1) i j
  subst hij
  have hid : x.map (homOfLE h) = 𝟙 (x.obj i) := x.map_id i
  rw [hid]
  exact Function.injective_id

lemma memE0_obj (x : C0.{u} _⦋0⦌) : x ∈ E0.{u}.obj (Opposite.op ⦋0⦌) := by
  intro i j h
  have hij : i = j := Subsingleton.elim (α := Fin 1) i j
  subst hij
  have hid : x.map (homOfLE h) = 𝟙 (x.obj i) := x.map_id i
  rw [hid]
  exact Function.surjective_id

lemma memM0_edge_iff (e : C0.{u} _⦋1⦌) :
    e ∈ M0.{u}.obj (Opposite.op ⦋1⦌) ↔ Function.Injective e.hom.down := by
  constructor
  · intro he
    exact he (Fin.zero_le 1)
  · intro he i j h
    fin_cases i <;> fin_cases j
    · have hid : e.map (homOfLE h) = 𝟙 (e.obj 0) := e.map_id 0
      rw [hid]; exact Function.injective_id
    · exact he
    · exact absurd h (Nat.not_succ_le_zero 0)
    · have hid : e.map (homOfLE h) = 𝟙 (e.obj 1) := e.map_id 1
      rw [hid]; exact Function.injective_id

lemma memE0_edge_iff (e : C0.{u} _⦋1⦌) :
    e ∈ E0.{u}.obj (Opposite.op ⦋1⦌) ↔ Function.Surjective e.hom.down := by
  constructor
  · intro he
    exact he (Fin.zero_le 1)
  · intro he i j h
    fin_cases i <;> fin_cases j
    · have hid : e.map (homOfLE h) = 𝟙 (e.obj 0) := e.map_id 0
      rw [hid]; exact Function.surjective_id
    · exact he
    · exact absurd h (Nat.not_succ_le_zero 0)
    · have hid : e.map (homOfLE h) = 𝟙 (e.obj 1) := e.map_id 1
      rw [hid]; exact Function.surjective_id

lemma memM0_equiv (e : C0.{u} _⦋1⦌) (he : IsEquivalence C0.{u} e) :
    e ∈ M0.{u}.obj (Opposite.op ⦋1⦌) := by
  rw [memM0_edge_iff]
  let ε : hoFunctor.obj C0.{u} ⥤ FV.{u} :=
    (nerveAdjunction.counit.app (Cat.of FV.{u})).toFunctor
  let u1 := ((nerveAdjunction.unit.app C0.{u}).app (Opposite.op ⦋1⦌) e).map
    (homOfLE (Fin.zero_le 1))
  have _ : IsIso u1 := he
  have _ : IsIso (ε.map u1) := Functor.map_isIso ε u1
  have hinj : Function.Injective (ε.map u1).down := fv_injective_of_isIso (ε.map u1)
  rw [unit_counit_map (Opposite.op ⦋1⦌) e (Fin.zero_le 1)] at hinj
  exact inj_of_conj_eqToHom _ _ hinj

lemma memE0_equiv (e : C0.{u} _⦋1⦌) (he : IsEquivalence C0.{u} e) :
    e ∈ E0.{u}.obj (Opposite.op ⦋1⦌) := by
  rw [memE0_edge_iff]
  let ε : hoFunctor.obj C0.{u} ⥤ FV.{u} :=
    (nerveAdjunction.counit.app (Cat.of FV.{u})).toFunctor
  let u1 := ((nerveAdjunction.unit.app C0.{u}).app (Opposite.op ⦋1⦌) e).map
    (homOfLE (Fin.zero_le 1))
  have _ : IsIso u1 := he
  have _ : IsIso (ε.map u1) := Functor.map_isIso ε u1
  have hsurj : Function.Surjective (ε.map u1).down := fv_surjective_of_isIso (ε.map u1)
  rw [unit_counit_map (Opposite.op ⦋1⦌) e (Fin.zero_le 1)] at hsurj
  exact surj_of_conj_eqToHom _ _ hsurj

/-! ### 3. 2-Coskeletal extension helpers for morphisms into `N(FV)` -/

/-- Ordered 1-simplex `⦋1⦌ ⟶ ⦋m⦌` picking two elements `i ≤ j`. -/
def pairSimplex {m : ℕ} {i j : Fin (m + 1)} (h : i ≤ j) :
    (⦋1⦌ : SimplexCategory) ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun t => if t = 0 then i else j, fun a b hab => by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact h
      · exact absurd hab (Nat.not_succ_le_zero 0)
      · exact le_rfl⟩

/-- Ordered 2-simplex `⦋2⦌ ⟶ ⦋m⦌` picking three elements `i ≤ j ≤ k`. -/
def tripleSimplex {m : ℕ} {i j k : Fin (m + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    (⦋2⦌ : SimplexCategory) ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun t : Fin 3 => if t = 0 then i else if t = 1 then j else k, fun a b hab => by
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact hij
      · exact le_trans hij hjk
      · exact absurd hab (Nat.not_succ_le_zero 0)
      · exact le_rfl
      · exact hjk
      · exact absurd hab (Nat.not_succ_le_zero 1)
      · exact absurd hab (fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h))
      · exact le_rfl⟩

lemma ulift_le {P : Type} [Preorder P] {a b : ULift.{u} P} (f : a ⟶ b) : a.down ≤ b.down :=
  f.down.down

/-- Equality of two composable arrows in `FV` from agreement on objects and edges. -/
lemma composableArrows_ext_fv {m : ℕ} {s t : ComposableArrows FV.{u} m}
    (hobj : ∀ i : Fin (m + 1), s.obj i = t.obj i)
    (hmap : ∀ (i j : Fin (m + 1)) (h : i ≤ j),
      s.map (homOfLE h) = eqToHom (hobj i) ≫ t.map (homOfLE h) ≫ eqToHom (hobj j).symm) :
    s = t :=
  CategoryTheory.Functor.ext_of_iso
    { hom := { app := fun i => eqToHom (hobj i)
               naturality := fun i j f => by
                 rw [show f = homOfLE (leOfHom f) from rfl, hmap i j (leOfHom f)]
                 simp }
      inv := { app := fun i => eqToHom (hobj i).symm
               naturality := fun i j f => by
                 rw [show f = homOfLE (leOfHom f) from rfl, hmap i j (leOfHom f)]
                 simp } }
    (fun i => hobj i)
    (fun _ => rfl)

/-- Vertex of a poset nerve subcomplex. -/
noncomputable def mkVert {P : Type} [Preorder P] (p : P) :
    (posetNerve.{u} P) _⦋0⦌ :=
  ComposableArrows.mk₀ (ULift.up p)

/-- Edge of a poset nerve subcomplex. -/
noncomputable def mkEdge {P : Type} [Preorder P] {p q : P} (h : p ≤ q) :
    (posetNerve.{u} P) _⦋1⦌ :=
  @ComposableArrows.mk₁ (ULift.{u} P) _ (ULift.up p) (ULift.up q) (homOfLE h)

/-- Triangle of a poset nerve subcomplex. -/
noncomputable def mkTri {P : Type} [Preorder P] {p q r : P} (h1 : p ≤ q) (h2 : q ≤ r) :
    (posetNerve.{u} P) _⦋2⦌ :=
  @ComposableArrows.mk₂ (ULift.{u} P) _
    (ULift.up p) (ULift.up q) (ULift.up r) (homOfLE h1) (homOfLE h2)

@[local simp]
lemma mkVert_obj {P : Type} [Preorder P] (p : P) (k : Fin 1) :
    (mkVert.{u} p).obj k = ULift.up p := rfl

@[local simp]
lemma mkEdge_obj_zero {P : Type} [Preorder P] {p q : P} (h : p ≤ q) :
    (mkEdge.{u} h).obj 0 = ULift.up p := rfl

@[local simp]
lemma mkEdge_obj_one {P : Type} [Preorder P] {p q : P} (h : p ≤ q) :
    (mkEdge.{u} h).obj 1 = ULift.up q := rfl

lemma poset_map_const {P : Type} [Preorder P] {m : ℕ}
    (s : (posetNerve.{u} P) _⦋m⦌) (k : Fin (m + 1)) :
    (posetNerve.{u} P).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op s =
      mkVert.{u} (s.obj k).down :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

lemma poset_map_pair {P : Type} [Preorder P] {m : ℕ}
    (s : (posetNerve.{u} P) _⦋m⦌) {i j : Fin (m + 1)} (h : i ≤ j) :
    (posetNerve.{u} P).map (pairSimplex h).op s =
      mkEdge.{u} (ulift_le (s.map (homOfLE h))) :=
  CategoryTheory.Functor.ext
    (fun t => by fin_cases t <;> rfl)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- Extract the object of `FV` assigned by `α : B ⟶ C0` to a vertex in `B`. -/
noncomputable def subVert {P : Type} [Preorder P] {B : (posetNerve.{u} P).Subcomplex}
    (α : (B : SSet.{u}) ⟶ C0.{u}) (p : P) (hp : mkVert.{u} p ∈ B.obj (Opposite.op ⦋0⦌)) :
    FV.{u} :=
  (α.app (Opposite.op ⦋0⦌) ⟨mkVert.{u} p, hp⟩).obj 0

lemma subEdge_src {P : Type} [Preorder P] {B : (posetNerve.{u} P).Subcomplex}
    (α : (B : SSet.{u}) ⟶ C0.{u}) {p q : P} (h : p ≤ q)
    (he : mkEdge.{u} h ∈ B.obj (Opposite.op ⦋1⦌))
    (hp : mkVert.{u} p ∈ B.obj (Opposite.op ⦋0⦌)) :
    (α.app (Opposite.op ⦋1⦌) ⟨mkEdge.{u} h, he⟩).obj 0 = subVert α p hp := by
  have hnat := NatTrans.naturality_apply α (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
    (⟨mkEdge.{u} h, he⟩ : (B : SSet.{u}) _⦋1⦌)
  have hsub : (B : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
      (⟨mkEdge.{u} h, he⟩ : (B : SSet.{u}) _⦋1⦌) = ⟨mkVert.{u} p, hp⟩ :=
    Subtype.ext (poset_map_const (mkEdge.{u} h) 0)
  rw [hsub] at hnat
  exact Functor.congr_obj hnat.symm 0

lemma subEdge_tgt {P : Type} [Preorder P] {B : (posetNerve.{u} P).Subcomplex}
    (α : (B : SSet.{u}) ⟶ C0.{u}) {p q : P} (h : p ≤ q)
    (he : mkEdge.{u} h ∈ B.obj (Opposite.op ⦋1⦌))
    (hq : mkVert.{u} q ∈ B.obj (Opposite.op ⦋0⦌)) :
    (α.app (Opposite.op ⦋1⦌) ⟨mkEdge.{u} h, he⟩).obj 1 = subVert α q hq := by
  have hnat := NatTrans.naturality_apply α (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
    (⟨mkEdge.{u} h, he⟩ : (B : SSet.{u}) _⦋1⦌)
  have hsub : (B : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
      (⟨mkEdge.{u} h, he⟩ : (B : SSet.{u}) _⦋1⦌) = ⟨mkVert.{u} q, hq⟩ :=
    Subtype.ext (poset_map_const (mkEdge.{u} h) 1)
  rw [hsub] at hnat
  exact Functor.congr_obj hnat.symm 0

/-- Extract the morphism in `FV` assigned by `α : B ⟶ C0` to an edge in `B`. -/
noncomputable def subEdge {P : Type} [Preorder P] {B : (posetNerve.{u} P).Subcomplex}
    (α : (B : SSet.{u}) ⟶ C0.{u}) {p q : P} (h : p ≤ q)
    (he : mkEdge.{u} h ∈ B.obj (Opposite.op ⦋1⦌))
    (hp : mkVert.{u} p ∈ B.obj (Opposite.op ⦋0⦌))
    (hq : mkVert.{u} q ∈ B.obj (Opposite.op ⦋0⦌)) :
    subVert α p hp ⟶ subVert α q hq :=
  eqToHom (subEdge_src α h he hp).symm ≫
    (α.app (Opposite.op ⦋1⦌) ⟨mkEdge.{u} h, he⟩).hom ≫
    eqToHom (subEdge_tgt α h he hq)

lemma eqToHom_sandwich_id {x1 x2 x3 x4 : FV.{u}}
    (h1 : x1 = x2) (h2 : x2 = x3) (h3 : x3 = x4) (h4 : x4 = x1) :
    eqToHom h1 ≫ (eqToHom h2 ≫ 𝟙 x3 ≫ eqToHom h3) ≫ eqToHom h4 = 𝟙 x1 := by
  cases h1; cases h2; cases h3; rfl

lemma eqToHom_sandwich {x1 x2 x3 y1 y2 y3 : FV.{u}} (f : x3 ⟶ y3)
    (h1 : x1 = x2) (h2 : x2 = x3) (h3 : y3 = y2) (h4 : y2 = y1)
    (hx : x1 = x3) (hy : y3 = y1) :
    eqToHom h1 ≫ (eqToHom h2 ≫ f ≫ eqToHom h3) ≫ eqToHom h4 =
      eqToHom hx ≫ f ≫ eqToHom hy := by
  cases h1; cases h2; cases h3; cases h4; rfl

lemma eqToHom_sandwich6 {x1 x2 x3 x4 y1 y2 y3 y4 : FV.{u}} (f : x4 ⟶ y4)
    (h1 : x1 = x2) (h2 : x2 = x3) (h3 : x3 = x4)
    (k3 : y4 = y3) (k2 : y3 = y2) (k1 : y2 = y1)
    (hx : x1 = x4) (hy : y4 = y1) :
    eqToHom h1 ≫ (eqToHom h2 ≫ (eqToHom h3 ≫ f ≫ eqToHom k3) ≫ eqToHom k2) ≫ eqToHom k1 =
      eqToHom hx ≫ f ≫ eqToHom hy := by
  cases h1; cases h2; cases h3; cases k1; cases k2; cases k3; rfl

lemma eqToHom_cancel_l {x y z : FV.{u}} (h1 : x = y) (h2 : y = x) (f : x ⟶ z) :
    eqToHom h1 ≫ eqToHom h2 ≫ f = f := by
  subst h1; exact Category.id_comp f

lemma eqToHom_conj_cancel {a a' b b' c : FV.{u}}
    (ha : a' = a) (g : a ⟶ b) (hb : b = b') (j : b' ⟶ c) :
    eqToHom ha.symm ≫ (eqToHom ha ≫ g ≫ eqToHom hb) ≫ j = g ≫ eqToHom hb ≫ j := by
  subst ha hb; simp

lemma eqToHom_mid_cancel {b b' d d' c : FV.{u}}
    (hb : b' = b) (ib : b ⟶ d) (hd : d = d') (h : d ⟶ c) (j : b' ⟶ c)
    (hdb : ib ≫ h = eqToHom hb.symm ≫ j) :
    (eqToHom hb ≫ ib ≫ eqToHom hd) ≫ eqToHom hd.symm ≫ h = j := by
  subst hb hd; simpa using hdb

lemma functor_map_cast {C : Type*} [Category* C] {J : Type*} [Category* J]
    (F : J ⥤ C) {a b a' b' : J} (f : a ⟶ b) (f' : a' ⟶ b')
    (ha : a = a') (hb : b = b')
    (hf : f = eqToHom ha ≫ f' ≫ eqToHom hb.symm) :
    F.map f = eqToHom (congrArg F.obj ha) ≫ F.map f' ≫ eqToHom (congrArg F.obj hb).symm := by
  subst ha hb; cases (by simpa using hf : f = f'); simp

lemma subEdge_refl {P : Type} [Preorder P] {B : (posetNerve.{u} P).Subcomplex}
    (α : (B : SSet.{u}) ⟶ C0.{u}) (p : P)
    (he : mkEdge.{u} (le_refl p) ∈ B.obj (Opposite.op ⦋1⦌))
    (hp : mkVert.{u} p ∈ B.obj (Opposite.op ⦋0⦌)) :
    subEdge α (le_refl p) he hp hp = 𝟙 (subVert α p hp) := by
  have hnat := NatTrans.naturality_apply α (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
    (⟨mkVert.{u} p, hp⟩ : (B : SSet.{u}) _⦋0⦌)
  have hsub : (B : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      (⟨mkVert.{u} p, hp⟩ : (B : SSet.{u}) _⦋0⦌) = ⟨mkEdge.{u} (le_refl p), he⟩ :=
    Subtype.ext (CategoryTheory.Functor.ext
      (fun t => by fin_cases t <;> rfl) (fun _ _ _ => Subsingleton.elim _ _))
  rw [hsub] at hnat
  have hhom := Functor.congr_hom hnat (homOfLE (Fin.zero_le (1 : Fin 2)))
  simp only [subEdge, ComposableArrows.hom]
  change eqToHom _ ≫ (α.app (Opposite.op ⦋1⦌) ⟨mkEdge.{u} (le_refl p), he⟩).map
    (homOfLE (Fin.zero_le 1)) ≫ eqToHom _ = _
  have hid : ((C0.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      (α.app (Opposite.op ⦋0⦌) ⟨mkVert.{u} p, hp⟩)).map (homOfLE (Fin.zero_le (1 : Fin 2)))) =
      𝟙 (subVert α p hp) :=
    (α.app (Opposite.op ⦋0⦌) ⟨mkVert.{u} p, hp⟩).map_id 0
  have hhom' : (α.app (Opposite.op ⦋1⦌) ⟨mkEdge.{u} (le_refl p), he⟩).map
      (homOfLE (Fin.zero_le (1 : Fin 2))) =
      eqToHom (Functor.congr_obj hnat 0) ≫ 𝟙 (subVert α p hp) ≫
        eqToHom (Functor.congr_obj hnat 1).symm :=
    hhom.trans (congrArg (fun k => eqToHom _ ≫ k ≫ eqToHom _) hid)
  exact (congrArg (fun k => eqToHom (subEdge_src α (le_refl p) he hp).symm ≫ k ≫
      eqToHom (subEdge_tgt α (le_refl p) he hp)) hhom').trans
    (eqToHom_sandwich_id (subEdge_src α (le_refl p) he hp).symm
      (Functor.congr_obj hnat 0) (Functor.congr_obj hnat 1).symm
      (subEdge_tgt α (le_refl p) he hp))

lemma subEdge_comp {P : Type} [Preorder P] {B : (posetNerve.{u} P).Subcomplex}
    (α : (B : SSet.{u}) ⟶ C0.{u}) {p q r : P} (h1 : p ≤ q) (h2 : q ≤ r)
    (ht : mkTri.{u} h1 h2 ∈ B.obj (Opposite.op ⦋2⦌))
    (he1 : mkEdge.{u} h1 ∈ B.obj (Opposite.op ⦋1⦌))
    (he2 : mkEdge.{u} h2 ∈ B.obj (Opposite.op ⦋1⦌))
    (he12 : mkEdge.{u} (le_trans h1 h2) ∈ B.obj (Opposite.op ⦋1⦌))
    (hp : mkVert.{u} p ∈ B.obj (Opposite.op ⦋0⦌))
    (hq : mkVert.{u} q ∈ B.obj (Opposite.op ⦋0⦌))
    (hr : mkVert.{u} r ∈ B.obj (Opposite.op ⦋0⦌)) :
    subEdge α h1 he1 hp hq ≫ subEdge α h2 he2 hq hr =
      subEdge α (le_trans h1 h2) he12 hp hr := by
  let tSimp : (B : SSet.{u}) _⦋2⦌ := ⟨mkTri.{u} h1 h2, ht⟩
  set T := α.app (Opposite.op ⦋2⦌) tSimp
  have hpair : ∀ (a b : Fin 3) (hab : a ≤ b) {x y : P} (hxy : x ≤ y)
      (hxe : mkEdge.{u} hxy ∈ B.obj (Opposite.op ⦋1⦌))
      (hvx : mkVert.{u} x ∈ B.obj (Opposite.op ⦋0⦌))
      (hvy : mkVert.{u} y ∈ B.obj (Opposite.op ⦋0⦌))
      (hax : ((mkTri.{u} h1 h2).obj a).down = x)
      (hby : ((mkTri.{u} h1 h2).obj b).down = y)
      (hev : T.obj a = subVert α x hvx) (hfv : T.obj b = subVert α y hvy),
      subEdge α hxy hxe hvx hvy =
        eqToHom hev.symm ≫ T.map (homOfLE hab) ≫ eqToHom hfv := by
    intro a b hab x y hxy hxe hvx hvy hax hby hev hfv
    have hnat := NatTrans.naturality_apply α (pairSimplex hab).op tSimp
    have hsub : (B : SSet.{u}).map (pairSimplex hab).op tSimp = ⟨mkEdge.{u} hxy, hxe⟩ := by
      apply Subtype.ext
      refine CategoryTheory.Functor.ext (fun t => ?_) (fun _ _ _ => Subsingleton.elim _ _)
      fin_cases t
      · exact ULift.ext _ _ hax
      · exact ULift.ext _ _ hby
    rw [hsub] at hnat
    have hhom := Functor.congr_hom hnat (homOfLE (Fin.zero_le (1 : Fin 2)))
    simp only [subEdge, ComposableArrows.hom]
    change eqToHom _ ≫ (α.app (Opposite.op ⦋1⦌) ⟨mkEdge.{u} hxy, hxe⟩).map
      (homOfLE (Fin.zero_le 1)) ≫ eqToHom _ = _
    rw [hhom]
    change eqToHom _ ≫ (eqToHom _ ≫ T.map (homOfLE hab) ≫ eqToHom _) ≫ eqToHom _ = _
    exact eqToHom_sandwich (T.map (homOfLE hab)) _ _ _ _ hev.symm hfv
  have hvert : ∀ (a : Fin 3) {x : P} (hvx : mkVert.{u} x ∈ B.obj (Opposite.op ⦋0⦌))
      (hax : ((mkTri.{u} h1 h2).obj a).down = x), T.obj a = subVert α x hvx := by
    intro a x hvx hax
    have hnat := NatTrans.naturality_apply α (SimplexCategory.const ⦋0⦌ ⦋2⦌ a).op tSimp
    have hsub : (B : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ a).op tSimp =
        ⟨mkVert.{u} x, hvx⟩ :=
      Subtype.ext (CategoryTheory.Functor.ext (fun _ => ULift.ext _ _ hax)
        (fun _ _ _ => Subsingleton.elim _ _))
    rw [hsub] at hnat
    exact Functor.congr_obj hnat.symm 0
  have hv0 : T.obj 0 = subVert α p hp := hvert 0 hp rfl
  have hv1 : T.obj 1 = subVert α q hq := hvert 1 hq rfl
  have hv2 : T.obj 2 = subVert α r hr := hvert 2 hr rfl
  have h01 : (0 : Fin 3) ≤ 1 := Fin.zero_le 1
  have h12 : (1 : Fin 3) ≤ 2 := Fin.le_last 1
  have h02 : (0 : Fin 3) ≤ 2 := Fin.zero_le 2
  rw [hpair 0 1 h01 h1 he1 hp hq rfl rfl hv0 hv1,
      hpair 1 2 h12 h2 he2 hq hr rfl rfl hv1 hv2,
      hpair 0 2 h02 (le_trans h1 h2) he12 hp hr rfl rfl hv0 hv2]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (T.map (homOfLE h01)), ← T.map_comp]
  rfl

/-- Master 2-coskeletal verification lemma: `B.ι ≫ nerveMap G = α` follows from agreement
on vertices and edges belonging to `B`. -/
lemma subcomplex_nerveMap_eq {P : Type} [Preorder P] {B : (posetNerve.{u} P).Subcomplex}
    (α : (B : SSet.{u}) ⟶ C0.{u}) (G : ULift.{u} P ⥤ FV.{u})
    (hV : ∀ (p : P) (hp : mkVert.{u} p ∈ B.obj (Opposite.op ⦋0⦌)),
      G.obj (ULift.up p) = subVert α p hp)
    (hE : ∀ {p q : P} (h : p ≤ q) (he : mkEdge.{u} h ∈ B.obj (Opposite.op ⦋1⦌))
      (hp : mkVert.{u} p ∈ B.obj (Opposite.op ⦋0⦌))
      (hq : mkVert.{u} q ∈ B.obj (Opposite.op ⦋0⦌)),
      G.map (homOfLE h) = eqToHom (hV p hp) ≫ subEdge α h he hp hq ≫ eqToHom (hV q hq).symm) :
    B.ι ≫ nerveMap G = α := by
  refine NatTrans.ext (funext fun m => ?_)
  induction m using Opposite.rec with
  | op m =>
    induction m using SimplexCategory.rec with
    | _ d =>
      ext ⟨s, hs⟩
      let sm : (B : SSet.{u}) _⦋d⦌ := ⟨s, hs⟩
      refine composableArrows_ext_fv (fun k => ?_) (fun i j hij => ?_)
      ·
        have hk : mkVert.{u} (s.obj k).down ∈ B.obj (Opposite.op ⦋0⦌) := by
          rw [← poset_map_const s k]
          exact B.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op hs
        have hnat := NatTrans.naturality_apply α (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op sm
        have hsub : (B : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op sm =
            ⟨mkVert.{u} (s.obj k).down, hk⟩ := Subtype.ext (poset_map_const s k)
        rw [hsub] at hnat
        exact (hV (s.obj k).down hk).trans (Functor.congr_obj hnat 0)
      · have hle : (s.obj i).down ≤ (s.obj j).down := ulift_le (s.map (homOfLE hij))
        have hi : mkVert.{u} (s.obj i).down ∈ B.obj (Opposite.op ⦋0⦌) := by
          rw [← poset_map_const s i]
          exact B.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op hs
        have hj : mkVert.{u} (s.obj j).down ∈ B.obj (Opposite.op ⦋0⦌) := by
          rw [← poset_map_const s j]
          exact B.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op hs
        have he : mkEdge.{u} hle ∈ B.obj (Opposite.op ⦋1⦌) := by
          rw [← poset_map_pair s hij]
          exact B.map (pairSimplex hij).op hs
        have hnat := NatTrans.naturality_apply α (pairSimplex hij).op sm
        have hsub : (B : SSet.{u}).map (pairSimplex hij).op sm = ⟨mkEdge.{u} hle, he⟩ :=
          Subtype.ext (poset_map_pair s hij)
        rw [hsub] at hnat
        have hhom := Functor.congr_hom hnat (homOfLE (Fin.zero_le (1 : Fin 2)))
        change G.map (homOfLE hle) = _
        rw [hE hle he hi hj]
        simp only [subEdge, ComposableArrows.hom]
        change eqToHom _ ≫ (eqToHom _ ≫
          (α.app (Opposite.op ⦋1⦌) ⟨mkEdge.{u} hle, he⟩).map (homOfLE (Fin.zero_le 1)) ≫
          eqToHom _) ≫ eqToHom _ = _
        rw [hhom]
        exact eqToHom_sandwich6 ((α.app (Opposite.op ⦋d⦌) sm).map (homOfLE hij)) _ _ _ _ _ _ _ _

/-- Construct a functor `ULift.{u} P ⥤ FV.{u}` from object and morphism data. -/
def mkPosetFunctor {P : Type} [Preorder P]
    (obj : P → FV.{u})
    (map : ∀ {p q : P}, p ≤ q → (obj p ⟶ obj q))
    (map_id : ∀ p : P, map (le_refl p) = 𝟙 (obj p))
    (map_comp : ∀ {p q r : P} (h1 : p ≤ q) (h2 : q ≤ r),
      map h1 ≫ map h2 = map (le_trans h1 h2)) :
    ULift.{u} P ⥤ FV.{u} where
  obj x := obj x.down
  map f := map (ulift_le f)
  map_id x := map_id x.down
  map_comp f g := (map_comp (ulift_le f) (ulift_le g)).symm

/-- Canonical isomorphism `Δ[n] ≅ posetNerve (Fin (n + 1))` in `SSet.{u}`. -/
noncomputable def stdSimplexIsoPosetNerve (n : ℕ) :
    (Δ[n] : SSet.{u}) ≅ posetNerve.{u} (Fin (n + 1)) :=
  NatIso.ofComponents
    (fun m => Equiv.toIso
      { toFun := fun f =>
          { obj := fun k => ULift.up ((stdSimplex.objEquiv f).toOrderHom k)
            map := fun h => homOfLE ((stdSimplex.objEquiv f).toOrderHom.monotone (leOfHom h)) }
        invFun := fun s =>
          stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
            ⟨fun k => (s.obj k).down, fun _ _ h => ulift_le (s.map (homOfLE h))⟩)
        left_inv := fun f => stdSimplex.objEquiv.injective (by
          rw [Equiv.apply_symm_apply]
          exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
        right_inv := fun s =>
          CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _) })
    (fun _ => by ext; rfl)

/-- Non-surjective subcomplex of `posetNerve (Fin (n + 1))` matching `∂Δ[n]`. -/
noncomputable def finBoundary (n : ℕ) : (posetNerve.{u} (Fin (n + 1))).Subcomplex where
  obj m := {s | ∃ i : Fin (n + 1), ∀ k : Fin (m.unop.len + 1), s.obj k ≠ ULift.up i}
  map f _ hs := Exists.elim hs (fun i hi => ⟨i, fun k => hi (f.unop.toOrderHom k)⟩)

lemma stdSimplex_mem_boundary_iff {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (f : (Δ[n] : SSet.{u}).obj m) :
    f ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj m ↔
      (stdSimplexIsoPosetNerve.{u} n).hom.app m f ∈ (finBoundary.{u} n).obj m := by
  let S : (Δ[n] : SSet.{u}).Subcomplex :=
    { obj := fun k =>
        {g | (stdSimplexIsoPosetNerve.{u} n).hom.app k g ∈ (finBoundary.{u} n).obj k}
      map := fun {k1 k2} θ g hg => by
        change (stdSimplexIsoPosetNerve.{u} n).hom.app k2 ((Δ[n] : SSet.{u}).map θ g) ∈
          (finBoundary.{u} n).obj k2
        rw [NatTrans.naturality_apply (stdSimplexIsoPosetNerve.{u} n).hom θ g]
        exact (finBoundary.{u} n).map θ hg }
  constructor
  · intro hf
    have hle : (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) ≤ S := by
      rw [SSet.boundary_eq_iSup]
      refine iSup_le fun i k g hg => ?_
      rw [stdSimplex.mem_face_iff] at hg
      refine ⟨i, fun r hr => ?_⟩
      have hmem := hg r
      simp only [Finset.mem_compl, Finset.mem_singleton] at hmem
      exact hmem (congrArg ULift.down hr)
    exact hle m hf
  · rintro ⟨i, hi⟩
    have hle : stdSimplex.face ({i}ᶜ : Finset (Fin (n + 1))) ≤ ∂Δ[n] := by
      rw [SSet.boundary_eq_iSup]
      exact le_iSup (fun j : Fin (n + 1) => stdSimplex.face ({j}ᶜ : Finset (Fin (n + 1)))) i
    refine hle m ?_
    rw [stdSimplex.mem_face_iff]
    intro r
    simp only [Finset.mem_compl, Finset.mem_singleton]
    exact fun hr => hi r (congrArg ULift.up hr)

/-- Canonical isomorphism `∂Δ[n] ≅ finBoundary n` compatible with the inclusions. -/
noncomputable def boundaryIsoFinBoundary (n : ℕ) :
    (∂Δ[n] : SSet.{u}) ≅ (finBoundary.{u} n : SSet.{u}) :=
  NatIso.ofComponents
    (fun m => Equiv.toIso
      { toFun := fun x =>
          ⟨(stdSimplexIsoPosetNerve.{u} n).hom.app m x.1,
            (stdSimplex_mem_boundary_iff x.1).mp x.2⟩
        invFun := fun y =>
          ⟨(stdSimplexIsoPosetNerve.{u} n).inv.app m y.1,
            (stdSimplex_mem_boundary_iff _).mpr (by
              have hy : (stdSimplexIsoPosetNerve.{u} n).hom.app m
                  ((stdSimplexIsoPosetNerve.{u} n).inv.app m y.1) = y.1 :=
                ConcreteCategory.congr_hom ((stdSimplexIsoPosetNerve.{u} n).app m).inv_hom_id y.1
              rw [hy]; exact y.2)⟩
        left_inv := fun x => Subtype.ext
          (ConcreteCategory.congr_hom ((stdSimplexIsoPosetNerve.{u} n).app m).hom_inv_id x.1)
        right_inv := fun y => Subtype.ext
          (ConcreteCategory.congr_hom ((stdSimplexIsoPosetNerve.{u} n).app m).inv_hom_id y.1) })
    (fun _ => by ext; rfl)

lemma boundaryIso_comm (n : ℕ) :
    (boundaryIsoFinBoundary.{u} n).hom ≫ (finBoundary.{u} n).ι =
      (∂Δ[n]).ι ≫ (stdSimplexIsoPosetNerve.{u} n).hom := by
  ext m x
  rfl

/-! ### 4. Zero objects of `N(FV)` -/

/-- The zero vector space as a 0-simplex of `C0`. -/
noncomputable def zeroObj0 : C0.{u} _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨0⟩ : FV.{u})

lemma fin_zero_ne_one (n : ℕ) : (0 : Fin (n + 2)) ≠ 1 := by
  intro h
  have hv : (0 : ℕ) = (1 : Fin (n + 2)).val := congrArg Fin.val h
  rw [Fin.val_one] at hv
  exact Nat.zero_ne_one hv

lemma exists_fin_ne₁ {n : ℕ} (a : Fin (n + 2)) : ∃ i : Fin (n + 2), i ≠ a := by
  by_cases h : a = 0
  · exact ⟨1, fun h1 => fin_zero_ne_one n (h.symm.trans h1.symm)⟩
  · exact ⟨0, fun h0 => h h0.symm⟩

lemma exists_fin_ne₂ {n : ℕ} (a b : Fin (n + 3)) : ∃ i : Fin (n + 3), i ≠ a ∧ i ≠ b := by
  have hcard : ({a, b} : Finset (Fin (n + 3))).card < (Finset.univ : Finset (Fin (n + 3))).card :=
    lt_of_le_of_lt Finset.card_le_two (by simp)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  exact ⟨i, hi⟩

lemma exists_fin_ne₃ {n : ℕ} (a b c : Fin (n + 4)) :
    ∃ i : Fin (n + 4), i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  have hcard : ({a, b, c} : Finset (Fin (n + 4))).card <
      (Finset.univ : Finset (Fin (n + 4))).card :=
    lt_of_le_of_lt Finset.card_le_three (by simp)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  exact ⟨i, hi.1, hi.2.1, hi.2.2⟩

lemma finBdry_vert {n : ℕ} (a : Fin (n + 2)) :
    mkVert.{u} a ∈ (finBoundary.{u} (n + 1)).obj (Opposite.op ⦋0⦌) := by
  obtain ⟨i, hi⟩ := exists_fin_ne₁ a
  exact ⟨i, fun _ hk => hi (congrArg ULift.down hk).symm⟩

lemma finBdry_edge {n : ℕ} {a b : Fin (n + 3)} (h : a ≤ b) :
    mkEdge.{u} h ∈ (finBoundary.{u} (n + 2)).obj (Opposite.op ⦋1⦌) := by
  obtain ⟨i, ha, hb⟩ := exists_fin_ne₂ a b
  refine ⟨i, fun k hk => ?_⟩
  fin_cases k
  · exact ha (congrArg ULift.down hk).symm
  · exact hb (congrArg ULift.down hk).symm

lemma finBdry_tri {n : ℕ} {a b c : Fin (n + 4)} (h1 : a ≤ b) (h2 : b ≤ c) :
    mkTri.{u} h1 h2 ∈ (finBoundary.{u} (n + 3)).obj (Opposite.op ⦋2⦌) := by
  obtain ⟨i, ha, hb, hc⟩ := exists_fin_ne₃ a b c
  refine ⟨i, fun k hk => ?_⟩
  fin_cases k
  · exact ha (congrArg ULift.down hk).symm
  · exact hb (congrArg ULift.down hk).symm
  · exact hc (congrArg ULift.down hk).symm

lemma yonedaEquiv_comp_apply {X Y : SSet.{u}} {m : SimplexCategory}
    (f : (SSet.stdSimplex.obj m : SSet.{u}) ⟶ X) (g : X ⟶ Y) :
    SSet.yonedaEquiv (f ≫ g) = g.app (Opposite.op m) (SSet.yonedaEquiv f) := rfl

lemma inl_ne_inr_lex {α β : Type} {a : α} {b : β} :
    (toLex (Sum.inl a) : α ⊕ₗ β) ≠ toLex (Sum.inr b) :=
  fun h => nomatch congrArg ofLex h

lemma inr_ne_inr_lex {α β : Type} {b1 b2 : β} (h : b1 ≠ b2) :
    (toLex (Sum.inr b1) : α ⊕ₗ β) ≠ toLex (Sum.inr b2) :=
  fun heq => h (Sum.inr.inj (congrArg ofLex heq))

lemma isZero_zeroObj0 : IsZeroObject C0.{u} zeroObj0.{u} := by
  have extract_vert : ∀ (n : ℕ) (j : Fin (n + 2)) (α : (∂Δ[n + 1] : SSet.{u}) ⟶ C0.{u}),
      (∀ v : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}),
        v ≫ (∂Δ[n + 1]).ι = SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j) →
        SSet.yonedaEquiv (v ≫ α) = zeroObj0.{u}) →
      subVert ((boundaryIsoFinBoundary.{u} (n + 1)).inv ≫ α) j (finBdry_vert j) = ⟨0⟩ := by
    intro n j α hα
    let w : (Δ[0] : SSet.{u}) ⟶ (finBoundary.{u} (n + 1) : SSet.{u}) :=
      SSet.yonedaEquiv.symm ⟨mkVert.{u} j, finBdry_vert j⟩
    let v : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
      w ≫ (boundaryIsoFinBoundary.{u} (n + 1)).inv
    have hv : v ≫ (∂Δ[n + 1]).ι = SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j) := by
      rw [← cancel_mono (stdSimplexIsoPosetNerve.{u} (n + 1)).hom, Category.assoc,
        ← boundaryIso_comm]
      simp only [v, Category.assoc, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective
      change (finBoundary.{u} (n + 1)).ι.app (Opposite.op ⦋0⦌) (SSet.yonedaEquiv w) =
        (stdSimplexIsoPosetNerve.{u} (n + 1)).hom.app (Opposite.op ⦋0⦌)
          (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ j)))
      rw [show SSet.yonedaEquiv w = ⟨mkVert.{u} j, finBdry_vert j⟩ from
        SSet.yonedaEquiv.apply_symm_apply _]
      exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
    have heq := hα v hv
    have happ : SSet.yonedaEquiv (v ≫ α) =
        ((boundaryIsoFinBoundary.{u} (n + 1)).inv ≫ α).app (Opposite.op ⦋0⦌)
          ⟨mkVert.{u} j, finBdry_vert j⟩ := by
      change ((boundaryIsoFinBoundary.{u} (n + 1)).inv ≫ α).app (Opposite.op ⦋0⦌)
        (SSet.yonedaEquiv w) = _
      rw [show SSet.yonedaEquiv w = ⟨mkVert.{u} j, finBdry_vert j⟩ from
        SSet.yonedaEquiv.apply_symm_apply _]
    rw [happ] at heq
    exact Functor.congr_obj heq 0
  have lift_back : ∀ (n : ℕ) (α : (∂Δ[n + 1] : SSet.{u}) ⟶ C0.{u})
      (G : ULift.{u} (Fin (n + 2)) ⥤ FV.{u}),
      (finBoundary.{u} (n + 1)).ι ≫ nerveMap G =
        (boundaryIsoFinBoundary.{u} (n + 1)).inv ≫ α →
      ∃ β : (Δ[n + 1] : SSet.{u}) ⟶ C0.{u}, (∂Δ[n + 1]).ι ≫ β = α := by
    intro n α G hG
    refine ⟨(stdSimplexIsoPosetNerve.{u} (n + 1)).hom ≫ nerveMap G, ?_⟩
    rw [← Category.assoc, ← boundaryIso_comm, Category.assoc, hG, Iso.hom_inv_id_assoc]
  constructor
  · intro n α hα
    rcases n with _ | _ | m
    · set α' := (boundaryIsoFinBoundary.{u} 1).inv ≫ α
      have hz : subVert α' 0 (finBdry_vert 0) = ⟨0⟩ := extract_vert 0 0 α hα
      let G := mkPosetFunctor
        (fun i : Fin 2 => subVert α' i (finBdry_vert i))
        (fun {i j} h =>
          if hij : i = j then eqToHom (congrArg (fun t => subVert α' t (finBdry_vert t)) hij)
          else if hi0 : i = 0 then
            eqToHom ((congrArg (fun t => subVert α' t (finBdry_vert t)) hi0).trans hz) ≫
              (ULift.up 0 : (⟨0⟩ : FV.{u}) ⟶ subVert α' j (finBdry_vert j))
          else absurd (show j < i by fin_cases i <;> fin_cases j <;> simp_all) (not_lt_of_ge h))
        (fun _ => dif_pos rfl)
        (fun {i j k} h1 h2 => by
          by_cases h1' : i = j
          · subst h1'; simp
          · by_cases h2' : j = k
            · subst h2'; simp
            · exfalso
              have : i.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne h1 h1')
              have : j.val < k.val := Fin.lt_def.mp (lt_of_le_of_ne h2 h2')
              have := k.isLt
              omega)
      apply lift_back 0 α G
      refine subcomplex_nerveMap_eq α' G (fun _ _ => rfl) (fun {p q} h he hp hq => ?_)
      by_cases hpq : p = q
      · subst hpq
        dsimp only [G, mkPosetFunctor]
        rw [dif_pos rfl, eqToHom_refl, subEdge_refl α' p he hp]
        exact (eqToHom_sandwich_id rfl rfl rfl rfl).symm
      · exfalso
        obtain ⟨i, hi⟩ := he
        have hlt : p.val < q.val := lt_of_le_of_ne h (Fin.val_ne_of_ne hpq)
        have hp2 : p.val < 2 := p.isLt
        have hq2 : q.val < 2 := q.isLt
        have hi2 : i.val < 2 := i.isLt
        have hp0 : p.val = 0 := by omega
        have hq1 : q.val = 1 := by omega
        by_cases hi0 : i.val = 0
        · exact hi 0 (ULift.ext _ _ (Fin.ext (hp0.trans hi0.symm)))
        · exact hi 1 (ULift.ext _ _ (Fin.ext (hq1.trans (show 1 = i.val by omega))))
    · set α' := (boundaryIsoFinBoundary.{u} 2).inv ≫ α
      have hz : subVert α' 0 (finBdry_vert 0) = ⟨0⟩ := extract_vert 1 0 α hα
      let G := mkPosetFunctor
        (fun i : Fin 3 => subVert α' i (finBdry_vert i))
        (fun {i j} h => subEdge α' h (finBdry_edge h) (finBdry_vert i) (finBdry_vert j))
        (fun i => subEdge_refl α' i (finBdry_edge (le_refl i)) (finBdry_vert i))
        (fun {i j k} h1 h2 => by
          by_cases hij : i = j
          · subst hij
            rw [subEdge_refl, Category.id_comp]
          · by_cases hjk : j = k
            · subst hjk
              rw [subEdge_refl, Category.comp_id]
            · have hi0 : i = 0 := by
                have h1' : i.val < j.val := lt_of_le_of_ne h1 (Fin.val_ne_of_ne hij)
                have h2' : j.val < k.val := lt_of_le_of_ne h2 (Fin.val_ne_of_ne hjk)
                have hk3 : k.val < 3 := k.isLt
                exact Fin.ext (by dsimp; omega)
              subst hi0
              have hf := fv_from_zero_eq
                (eqToHom hz.symm ≫ (subEdge α' h1 (finBdry_edge h1)
                  (finBdry_vert 0) (finBdry_vert j) ≫
                  subEdge α' h2 (finBdry_edge h2) (finBdry_vert j) (finBdry_vert k)))
                (eqToHom hz.symm ≫ subEdge α' (le_trans h1 h2) (finBdry_edge _)
                  (finBdry_vert 0) (finBdry_vert k))
              exact (eqToHom_cancel_l hz hz.symm _).symm.trans
                ((eqToHom hz ≫= hf).trans (eqToHom_cancel_l hz hz.symm _)))
      apply lift_back 1 α G
      exact subcomplex_nerveMap_eq α' G (fun _ _ => rfl)
        (fun _ _ _ _ => rfl)
    · set α' := (boundaryIsoFinBoundary.{u} (m + 3)).inv ≫ α
      let G := mkPosetFunctor
        (fun i : Fin (m + 4) => subVert α' i (finBdry_vert i))
        (fun {i j} h => subEdge α' h (finBdry_edge h) (finBdry_vert i) (finBdry_vert j))
        (fun i => subEdge_refl α' i (finBdry_edge (le_refl i)) (finBdry_vert i))
        (fun {i j k} h1 h2 =>
          subEdge_comp α' h1 h2 (finBdry_tri h1 h2)
            (finBdry_edge h1) (finBdry_edge h2) (finBdry_edge (le_trans h1 h2))
            (finBdry_vert i) (finBdry_vert j) (finBdry_vert k))
      apply lift_back (m + 2) α G
      exact subcomplex_nerveMap_eq α' G (fun _ _ => rfl)
        (fun _ _ _ _ => rfl)
  · intro n α hα
    rcases n with _ | _ | m
    · set α' := (boundaryIsoFinBoundary.{u} 1).inv ≫ α
      have hz : subVert α' (Fin.last 1) (finBdry_vert (Fin.last 1)) = ⟨0⟩ :=
        extract_vert 0 (Fin.last 1) α hα
      let G := mkPosetFunctor
        (fun i : Fin 2 => subVert α' i (finBdry_vert i))
        (fun {i j} h =>
          if hij : i = j then eqToHom (congrArg (fun t => subVert α' t (finBdry_vert t)) hij)
          else (ULift.up 0 : subVert α' i (finBdry_vert i) ⟶ ⟨0⟩) ≫
            eqToHom (show (⟨0⟩ : FV.{u}) = subVert α' j (finBdry_vert j) from by
              have hj1 : j = Fin.last 1 := by
                have : i.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne h hij)
                have := j.isLt
                exact Fin.ext (by dsimp [Fin.last]; omega)
              exact hj1 ▸ hz.symm))
        (fun _ => dif_pos rfl)
        (fun {i j k} h1 h2 => by
          by_cases h1' : i = j
          · subst h1'; simp
          · by_cases h2' : j = k
            · subst h2'; simp
            · exfalso
              have : i.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne h1 h1')
              have : j.val < k.val := Fin.lt_def.mp (lt_of_le_of_ne h2 h2')
              have := k.isLt
              omega)
      apply lift_back 0 α G
      refine subcomplex_nerveMap_eq α' G (fun _ _ => rfl) (fun {p q} h he hp hq => ?_)
      by_cases hpq : p = q
      · subst hpq
        dsimp only [G, mkPosetFunctor]
        rw [dif_pos rfl, eqToHom_refl, subEdge_refl α' p he hp]
        exact (eqToHom_sandwich_id rfl rfl rfl rfl).symm
      · exfalso
        obtain ⟨i, hi⟩ := he
        have hlt : p.val < q.val := lt_of_le_of_ne h (Fin.val_ne_of_ne hpq)
        have hp2 : p.val < 2 := p.isLt
        have hq2 : q.val < 2 := q.isLt
        have hi2 : i.val < 2 := i.isLt
        have hp0 : p.val = 0 := by omega
        have hq1 : q.val = 1 := by omega
        by_cases hi0 : i.val = 0
        · exact hi 0 (ULift.ext _ _ (Fin.ext (hp0.trans hi0.symm)))
        · exact hi 1 (ULift.ext _ _ (Fin.ext (hq1.trans (show 1 = i.val by omega))))
    · set α' := (boundaryIsoFinBoundary.{u} 2).inv ≫ α
      have hz : subVert α' (Fin.last 2) (finBdry_vert (Fin.last 2)) = ⟨0⟩ :=
        extract_vert 1 (Fin.last 2) α hα
      let G := mkPosetFunctor
        (fun i : Fin 3 => subVert α' i (finBdry_vert i))
        (fun {i j} h => subEdge α' h (finBdry_edge h) (finBdry_vert i) (finBdry_vert j))
        (fun i => subEdge_refl α' i (finBdry_edge (le_refl i)) (finBdry_vert i))
        (fun {i j k} h1 h2 => by
          by_cases hij : i = j
          · subst hij
            rw [subEdge_refl, Category.id_comp]
          · by_cases hjk : j = k
            · subst hjk
              rw [subEdge_refl, Category.comp_id]
            · have hk2 : k = Fin.last 2 := by
                have h1' : i.val < j.val := lt_of_le_of_ne h1 (Fin.val_ne_of_ne hij)
                have h2' : j.val < k.val := lt_of_le_of_ne h2 (Fin.val_ne_of_ne hjk)
                have hk3 : k.val < 3 := k.isLt
                exact Fin.ext (by dsimp; omega)
              subst hk2
              have hf := fv_to_zero_eq
                ((subEdge α' h1 (finBdry_edge h1) (finBdry_vert i) (finBdry_vert j) ≫
                  subEdge α' h2 (finBdry_edge h2) (finBdry_vert j) (finBdry_vert 2)) ≫ eqToHom hz)
                (subEdge α' (le_trans h1 h2) (finBdry_edge _)
                  (finBdry_vert i) (finBdry_vert 2) ≫ eqToHom hz)
              have hc : ∀ {x y : FV.{u}} (f : x ⟶ y) (hy : y = ⟨0⟩),
                  (f ≫ eqToHom hy) ≫ eqToHom hy.symm = f := by
                intro x y f hy; cases hy; exact Category.comp_id f
              exact (hc _ hz).symm.trans ((hf =≫ eqToHom hz.symm).trans (hc _ hz)))
      apply lift_back 1 α G
      exact subcomplex_nerveMap_eq α' G (fun _ _ => rfl)
        (fun _ _ _ _ => rfl)
    · set α' := (boundaryIsoFinBoundary.{u} (m + 3)).inv ≫ α
      let G := mkPosetFunctor
        (fun i : Fin (m + 4) => subVert α' i (finBdry_vert i))
        (fun {i j} h => subEdge α' h (finBdry_edge h) (finBdry_vert i) (finBdry_vert j))
        (fun i => subEdge_refl α' i (finBdry_edge (le_refl i)) (finBdry_vert i))
        (fun {i j k} h1 h2 =>
          subEdge_comp α' h1 h2 (finBdry_tri h1 h2)
            (finBdry_edge h1) (finBdry_edge h2) (finBdry_edge (le_trans h1 h2))
            (finBdry_vert i) (finBdry_vert j) (finBdry_vert k))
      apply lift_back (m + 2) α G
      exact subcomplex_nerveMap_eq α' G (fun _ _ => rfl)
        (fun _ _ _ _ => rfl)

lemma dim_eq_zero_of_isZeroObject {x : C0.{u} _⦋0⦌} (hx : IsZeroObject C0.{u} x) :
    (x.obj 0).dim = 0 := by
  by_contra hne
  have hpos : 0 < (x.obj 0).dim := Nat.pos_of_ne_zero hne
  let i0 : Fin (x.obj 0).dim := ⟨0, hpos⟩
  let φ : x.obj 0 ⟶ (⟨1⟩ : FV.{u}) := ULift.up
    { toFun := fun v _ => v i0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Build α' : finBoundary 2 ⟶ C0 with obj = (x.obj 0, ⟨1⟩, ⟨1⟩), 01 = φ, 12 = id, 02 = 0.
  let vObj : Fin 3 → FV.{u} := fun a => if a = 0 then x.obj 0 else ⟨1⟩
  let eMap : ∀ (a b : Fin 3), a ≤ b → (vObj a ⟶ vObj b) := fun a b h =>
    if ha : a = 0 then
      if hb : b = 0 then eqToHom (by rw [ha, hb])
      else if hb1 : b = 1 then
        eqToHom (show vObj a = x.obj 0 by simp [vObj, ha]) ≫ φ ≫
          eqToHom (show (⟨1⟩ : FV.{u}) = vObj b by simp [vObj, hb])
      else
        eqToHom (show vObj a = x.obj 0 by simp [vObj, ha]) ≫
          (ULift.up 0 : x.obj 0 ⟶ ⟨1⟩) ≫
          eqToHom (show (⟨1⟩ : FV.{u}) = vObj b by simp [vObj, hb])
    else
      have hb : b ≠ 0 := by
        intro hb0; rw [hb0] at h
        exact ha (le_antisymm h (Fin.zero_le a))
      eqToHom (show vObj a = vObj b by simp [vObj, ha, hb])
  let α' : (finBoundary.{u} 2 : SSet.{u}) ⟶ C0.{u} :=
    { app := fun m => TypeCat.ofHom fun s =>
        { obj := fun k => vObj (s.1.obj k).down
          map := fun {a b} f =>
            eMap (s.1.obj a).down (s.1.obj b).down (ulift_le (s.1.map f))
          map_id := fun a => by
            change (fun p : Fin 3 => eMap p p (le_refl p) = 𝟙 (vObj p)) (s.1.obj a).down
            generalize (s.1.obj a).down = pa
            fin_cases pa <;> simp [eMap]
          map_comp := fun {a b c} f g => by
            obtain ⟨miss, hmiss⟩ := s.2
            have haux : ∀ (pa pb pc : Fin 3) (h1 : pa ≤ pb) (h2 : pb ≤ pc),
                pa ≠ miss → pb ≠ miss → pc ≠ miss →
                eMap pa pc (le_trans h1 h2) = eMap pa pb h1 ≫ eMap pb pc h2 := by
              intro pa pb pc h1 h2 hna hnb hnc
              have h1v : pa.val ≤ pb.val := h1
              have h2v : pb.val ≤ pc.val := h2
              fin_cases pa <;> fin_cases pb <;> fin_cases pc
              all_goals
                first
                  | exact absurd h1v (by dsimp; omega)
                  | exact absurd h2v (by dsimp; omega)
                  | (simp [eMap]; done)
                  | (exfalso; have := miss.isLt
                     have : miss.val = 0 ∨ miss.val = 1 ∨ miss.val = 2 := by omega
                     rcases this with hm | hm | hm
                     · exact hna (Fin.ext hm).symm
                     · exact hnb (Fin.ext hm).symm
                     · exact hnc (Fin.ext hm).symm)
            exact haux _ _ _ (ulift_le (s.1.map f)) (ulift_le (s.1.map g))
              (fun h => hmiss a (ULift.ext _ _ h))
              (fun h => hmiss b (ULift.ext _ _ h))
              (fun h => hmiss c (ULift.ext _ _ h)) }
      naturality := fun _ _ _ => by ext; rfl }
  let α : (∂Δ[2] : SSet.{u}) ⟶ C0.{u} := (boundaryIsoFinBoundary.{u} 2).hom ≫ α'
  obtain ⟨β, hβ⟩ := hx.1 1 α (fun v hv => by
    have h1 : v ≫ (boundaryIsoFinBoundary.{u} 2).hom =
        SSet.yonedaEquiv.symm (⟨mkVert.{u} (0 : Fin 3),
          finBdry_vert 0⟩ : (finBoundary.{u} 2 : SSet.{u}) _⦋0⦌) := by
      rw [← cancel_mono (finBoundary.{u} 2).ι, Category.assoc, boundaryIso_comm,
        ← Category.assoc, hv]
      apply SSet.yonedaEquiv.injective
      exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
    have h2 : v ≫ α = SSet.yonedaEquiv.symm (⟨mkVert.{u} (0 : Fin 3), finBdry_vert 0⟩ :
        (finBoundary.{u} 2 : SSet.{u}) _⦋0⦌) ≫ α' := by
      dsimp only [α]; rw [← Category.assoc, h1]
    rw [h2]
    let s0 : (finBoundary.{u} 2 : SSet.{u}) _⦋0⦌ := ⟨mkVert.{u} (0 : Fin 3), finBdry_vert 0⟩
    have h3 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm s0 ≫ α') = α'.app (Opposite.op ⦋0⦌) s0 :=
      congrArg (α'.app (Opposite.op ⦋0⦌)) (SSet.yonedaEquiv.apply_symm_apply s0)
    refine h3.trans ?_
    refine composableArrows_ext_fv (fun k => by fin_cases k; rfl) (fun i j _ => ?_)
    fin_cases i; fin_cases j
    change eMap 0 0 (le_refl 0) = eqToHom rfl ≫ x.map (homOfLE (le_refl 0)) ≫ eqToHom rfl
    have hxid : x.map (homOfLE (le_refl (0 : Fin 1))) = 𝟙 (x.obj 0) := x.map_id 0
    rw [hxid, eqToHom_refl, Category.id_comp, Category.comp_id]
    simp only [eMap, ↓reduceDIte, eqToHom_refl]; rfl)
  set T : C0.{u} _⦋2⦌ := SSet.yonedaEquiv β
  have hedge : ∀ (a b : Fin 3) (hab : a ≤ b),
      ∃ (ha : T.obj a = vObj a) (hb : T.obj b = vObj b),
        T.map (homOfLE hab) = eqToHom ha ≫ eMap a b hab ≫ eqToHom hb.symm := by
    intro a b hab
    have hmem : (stdSimplex.objEquiv.symm (pairSimplex hab) : (Δ[2] : SSet.{u}) _⦋1⦌) ∈
        (∂Δ[2]).obj (Opposite.op ⦋1⦌) := by
      rw [stdSimplex_mem_boundary_iff]
      obtain ⟨i, hia, hib⟩ := exists_fin_ne₂ a b
      refine ⟨i, fun k hk => ?_⟩
      fin_cases k
      · exact hia (congrArg ULift.down hk).symm
      · exact hib (congrArg ULift.down hk).symm
    let u : (Δ[1] : SSet.{u}) ⟶ (∂Δ[2] : SSet.{u}) :=
      SSet.yonedaEquiv.symm ⟨stdSimplex.objEquiv.symm (pairSimplex hab), hmem⟩
    have hu : SSet.yonedaEquiv (u ≫ (∂Δ[2]).ι ≫ β) = SSet.yonedaEquiv (u ≫ α) := by
      rw [hβ]
    have hL : SSet.yonedaEquiv (u ≫ (∂Δ[2]).ι ≫ β) = C0.{u}.map (pairSimplex hab).op T := by
      change ((∂Δ[2]).ι ≫ β).app (Opposite.op ⦋1⦌) (SSet.yonedaEquiv u) = _
      rw [show SSet.yonedaEquiv u = ⟨stdSimplex.objEquiv.symm (pairSimplex hab), hmem⟩ from
        SSet.yonedaEquiv.apply_symm_apply _]
      change β.app (Opposite.op ⦋1⦌) (stdSimplex.objEquiv.symm (pairSimplex hab)) = _
      have hnat := NatTrans.naturality_apply β (pairSimplex hab).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
      have harg : (Δ[2] : SSet.{u}).map (pairSimplex hab).op (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) =
          stdSimplex.objEquiv.symm (pairSimplex hab) :=
        stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
      rw [← harg]; exact hnat
    rw [hL] at hu
    refine ⟨Functor.congr_obj hu 0, Functor.congr_obj hu 1, ?_⟩
    exact Functor.congr_hom hu (homOfLE (Fin.zero_le (1 : Fin 2)))
  obtain ⟨h0, h1, he01⟩ := hedge 0 1 (by omega)
  obtain ⟨h1', h2, he12⟩ := hedge 1 2 (by omega)
  obtain ⟨h0', h2', he02⟩ := hedge 0 2 (by omega)
  have hcomp : T.map (homOfLE (show (0 : Fin 3) ≤ 1 by omega)) ≫
      T.map (homOfLE (show (1 : Fin 3) ≤ 2 by omega)) =
      T.map (homOfLE (show (0 : Fin 3) ≤ 2 by omega)) := by
    rw [← T.map_comp]
    rfl
  have hφ : φ = ULift.up 0 := by
    have he01' : T.map (homOfLE (show (0 : Fin 3) ≤ 1 by omega)) =
        eqToHom h0 ≫ φ ≫ eqToHom h1.symm := he01
    have he12' : T.map (homOfLE (show (1 : Fin 3) ≤ 2 by omega)) =
        eqToHom h1' ≫ 𝟙 (⟨1⟩ : FV.{u}) ≫ eqToHom h2.symm := he12
    have he02' : T.map (homOfLE (show (0 : Fin 3) ≤ 2 by omega)) =
        eqToHom h0' ≫ (ULift.up 0 : x.obj 0 ⟶ ⟨1⟩) ≫ eqToHom h2'.symm := he02
    have hc1 : (eqToHom h0 ≫ φ ≫ eqToHom h1.symm) ≫
        (eqToHom h1' ≫ 𝟙 (⟨1⟩ : FV.{u}) ≫ eqToHom h2.symm) =
        eqToHom h0' ≫ (ULift.up 0 : x.obj 0 ⟶ ⟨1⟩) ≫ eqToHom h2'.symm := by
      rw [← he01', ← he12', ← he02']; exact hcomp
    have hc2 := eqToHom h0.symm ≫= hc1 =≫ eqToHom h2
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] at hc2
    exact hc2
  have hval : φ.down (fun j => if j = i0 then (1 : ZMod 2) else 0) 0 = 0 := by
    rw [hφ]
    rfl
  have hone : φ.down (fun j => if j = i0 then (1 : ZMod 2) else 0) 0 = 1 := by
    change (if i0 = i0 then (1 : ZMod 2) else 0) = 1; exact if_pos rfl
  exact one_ne_zero (hone.symm.trans hval)

/-! ### 5. Homotopy pushouts and pullbacks in `N(FV)` vs linear pushouts and pullbacks -/

/-- Categorical pushout condition for a commutative square in `FV`. -/
structure IsFVPushout {a b c d : FV.{u}}
    (g : a ⟶ b) (w : a ⟶ c) (ib : b ⟶ d) (ic : c ⟶ d) : Prop where
  comm : g ≫ ib = w ≫ ic
  desc : ∀ {t : FV.{u}} (jb : b ⟶ t) (jc : c ⟶ t), g ≫ jb = w ≫ jc →
    ∃ h : d ⟶ t, ib ≫ h = jb ∧ ic ≫ h = jc
  uniq : ∀ {t : FV.{u}} {h1 h2 : d ⟶ t},
    ib ≫ h1 = ib ≫ h2 → ic ≫ h1 = ic ≫ h2 → h1 = h2

/-- Categorical pullback condition for a commutative square in `FV`. -/
structure IsFVPullback {a b c d : FV.{u}}
    (g : a ⟶ b) (w : a ⟶ c) (ib : b ⟶ d) (ic : c ⟶ d) : Prop where
  comm : g ≫ ib = w ≫ ic
  lift : ∀ {t : FV.{u}} (kg : t ⟶ b) (kw : t ⟶ c), kg ≫ ib = kw ≫ ic →
    ∃ h : t ⟶ a, h ≫ g = kg ∧ h ≫ w = kw
  uniq : ∀ {t : FV.{u}} {h1 h2 : t ⟶ a},
    h1 ≫ g = h2 ≫ g → h1 ≫ w = h2 ≫ w → h1 = h2

/-- Build a square morphism `squareSSet ⟶ C0` from a commutative square in `FV`. -/
def mkSquareFunctor {a b c d : FV.{u}}
    (g : a ⟶ b) (w : a ⟶ c) (ib : b ⟶ d) (ic : c ⟶ d) (hcomm : g ≫ ib = w ≫ ic) :
    ULift.{u} SquarePoset ⥤ FV.{u} :=
  (mkPosetFunctor
    (fun p : SquarePoset =>
      match p with
      | (0, 0) => a
      | (0, 1) => b
      | (1, 0) => c
      | (1, 1) => d)
    (fun {p q} h =>
      match p, q, h with
      | (0, 0), (0, 0), _ => 𝟙 a
      | (0, 0), (0, 1), _ => g
      | (0, 0), (1, 0), _ => w
      | (0, 0), (1, 1), _ => g ≫ ib
      | (0, 1), (0, 1), _ => 𝟙 b
      | (0, 1), (1, 1), _ => ib
      | (1, 0), (1, 0), _ => 𝟙 c
      | (1, 0), (1, 1), _ => ic
      | (1, 1), (1, 1), _ => 𝟙 d
      | (0, 1), (0, 0), h => absurd h.2 (Nat.not_succ_le_zero 0)
      | (0, 1), (1, 0), h => absurd h.2 (Nat.not_succ_le_zero 0)
      | (1, 0), (0, 0), h => absurd h.1 (Nat.not_succ_le_zero 0)
      | (1, 0), (0, 1), h => absurd h.1 (Nat.not_succ_le_zero 0)
      | (1, 1), (0, 0), h => absurd h.1 (Nat.not_succ_le_zero 0)
      | (1, 1), (0, 1), h => absurd h.1 (Nat.not_succ_le_zero 0)
      | (1, 1), (1, 0), h => absurd h.2 (Nat.not_succ_le_zero 0))
    (fun p => by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)
    (fun {p q r} h1 h2 => by
      rcases p with ⟨i1, j1⟩; rcases q with ⟨i2, j2⟩; rcases r with ⟨i3, j3⟩
      fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
        fin_cases i3 <;> fin_cases j3 <;>
        (first
          | exact absurd h1.1 (Nat.not_succ_le_zero 0)
          | exact absurd h1.2 (Nat.not_succ_le_zero 0)
          | exact absurd h2.1 (Nat.not_succ_le_zero 0)
          | exact absurd h2.2 (Nat.not_succ_le_zero 0)
          | simp [hcomm])))

/-- Build a square `squareSSet ⟶ C0` from a commuting square in `FV`. -/
def mkSquare {a b c d : FV.{u}}
    (g : a ⟶ b) (w : a ⟶ c) (ib : b ⟶ d) (ic : c ⟶ d) (hcomm : g ≫ ib = w ≫ ic) :
    squareSSet.{u} ⟶ C0.{u} :=
  nerveMap (mkSquareFunctor g w ib ic hcomm)

lemma spanJoinBdry_vert {n : ℕ} (q : SpanPoset ⊕ₗ Fin (n + 2)) :
    mkVert.{u} q ∈ (spanJoinBoundary.{u} (n + 1)).obj (Opposite.op ⦋0⦌) := by
  cases hq : ofLex q with
  | inl _ =>
    refine ⟨0, fun _ hk => ?_⟩
    have h1 : ofLex q = Sum.inr 0 := congrArg (fun z => ofLex z.down) hk
    exact nomatch (hq.symm.trans h1)
  | inr a =>
    obtain ⟨i, hi⟩ := exists_fin_ne₁ a
    refine ⟨i, fun _ hk => ?_⟩
    have h1 : ofLex q = Sum.inr i := congrArg (fun z => ofLex z.down) hk
    exact hi (Sum.inr.inj (hq.symm.trans h1)).symm

lemma spanJoinBdry_edge_ge2 {n : ℕ} {p q : SpanPoset ⊕ₗ Fin (n + 3)} (h : p ≤ q) :
    mkEdge.{u} h ∈ (spanJoinBoundary.{u} (n + 2)).obj (Opposite.op ⦋1⦌) := by
  let pick : SpanPoset ⊕ₗ Fin (n + 3) → Fin (n + 3) := fun z =>
    match ofLex z with
    | Sum.inl _ => 0
    | Sum.inr a => a
  obtain ⟨i, hip, hiq⟩ := exists_fin_ne₂ (pick p) (pick q)
  refine ⟨i, fun k hk => ?_⟩
  fin_cases k
  · have h1 : ofLex p = Sum.inr i := congrArg (fun z => ofLex z.down) hk
    exact hip (by simp [pick, h1])
  · have h1 : ofLex q = Sum.inr i := congrArg (fun z => ofLex z.down) hk
    exact hiq (by simp [pick, h1])

lemma spanJoinBdry_edge_inl {n : ℕ} {s : SpanPoset} {q : SpanPoset ⊕ₗ Fin (n + 2)}
    (h : toLex (Sum.inl s) ≤ q) :
    mkEdge.{u} h ∈ (spanJoinBoundary.{u} (n + 1)).obj (Opposite.op ⦋1⦌) := by
  cases hq : ofLex q with
  | inl _ =>
    refine ⟨0, fun k hk => ?_⟩
    fin_cases k
    · have h1 : (Sum.inl s : SpanPoset ⊕ Fin (n + 2)) = Sum.inr 0 :=
        congrArg (fun z => ofLex z.down) hk
      exact nomatch h1
    · have h1 : ofLex q = Sum.inr 0 := congrArg (fun z => ofLex z.down) hk
      exact nomatch (hq.symm.trans h1)
  | inr a =>
    obtain ⟨i, hi⟩ := exists_fin_ne₁ a
    refine ⟨i, fun k hk => ?_⟩
    fin_cases k
    · have h1 : (Sum.inl s : SpanPoset ⊕ Fin (n + 2)) = Sum.inr i :=
        congrArg (fun z => ofLex z.down) hk
      exact nomatch h1
    · have h1 : ofLex q = Sum.inr i := congrArg (fun z => ofLex z.down) hk
      exact hi (Sum.inr.inj (hq.symm.trans h1)).symm

lemma spanJoinBdry_tri_miss {n : ℕ} {p q r : SpanPoset ⊕ₗ Fin (n + 2)}
    (h1 : p ≤ q) (h2 : q ≤ r) (i : Fin (n + 2))
    (hp : p ≠ toLex (Sum.inr i)) (hq : q ≠ toLex (Sum.inr i)) (hr : r ≠ toLex (Sum.inr i)) :
    mkTri.{u} h1 h2 ∈ (spanJoinBoundary.{u} (n + 1)).obj (Opposite.op ⦋2⦌) := by
  refine ⟨i, fun k hk => ?_⟩
  fin_cases k
  · exact hp (congrArg ULift.down hk)
  · exact hq (congrArg ULift.down hk)
  · exact hr (congrArg ULift.down hk)

lemma spanJoinBdry_tri_ge3 {n : ℕ} {p q r : SpanPoset ⊕ₗ Fin (n + 4)}
    (h1 : p ≤ q) (h2 : q ≤ r) :
    mkTri.{u} h1 h2 ∈ (spanJoinBoundary.{u} (n + 3)).obj (Opposite.op ⦋2⦌) := by
  let pick : SpanPoset ⊕ₗ Fin (n + 4) → Fin (n + 4) := fun z =>
    match ofLex z with
    | Sum.inl _ => 0
    | Sum.inr a => a
  obtain ⟨i, hip, hiq, hir⟩ := exists_fin_ne₃ (pick p) (pick q) (pick r)
  refine spanJoinBdry_tri_miss h1 h2 i (fun h => hip ?_) (fun h => hiq ?_) (fun h => hir ?_)
  · subst h; rfl
  · subst h; rfl
  · subst h; rfl

/-- Canonical lift of `squareToSpanJoin (n + 1)` into `spanJoinBoundary (n + 1)`. -/
noncomputable def squareToSpanJoinLift (n : ℕ) :
    squareSSet.{u} ⟶ (spanJoinBoundary.{u} (n + 1) : SSet.{u}) where
  app m := TypeCat.ofHom fun s =>
    ⟨(squareToSpanJoin.{u} (n + 1)).app m s, ⟨1, fun k hk => by
      have h1 : squareToSpanJoinFun (n + 1) (s.obj k).down = toLex (Sum.inr 1) :=
        congrArg ULift.down hk
      simp only [squareToSpanJoinFun] at h1
      split_ifs at h1 with hp
      · exact fin_zero_ne_one n (Sum.inr.inj (congrArg ofLex h1))
      · exact inl_ne_inr_lex h1⟩⟩
  naturality _ _ _ := by ext; rfl

lemma squareToSpanJoinLift_comm (n : ℕ) :
    squareToSpanJoinLift.{u} n ≫ (spanJoinBoundary.{u} (n + 1)).ι =
      squareToSpanJoin.{u} (n + 1) := by
  ext m s
  rfl

lemma isPushoutSquare_of_isFVPushout {a b c d : FV.{u}}
    {g : a ⟶ b} {w : a ⟶ c} {ib : b ⟶ d} {ic : c ⟶ d}
    (hpo : IsFVPushout g w ib ic) :
    IsPushoutSquare C0.{u} (mkSquare g w ib ic hpo.comm) := by
  set σ := mkSquare g w ib ic hpo.comm
  let s00 : SpanPoset := ⟨(0, 0), fun h => Fin.zero_ne_one (congrArg Prod.fst h)⟩
  let s01 : SpanPoset := ⟨(0, 1), fun h => Fin.zero_ne_one (congrArg Prod.fst h)⟩
  let s10 : SpanPoset := ⟨(1, 0), fun h => Fin.zero_ne_one (congrArg Prod.snd h)⟩
  have hs01 : s00 ≤ s01 := ⟨le_rfl, Fin.zero_le _⟩
  have hs10 : s00 ≤ s10 := ⟨Fin.zero_le _, le_rfl⟩
  intro n α hα
  have hσ : squareToSpanJoinLift.{u} n ≫ α = σ := hα _ (squareToSpanJoinLift_comm n)
  -- Identify vertices and edges of α on the 0-cocone with those of σ.
  have hv_eq : ∀ p : SquarePoset,
      subVert α (squareToSpanJoinOrderHom (n + 1) p) (spanJoinBdry_vert _) =
        (evalVertex σ p).obj 0 := by
    intro p
    exact Functor.congr_obj (ConcreteCategory.congr_hom
      (NatTrans.congr_app hσ (Opposite.op ⦋0⦌)) (mkVert.{u} p)) 0
  have he_eq : ∀ {p q : SquarePoset} (h : p ≤ q)
      (he : mkEdge.{u} ((squareToSpanJoinOrderHom (n + 1)).monotone h) ∈
        (spanJoinBoundary.{u} (n + 1)).obj (Opposite.op ⦋1⦌)),
      subEdge α ((squareToSpanJoinOrderHom (n + 1)).monotone h) he
        (spanJoinBdry_vert _) (spanJoinBdry_vert _) =
        eqToHom (hv_eq p) ≫ (evalEdge σ h).hom ≫ eqToHom (hv_eq q).symm := by
    intro p q h he
    simp only [subEdge, ComposableArrows.hom]
    change eqToHom _ ≫ (α.app (Opposite.op ⦋1⦌) _).map (homOfLE (Fin.zero_le 1)) ≫ eqToHom _ =
      eqToHom _ ≫ (σ.app (Opposite.op ⦋1⦌) (mkEdge.{u} h)).map (homOfLE (Fin.zero_le 1)) ≫
        eqToHom _
    have hsub : (squareToSpanJoinLift.{u} n).app (Opposite.op ⦋1⦌) (mkEdge.{u} h) =
        ⟨mkEdge.{u} ((squareToSpanJoinOrderHom (n + 1)).monotone h), he⟩ :=
      Subtype.ext (CategoryTheory.Functor.ext (fun t => by fin_cases t <;> rfl)
        (fun _ _ _ => Subsingleton.elim _ _))
    have h2 : ((squareToSpanJoinLift.{u} n ≫ α).app (Opposite.op ⦋1⦌) (mkEdge.{u} h)) =
        α.app (Opposite.op ⦋1⦌) ⟨mkEdge.{u} _, he⟩ := by
      change α.app (Opposite.op ⦋1⦌) ((squareToSpanJoinLift.{u} n).app _ _) = _
      rw [hsub]
    have h3 := Functor.congr_hom (h2.symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (Opposite.op ⦋1⦌))
        (mkEdge.{u} h)))
      (homOfLE (Fin.zero_le (1 : Fin 2)))
    rw [h3]
    simp
  have hva : subVert α (toLex (Sum.inl s00)) (spanJoinBdry_vert _) = a := hv_eq (0, 0)
  have hvb : subVert α (toLex (Sum.inl s01)) (spanJoinBdry_vert _) = b := hv_eq (0, 1)
  have hvc : subVert α (toLex (Sum.inl s10)) (spanJoinBdry_vert _) = c := hv_eq (1, 0)
  have hvd : subVert α (toLex (Sum.inr 0)) (spanJoinBdry_vert _) = d := hv_eq (1, 1)
  have heg : subEdge α (Sum.Lex.inl hs01) (spanJoinBdry_edge_inl _)
      (spanJoinBdry_vert _) (spanJoinBdry_vert _) =
      eqToHom hva ≫ g ≫ eqToHom hvb.symm :=
    he_eq (p := (0, 0)) (q := (0, 1)) ⟨le_rfl, Fin.zero_le _⟩ _
  have hew : subEdge α (Sum.Lex.inl hs10) (spanJoinBdry_edge_inl _)
      (spanJoinBdry_vert _) (spanJoinBdry_vert _) =
      eqToHom hva ≫ w ≫ eqToHom hvc.symm :=
    he_eq (p := (0, 0)) (q := (1, 0)) ⟨Fin.zero_le _, le_rfl⟩ _
  have heib : subEdge α (Sum.Lex.sep s01 0) (spanJoinBdry_edge_inl _)
      (spanJoinBdry_vert _) (spanJoinBdry_vert _) =
      eqToHom hvb ≫ ib ≫ eqToHom hvd.symm :=
    he_eq (p := (0, 1)) (q := (1, 1)) ⟨Fin.zero_le _, le_rfl⟩ _
  have heic : subEdge α (Sum.Lex.sep s10 0) (spanJoinBdry_edge_inl _)
      (spanJoinBdry_vert _) (spanJoinBdry_vert _) =
      eqToHom hvc ≫ ic ≫ eqToHom hvd.symm :=
    he_eq (p := (1, 0)) (q := (1, 1)) ⟨le_rfl, Fin.zero_le _⟩ _
  match n with
  | 0 =>
    let d' := subVert α (toLex (Sum.inr 1)) (spanJoinBdry_vert _)
    let jb0 := subEdge α (Sum.Lex.sep s01 1) (spanJoinBdry_edge_inl _)
      (spanJoinBdry_vert _) (spanJoinBdry_vert _)
    let jc0 := subEdge α (Sum.Lex.sep s10 1) (spanJoinBdry_edge_inl _)
      (spanJoinBdry_vert _) (spanJoinBdry_vert _)
    let ja0 := subEdge α (Sum.Lex.sep s00 1) (spanJoinBdry_edge_inl _)
      (spanJoinBdry_vert _) (spanJoinBdry_vert _)
    have htb : subEdge α (Sum.Lex.inl hs01) (spanJoinBdry_edge_inl _) _ _ ≫ jb0 = ja0 :=
      subEdge_comp α (Sum.Lex.inl hs01) (Sum.Lex.sep s01 1)
        (spanJoinBdry_tri_miss _ _ 0 (fun h_ => nomatch congrArg ofLex h_)
          (fun h_ => nomatch congrArg ofLex h_) (fun h_ => nomatch congrArg ofLex h_)) _ _ _ _ _ _
    have htc : subEdge α (Sum.Lex.inl hs10) (spanJoinBdry_edge_inl _) _ _ ≫ jc0 = ja0 :=
      subEdge_comp α (Sum.Lex.inl hs10) (Sum.Lex.sep s10 1)
        (spanJoinBdry_tri_miss _ _ 0 (fun h_ => nomatch congrArg ofLex h_)
          (fun h_ => nomatch congrArg ofLex h_) (fun h_ => nomatch congrArg ofLex h_)) _ _ _ _ _ _
    have hcocone : g ≫ (eqToHom hvb.symm ≫ jb0) = w ≫ (eqToHom hvc.symm ≫ jc0) := by
      have h1 := htb.trans htc.symm
      rw [heg, hew] at h1
      have h2 := eqToHom hva.symm ≫= h1
      exact ((eqToHom_conj_cancel hva g hvb.symm jb0).symm.trans h2).trans
        (eqToHom_conj_cancel hva w hvc.symm jc0)
    obtain ⟨hdesc, hdb, hdc⟩ := hpo.desc (eqToHom hvb.symm ≫ jb0) (eqToHom hvc.symm ≫ jc0) hcocone
    let h01 : subVert α (toLex (Sum.inr 0)) (spanJoinBdry_vert _) ⟶ d' :=
      eqToHom hvd ≫ hdesc
    have hcomp_b : subEdge α (Sum.Lex.sep s01 0) (spanJoinBdry_edge_inl _) _ _ ≫ h01 = jb0 := by
      rw [heib]; exact eqToHom_mid_cancel hvb ib hvd.symm hdesc jb0 hdb
    have hcomp_c : subEdge α (Sum.Lex.sep s10 0) (spanJoinBdry_edge_inl _) _ _ ≫ h01 = jc0 := by
      rw [heic]; exact eqToHom_mid_cancel hvc ic hvd.symm hdesc jc0 hdc
    have hcomp_a : subEdge α (Sum.Lex.sep s00 0) (spanJoinBdry_edge_inl _) _ _ ≫ h01 = ja0 := by
      have hta0 : subEdge α (Sum.Lex.inl hs01) (spanJoinBdry_edge_inl _)
            (spanJoinBdry_vert _) (spanJoinBdry_vert _) ≫
          subEdge α (Sum.Lex.sep s01 0) (spanJoinBdry_edge_inl _)
            (spanJoinBdry_vert _) (spanJoinBdry_vert _) =
          subEdge α (Sum.Lex.sep s00 0) (spanJoinBdry_edge_inl _)
            (spanJoinBdry_vert _) (spanJoinBdry_vert _) :=
        subEdge_comp α (Sum.Lex.inl hs01) (Sum.Lex.sep s01 0)
          (spanJoinBdry_tri_miss _ _ 1 (fun h_ => nomatch congrArg ofLex h_)
            (fun h_ => nomatch congrArg ofLex h_) (fun h_ => nomatch congrArg ofLex h_))
          (spanJoinBdry_edge_inl _) (spanJoinBdry_edge_inl _) (spanJoinBdry_edge_inl _)
          (spanJoinBdry_vert _) (spanJoinBdry_vert _) (spanJoinBdry_vert _)
      exact ((congrArg (· ≫ h01) hta0.symm).trans (Category.assoc _ _ _)).trans
        ((congrArg (_ ≫ ·) hcomp_b).trans htb)
    let eFn : ∀ (p q : SpanPoset ⊕ₗ Fin 2) (h : p ≤ q),
        subVert α p (spanJoinBdry_vert p) ⟶ subVert α q (spanJoinBdry_vert q) :=
      fun p q h =>
        if hne : ¬(p = toLex (Sum.inr 0) ∧ q = toLex (Sum.inr 1)) then
          subEdge α h (by
            by_cases hp0 : p = toLex (Sum.inr 0)
            · have hq1 : q ≠ toLex (Sum.inr 1) := fun hq => hne ⟨hp0, hq⟩
              refine ⟨1, fun k hk => ?_⟩
              fin_cases k
              · exact nomatch congrArg ofLex (hp0.symm.trans (congrArg ULift.down hk))
              · exact hq1 (congrArg ULift.down hk)
            · by_cases hq0 : q = toLex (Sum.inr 0)
              · refine ⟨1, fun k hk => ?_⟩
                fin_cases k
                · have hp1 : p ≠ toLex (Sum.inr 1) := by
                    intro hp1; rw [hp1, hq0] at h
                    exact absurd (Sum.Lex.inr_le_inr_iff.mp h) (Nat.not_succ_le_zero 0)
                  exact hp1 (congrArg ULift.down hk)
                · exact nomatch congrArg ofLex (hq0.symm.trans (congrArg ULift.down hk))
              · refine ⟨0, fun k hk => ?_⟩
                fin_cases k
                · exact hp0 (congrArg ULift.down hk)
                · exact hq0 (congrArg ULift.down hk))
            (spanJoinBdry_vert p) (spanJoinBdry_vert q)
        else
          have hp0 : p = toLex (Sum.inr 0) := (Classical.not_not.mp hne).1
          have hq1 : q = toLex (Sum.inr 1) := (Classical.not_not.mp hne).2
          eqToHom (congrArg (fun z => subVert α z (spanJoinBdry_vert z)) hp0) ≫ h01 ≫
            eqToHom (congrArg (fun z => subVert α z (spanJoinBdry_vert z)) hq1).symm
    let G := mkPosetFunctor
      (fun p => subVert α p (spanJoinBdry_vert p))
      (fun {p q} h => eFn p q h)
      (fun p => by
        have hne : ¬(p = toLex (Sum.inr 0) ∧ p = toLex (Sum.inr 1)) := by
          rintro ⟨h1, h2⟩; exact nomatch congrArg ofLex (h1.symm.trans h2)
        simp only [eFn, dif_pos hne]
        exact subEdge_refl α p _ _)
      (fun {p q r} h1 h2 => by
        by_cases hpq : p = q
        · subst hpq
          have hne : ¬(p = toLex (Sum.inr 0) ∧ p = toLex (Sum.inr 1)) := by
            rintro ⟨ha, hb⟩; exact nomatch congrArg ofLex (ha.symm.trans hb)
          change eFn p p h1 ≫ eFn p r h2 = eFn p r h2
          simp only [eFn, dif_pos hne, subEdge_refl, Category.id_comp]
        · by_cases hqr : q = r
          · subst hqr
            have hne : ¬(q = toLex (Sum.inr 0) ∧ q = toLex (Sum.inr 1)) := by
              rintro ⟨ha, hb⟩; exact nomatch congrArg ofLex (ha.symm.trans hb)
            change eFn p q h1 ≫ eFn q q h2 = eFn p q h1
            simp only [eFn, dif_pos hne, subEdge_refl, Category.comp_id]
          · -- Now p < q < r in SpanPoset ⊕ₗ Fin 2
            by_cases hq0 : q = toLex (Sum.inr 0)
            · subst hq0
              have hr1 : r = toLex (Sum.inr 1) := by
                cases hr : ofLex r with
                | inl s =>
                  have h' : toLex (Sum.inr (0 : Fin 2)) ≤ toLex (Sum.inl s) :=
                    (congrArg toLex hr) ▸ h2
                  exact absurd h' (by simp)
                | inr j =>
                  fin_cases j
                  · exact absurd (congrArg toLex hr).symm hqr
                  · exact congrArg toLex hr
              subst hr1
              cases hp : ofLex p with
              | inr j =>
                fin_cases j
                · exact absurd (congrArg toLex hp) hpq
                · have h' : (toLex (Sum.inr (1 : Fin 2)) : SpanPoset ⊕ₗ Fin 2) ≤
                      toLex (Sum.inr 0) := by
                    have hp1 : p = toLex (Sum.inr 1) := congrArg toLex hp
                    rwa [hp1] at h1
                  exact absurd (Sum.Lex.inr_le_inr_iff.mp h') (Nat.not_succ_le_zero 0)
              | inl s =>
                have hps : p = toLex (Sum.inl s) := congrArg toLex hp
                subst hps
                have hne1 : ¬((toLex (Sum.inl s) : SpanPoset ⊕ₗ Fin 2) = toLex (Sum.inr 0) ∧
                    (toLex (Sum.inr 0) : SpanPoset ⊕ₗ Fin 2) = toLex (Sum.inr 1)) :=
                  fun h => nomatch congrArg ofLex h.1
                have hne2 : ¬¬((toLex (Sum.inr 0) : SpanPoset ⊕ₗ Fin 2) = toLex (Sum.inr 0) ∧
                    (toLex (Sum.inr 1) : SpanPoset ⊕ₗ Fin 2) = toLex (Sum.inr 1)) :=
                  fun h => h ⟨rfl, rfl⟩
                have hne3 : ¬((toLex (Sum.inl s) : SpanPoset ⊕ₗ Fin 2) = toLex (Sum.inr 0) ∧
                    (toLex (Sum.inr 1) : SpanPoset ⊕ₗ Fin 2) = toLex (Sum.inr 1)) :=
                  fun h => nomatch congrArg ofLex h.1
                simp only [eFn, dif_pos hne1, dif_neg hne2, dif_pos hne3, eqToHom_refl,
                  Category.id_comp, Category.comp_id]
                rcases s with ⟨⟨i, j⟩, hs⟩
                fin_cases i <;> fin_cases j
                · exact hcomp_a
                · exact hcomp_b
                · exact hcomp_c
                · exact absurd rfl hs
            · -- q ≠ inr 0, and p < q < r implies p ≠ inr 0 and r ≠ inr 0
              have hp0 : p ≠ toLex (Sum.inr 0) := by
                intro hp0; subst hp0
                cases hq : ofLex q with
                | inl s =>
                  have h' : toLex (Sum.inr (0 : Fin 2)) ≤ toLex (Sum.inl s) := by
                    rwa [show q = toLex (Sum.inl s) from congrArg toLex hq] at h1
                  exact absurd h' (by simp)
                | inr j =>
                  fin_cases j
                  · exact hq0 (congrArg toLex hq)
                  · cases hr : ofLex r with
                    | inl s =>
                      have h' : toLex (Sum.inr (1 : Fin 2)) ≤ toLex (Sum.inl s) := by
                        rwa [show q = toLex (Sum.inr 1) from congrArg toLex hq,
                          show r = toLex (Sum.inl s) from congrArg toLex hr] at h2
                      exact absurd h' (by simp)
                    | inr l =>
                      fin_cases l
                      · have h' : (toLex (Sum.inr (1 : Fin 2)) : SpanPoset ⊕ₗ Fin 2) ≤
                            toLex (Sum.inr 0) := by
                          rwa [show q = toLex (Sum.inr 1) from congrArg toLex hq,
                            show r = toLex (Sum.inr 0) from congrArg toLex hr] at h2
                        exact absurd (Sum.Lex.inr_le_inr_iff.mp h') (Nat.not_succ_le_zero 0)
                      · exact hqr ((congrArg toLex hq).trans (congrArg toLex hr).symm)
              have hne1 : ¬(p = toLex (Sum.inr 0) ∧ q = toLex (Sum.inr 1)) := fun h => hp0 h.1
              have hne2 : ¬(q = toLex (Sum.inr 0) ∧ r = toLex (Sum.inr 1)) := fun h => hq0 h.1
              have hne3 : ¬(p = toLex (Sum.inr 0) ∧ r = toLex (Sum.inr 1)) := fun h => hp0 h.1
              simp only [eFn, dif_pos hne1, dif_pos hne2, dif_pos hne3]
              by_cases hr0 : r = toLex (Sum.inr 0)
              · subst hr0
                have hq1 : q ≠ toLex (Sum.inr 1) := by
                  intro hq1; rw [hq1] at h2
                  exact absurd (Sum.Lex.inr_le_inr_iff.mp h2) (Nat.not_succ_le_zero 0)
                have hp1 : p ≠ toLex (Sum.inr 1) := by
                  intro hp1; rw [hp1] at h1
                  exact absurd (Sum.Lex.inr_le_inr_iff.mp (le_trans h1 h2))
                    (Nat.not_succ_le_zero 0)
                exact subEdge_comp α h1 h2
                  (spanJoinBdry_tri_miss h1 h2 1 hp1 hq1
                    (fun h_ => nomatch congrArg ofLex h_)) _ _ _ _ _ _
              · exact subEdge_comp α h1 h2
                  (spanJoinBdry_tri_miss h1 h2 0 hp0 hq0 hr0) _ _ _ _ _ _)
    refine ⟨nerveMap G, subcomplex_nerveMap_eq α G (fun _ _ => rfl) (fun {p q} h he hp hq => ?_)⟩
    have hne : ¬(p = toLex (Sum.inr 0) ∧ q = toLex (Sum.inr 1)) := by
      rintro ⟨hp0, hq1⟩
      obtain ⟨i, hi⟩ := he
      fin_cases i
      · exact hi 0 (congrArg ULift.up hp0)
      · exact hi 1 (congrArg ULift.up hq1)
    have he1 : G.map (homOfLE h) = subEdge α h he hp hq := dif_pos hne
    exact he1.trans ((Category.comp_id (subEdge α h he hp hq)).symm.trans
      (Category.id_comp (subEdge α h he hp hq ≫ 𝟙 _)).symm)
  | 1 =>
    let G := mkPosetFunctor
      (fun p : SpanPoset ⊕ₗ Fin 3 => subVert α p (spanJoinBdry_vert p))
      (fun {p q} h => subEdge α h (spanJoinBdry_edge_ge2 h)
        (spanJoinBdry_vert p) (spanJoinBdry_vert q))
      (fun p => subEdge_refl α p _ _)
      (fun {p q r} h1 h2 => by
        by_cases hmiss : ∃ i : Fin 3,
            p ≠ toLex (Sum.inr i) ∧ q ≠ toLex (Sum.inr i) ∧ r ≠ toLex (Sum.inr i)
        · obtain ⟨i, hip, hiq, hir⟩ := hmiss
          exact subEdge_comp α h1 h2 (spanJoinBdry_tri_miss h1 h2 i hip hiq hir) _ _ _ _ _ _
        · push Not at hmiss
          -- Since {p, q, r} hits all three inr vertices and p ≤ q ≤ r, they are 0, 1, 2.
          have hmem : ∀ i : Fin 3,
              p = toLex (Sum.inr i) ∨ q = toLex (Sum.inr i) ∨ r = toLex (Sum.inr i) := by
            intro i
            by_contra hc
            push Not at hc
            exact hc.2.2 (hmiss i hc.1 hc.2.1)
          have hp0 : p = toLex (Sum.inr 0) := by
            rcases hmem 0 with h | h | h
            · exact h
            · rcases hmem 1 with h1' | h1' | h1'
              · rw [h1', h] at h1; exact absurd (Sum.Lex.inr_le_inr_iff.mp h1) (by omega)
              · exact nomatch congrArg ofLex (h.symm.trans h1')
              · rcases hmem 2 with h2' | h2' | h2'
                · rw [h2', h] at h1; exact absurd (Sum.Lex.inr_le_inr_iff.mp h1) (by omega)
                · exact nomatch congrArg ofLex (h.symm.trans h2')
                · exact nomatch congrArg ofLex (h1'.symm.trans h2')
            · rcases hmem 1 with h1' | h1' | h1'
              · have h12 : p ≤ r := le_trans h1 h2
                rw [h1', h] at h12
                exact absurd (Sum.Lex.inr_le_inr_iff.mp h12) (by omega)
              · rw [h1', h] at h2; exact absurd (Sum.Lex.inr_le_inr_iff.mp h2) (by omega)
              · exact nomatch congrArg ofLex (h.symm.trans h1')
          subst hp0
          have hq1 : q = toLex (Sum.inr 1) := by
            rcases hmem 1 with h | h | h
            · exact nomatch congrArg ofLex h
            · exact h
            · rcases hmem 2 with h2' | h2' | h2'
              · exact nomatch congrArg ofLex h2'
              · rw [h2', h] at h2; exact absurd (Sum.Lex.inr_le_inr_iff.mp h2) (by omega)
              · exact nomatch congrArg ofLex (h.symm.trans h2')
          subst hq1
          have hr2 : r = toLex (Sum.inr 2) := by
            rcases hmem 2 with h | h | h
            · exact nomatch congrArg ofLex h
            · exact nomatch congrArg ofLex h
            · exact h
          subst hr2
          set u01 := subEdge α h1 (spanJoinBdry_edge_ge2 h1) _ _
          set u12 := subEdge α h2 (spanJoinBdry_edge_ge2 h2) _ _
          set u02 := subEdge α (le_trans h1 h2) (spanJoinBdry_edge_ge2 _) _ _
          have check_inl : ∀ s : SpanPoset,
              subEdge α (Sum.Lex.sep s 0) (spanJoinBdry_edge_inl _)
                (spanJoinBdry_vert _) (spanJoinBdry_vert _) ≫ (u01 ≫ u12) =
              subEdge α (Sum.Lex.sep s 0) (spanJoinBdry_edge_inl _)
                (spanJoinBdry_vert _) (spanJoinBdry_vert _) ≫ u02 := by
            intro s
            have ht1 := subEdge_comp α (Sum.Lex.sep s 0) h1
              (spanJoinBdry_tri_miss _ _ 2 (fun h_ => nomatch congrArg ofLex h_)
                (fun h_ => nomatch congrArg ofLex h_) (fun h_ => nomatch congrArg ofLex h_))
              (spanJoinBdry_edge_inl _) (spanJoinBdry_edge_ge2 h1) (spanJoinBdry_edge_inl _)
              (spanJoinBdry_vert _) (spanJoinBdry_vert _) (spanJoinBdry_vert _)
            have ht2 := subEdge_comp α (Sum.Lex.sep s 1) h2
              (spanJoinBdry_tri_miss _ _ 0 (fun h_ => nomatch congrArg ofLex h_)
                (fun h_ => nomatch congrArg ofLex h_) (fun h_ => nomatch congrArg ofLex h_))
              (spanJoinBdry_edge_inl _) (spanJoinBdry_edge_ge2 h2) (spanJoinBdry_edge_inl _)
              (spanJoinBdry_vert _) (spanJoinBdry_vert _) (spanJoinBdry_vert _)
            have ht3 := subEdge_comp α (Sum.Lex.sep s 0) (le_trans h1 h2)
              (spanJoinBdry_tri_miss _ _ 1 (fun h_ => nomatch congrArg ofLex h_)
                (fun h_ => nomatch congrArg ofLex h_) (fun h_ => nomatch congrArg ofLex h_))
              (spanJoinBdry_edge_inl _) (spanJoinBdry_edge_ge2 _) (spanJoinBdry_edge_inl _)
              (spanJoinBdry_vert _) (spanJoinBdry_vert _) (spanJoinBdry_vert _)
            exact (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ u12) ht1).trans (ht2.trans ht3.symm))
          have hb_eq : ib ≫ (eqToHom hvd.symm ≫ (u01 ≫ u12)) =
              ib ≫ (eqToHom hvd.symm ≫ u02) := by
            have hcs := check_inl s01
            rw [heib] at hcs
            exact ((eqToHom_conj_cancel hvb ib hvd.symm (u01 ≫ u12)).symm.trans
              (eqToHom hvb.symm ≫= hcs)).trans (eqToHom_conj_cancel hvb ib hvd.symm u02)
          have hc_eq : ic ≫ (eqToHom hvd.symm ≫ (u01 ≫ u12)) =
              ic ≫ (eqToHom hvd.symm ≫ u02) := by
            have hcs := check_inl s10
            rw [heic] at hcs
            exact ((eqToHom_conj_cancel hvc ic hvd.symm (u01 ≫ u12)).symm.trans
              (eqToHom hvc.symm ≫= hcs)).trans (eqToHom_conj_cancel hvc ic hvd.symm u02)
          have heq := hpo.uniq hb_eq hc_eq
          exact ((eqToHom_cancel_l hvd hvd.symm _).symm.trans (eqToHom hvd ≫= heq)).trans
            (eqToHom_cancel_l hvd hvd.symm _))
    exact ⟨nerveMap G, subcomplex_nerveMap_eq α G (fun _ _ => rfl)
      (fun _ _ _ _ => rfl)⟩
  | m + 2 =>
    let G := mkPosetFunctor
      (fun p : SpanPoset ⊕ₗ Fin (m + 4) => subVert α p (spanJoinBdry_vert p))
      (fun {p q} h => subEdge α h (spanJoinBdry_edge_ge2 h)
        (spanJoinBdry_vert p) (spanJoinBdry_vert q))
      (fun p => subEdge_refl α p _ _)
      (fun {p q r} h1 h2 =>
        subEdge_comp α h1 h2 (spanJoinBdry_tri_ge3 h1 h2) _ _ _ _ _ _)
    exact ⟨nerveMap G, subcomplex_nerveMap_eq α G (fun _ _ => rfl)
      (fun _ _ _ _ => rfl)⟩

/-! ### 5b. Converse for pushouts, and both directions for pullbacks -/

lemma lexRec {α β : Type} {motive : α ⊕ₗ β → Prop}
    (inl : ∀ a : α, motive (toLex (Sum.inl a)))
    (inr : ∀ b : β, motive (toLex (Sum.inr b)))
    (z : α ⊕ₗ β) : motive z :=
  Sum.casesOn (motive := fun s => z = toLex s → motive z) (ofLex z)
    (fun a h => h ▸ inl a) (fun b h => h ▸ inr b) rfl

lemma square_eq_mkSquare (σ : squareSSet.{u} ⟶ C0.{u}) :
    ∃ (a b c d : FV.{u}) (g : a ⟶ b) (w : a ⟶ c) (ib : b ⟶ d) (ic : c ⟶ d)
      (hcomm : g ≫ ib = w ≫ ic),
      σ = mkSquare g w ib ic hcomm ∧
      a = (evalVertex σ (0, 0)).obj 0 ∧
      b = (evalVertex σ (0, 1)).obj 0 ∧
      c = (evalVertex σ (1, 0)).obj 0 ∧
      d = (evalVertex σ (1, 1)).obj 0 ∧
      (Function.Injective (topEdge σ).hom.down ↔ Function.Injective g.down) ∧
      (Function.Injective (bottomEdge σ).hom.down ↔ Function.Injective ic.down) ∧
      (Function.Surjective (rightEdge σ).hom.down ↔ Function.Surjective ib.down) ∧
      (Function.Surjective (leftEdge σ).hom.down ↔ Function.Surjective w.down) := by
  let B : squareSSet.{u}.Subcomplex := ⊤
  let α : (B : SSet.{u}) ⟶ C0.{u} := B.ι ≫ σ
  let a := subVert α (0, 0) trivial
  let b := subVert α (0, 1) trivial
  let c := subVert α (1, 0) trivial
  let d := subVert α (1, 1) trivial
  have h00_01 : ((0, 0) : SquarePoset) ≤ (0, 1) := ⟨le_rfl, Fin.zero_le _⟩
  have h00_10 : ((0, 0) : SquarePoset) ≤ (1, 0) := ⟨Fin.zero_le _, le_rfl⟩
  have h01_11 : ((0, 1) : SquarePoset) ≤ (1, 1) := ⟨Fin.zero_le _, le_rfl⟩
  have h10_11 : ((1, 0) : SquarePoset) ≤ (1, 1) := ⟨le_rfl, Fin.zero_le _⟩
  let g : a ⟶ b := subEdge α h00_01 trivial trivial trivial
  let w : a ⟶ c := subEdge α h00_10 trivial trivial trivial
  let ib : b ⟶ d := subEdge α h01_11 trivial trivial trivial
  let ic : c ⟶ d := subEdge α h10_11 trivial trivial trivial
  have hcomm : g ≫ ib = w ≫ ic :=
    (subEdge_comp α h00_01 h01_11 trivial trivial trivial trivial trivial trivial trivial).trans
      (subEdge_comp α h00_10 h10_11 trivial trivial trivial trivial trivial trivial trivial).symm
  have hσ : σ = mkSquare g w ib ic hcomm := by
    have h1 : B.ι ≫ mkSquare g w ib ic hcomm = α := by
      refine subcomplex_nerveMap_eq α _
        (fun p _ => by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)
        (fun {p q} h _ _ _ => ?_)
      rcases p with ⟨i1, j1⟩; rcases q with ⟨i2, j2⟩
      fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2
      all_goals
        first
          | exact absurd h.1 (Nat.not_succ_le_zero 0)
          | exact absurd h.2 (Nat.not_succ_le_zero 0)
          | exact (subEdge_refl α _ trivial trivial).symm
          | rfl
          | exact (subEdge_comp α h00_01 h01_11 trivial trivial trivial
              trivial trivial trivial trivial)
    refine NatTrans.ext (funext fun m => ?_)
    ext s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1.symm m) ⟨s, trivial⟩
  have inj_iff : ∀ {p q : SquarePoset} (h : p ≤ q),
      Function.Injective (evalEdge σ h).hom.down ↔
        Function.Injective (subEdge α h trivial trivial trivial).down := by
    intro p q h
    constructor <;> intro hh
    · exact (fv_injective_eqToHom _).comp (hh.comp (fv_injective_eqToHom _))
    · intro x y hxy
      have h1 : (eqToHom (subEdge_src α h trivial trivial).symm ≫
          (evalEdge σ h).hom ≫ eqToHom (subEdge_tgt α h trivial trivial)).down
            ((eqToHom (subEdge_src α h trivial trivial)).down x) =
        (eqToHom (subEdge_src α h trivial trivial).symm ≫
          (evalEdge σ h).hom ≫ eqToHom (subEdge_tgt α h trivial trivial)).down
            ((eqToHom (subEdge_src α h trivial trivial)).down y) := by
        have hx0 : ∀ z, (eqToHom (subEdge_src α h trivial trivial).symm).down
            ((eqToHom (subEdge_src α h trivial trivial)).down z) = z := fun z => by
          change (eqToHom (subEdge_src α h trivial trivial) ≫
            eqToHom (subEdge_src α h trivial trivial).symm).down z = z
          simp [fv_id_down]
        dsimp only [fv_comp_apply]
        exact congrArg (eqToHom (subEdge_tgt α h trivial trivial)).down
          ((congrArg (evalEdge σ h).hom.down (hx0 x)).trans
            (hxy.trans (congrArg (evalEdge σ h).hom.down (hx0 y)).symm))
      exact fv_injective_eqToHom (subEdge_src α h trivial trivial) (hh h1)
  have surj_iff : ∀ {p q : SquarePoset} (h : p ≤ q),
      Function.Surjective (evalEdge σ h).hom.down ↔
        Function.Surjective (subEdge α h trivial trivial trivial).down := by
    intro p q h
    constructor <;> intro hh
    · exact (fv_surjective_eqToHom _).comp (hh.comp (fv_surjective_eqToHom _))
    · intro y
      set e1 := (subEdge_src α h trivial trivial).symm
      set e2 := subEdge_tgt α h trivial trivial
      obtain ⟨x, hx⟩ := hh ((eqToHom e2).down y)
      refine ⟨(eqToHom e1).down x, ?_⟩
      apply fv_injective_eqToHom e2
      change (subEdge α h trivial trivial trivial).down x = (eqToHom e2).down y
      exact hx
  exact ⟨a, b, c, d, g, w, ib, ic, hcomm, hσ, rfl, rfl, rfl, rfl,
    inj_iff h00_01, inj_iff h10_11, surj_iff h01_11, surj_iff h00_10⟩

/-- Underlying span object map for `c ← a → b`. -/
def spanVertObj (a b c : FV.{u}) (x : SpanPoset) : FV.{u} :=
  match x with
  | ⟨(0, 0), _⟩ => a
  | ⟨(0, 1), _⟩ => b
  | ⟨(1, 0), _⟩ => c
  | ⟨(1, 1), hx⟩ => absurd rfl hx

/-- Underlying span edge map for `c ← a → b`. -/
def spanEdgeMap {a b c : FV.{u}} (g : a ⟶ b) (w : a ⟶ c) (x y : SpanPoset) (h : x ≤ y) :
    spanVertObj a b c x ⟶ spanVertObj a b c y :=
  match x with
  | ⟨(0, 0), _⟩ =>
    match y with
    | ⟨(0, 0), _⟩ => 𝟙 a
    | ⟨(0, 1), _⟩ => g
    | ⟨(1, 0), _⟩ => w
    | ⟨(1, 1), hy⟩ => absurd rfl hy
  | ⟨(0, 1), _⟩ =>
    match y with
    | ⟨(0, 0), _⟩ => absurd h.2 (Nat.not_succ_le_zero 0)
    | ⟨(0, 1), _⟩ => 𝟙 b
    | ⟨(1, 0), _⟩ => absurd h.2 (Nat.not_succ_le_zero 0)
    | ⟨(1, 1), hy⟩ => absurd rfl hy
  | ⟨(1, 0), _⟩ =>
    match y with
    | ⟨(0, 0), _⟩ => absurd h.1 (Nat.not_succ_le_zero 0)
    | ⟨(0, 1), _⟩ => absurd h.1 (Nat.not_succ_le_zero 0)
    | ⟨(1, 0), _⟩ => 𝟙 c
    | ⟨(1, 1), hy⟩ => absurd rfl hy
  | ⟨(1, 1), hx⟩ => absurd rfl hx

/-- Uniqueness right-factor object map on `Fin 3` for `(d, t, t)`. -/
def uniqRightObj (d t : FV.{u}) (i : Fin 3) : FV.{u} :=
  match i with
  | 0 => d
  | 1 => t
  | 2 => t

/-- Uniqueness right-factor edge map on `Fin 3` with edges `(h1, 𝟙 t, h2)`. -/
def uniqRightMap {d t : FV.{u}} (h1 h2 : d ⟶ t) (i j : Fin 3) (hr : i ≤ j) :
    uniqRightObj d t i ⟶ uniqRightObj d t j :=
  match i, j with
  | 0, 0 => 𝟙 d
  | 0, 1 => h1
  | 0, 2 => h2
  | 1, 0 => absurd (Fin.le_def.mp hr) (Nat.not_succ_le_zero 0)
  | 1, 1 => 𝟙 t
  | 1, 2 => 𝟙 t
  | 2, 0 => absurd (Fin.le_def.mp hr) (Nat.not_succ_le_zero 1)
  | 2, 1 => absurd (Fin.le_def.mp hr) (Nat.not_succ_le_self 1)
  | 2, 2 => 𝟙 t

/-- Uniqueness cocone edge map on `SpanPoset × Fin 3`. -/
def uniqCoconeMap {a b c d t : FV.{u}} (g : a ⟶ b) (ib : b ⟶ d) (ic : c ⟶ d)
    (h1 h2 : d ⟶ t) (x : SpanPoset) (j : Fin 3) :
    spanVertObj a b c x ⟶ uniqRightObj d t j :=
  match x, j with
  | ⟨(0, 0), _⟩, 0 => g ≫ ib
  | ⟨(0, 1), _⟩, 0 => ib
  | ⟨(1, 0), _⟩, 0 => ic
  | ⟨(0, 0), _⟩, 1 => g ≫ ib ≫ h1
  | ⟨(0, 1), _⟩, 1 => ib ≫ h1
  | ⟨(1, 0), _⟩, 1 => ic ≫ h1
  | ⟨(0, 0), _⟩, 2 => g ≫ ib ≫ h2
  | ⟨(0, 1), _⟩, 2 => ib ≫ h2
  | ⟨(1, 0), _⟩, 2 => ic ≫ h2
  | ⟨(1, 1), hx⟩, _ => absurd rfl hx

/-- Object map on `SpanPoset ⊕ₗ Fin 3` for pushout uniqueness in `FV`. -/
def uniqJoinObj (a b c d t : FV.{u}) (z : SpanPoset ⊕ₗ Fin 3) : FV.{u} :=
  match ofLex z with
  | Sum.inl x => spanVertObj a b c x
  | Sum.inr i => uniqRightObj d t i

/-- Morphism map on `SpanPoset ⊕ₗ Fin 3` for pushout uniqueness in `FV`. -/
def uniqJoinMap {a b c d t : FV.{u}} (g : a ⟶ b) (w : a ⟶ c) (ib : b ⟶ d) (ic : c ⟶ d)
    (h1 h2 : d ⟶ t) (z1 z2 : SpanPoset ⊕ₗ Fin 3) (hle : z1 ≤ z2) :
    uniqJoinObj a b c d t z1 ⟶ uniqJoinObj a b c d t z2 :=
  Sum.casesOn (motive := fun s1 => z1 = toLex s1 →
      (uniqJoinObj a b c d t (toLex s1) ⟶ uniqJoinObj a b c d t z2))
    (ofLex z1)
    (fun x hx1 =>
      Sum.casesOn (motive := fun s2 => z2 = toLex s2 →
          (spanVertObj a b c x ⟶ uniqJoinObj a b c d t (toLex s2)))
        (ofLex z2)
        (fun y hx2 => spanEdgeMap g w x y (Sum.Lex.inl_le_inl_iff.mp (by rwa [hx1, hx2] at hle)))
        (fun j _ => uniqCoconeMap g ib ic h1 h2 x j) rfl)
    (fun i hx1 =>
      Sum.casesOn (motive := fun s2 => z2 = toLex s2 →
          (uniqRightObj d t i ⟶ uniqJoinObj a b c d t (toLex s2)))
        (ofLex z2)
        (fun y hx2 => absurd (by rwa [hx1, hx2] at hle :
          toLex (Sum.inr i) ≤ toLex (Sum.inl y)) (by simp))
        (fun j hx2 => uniqRightMap h1 h2 i j
          (Sum.Lex.inr_le_inr_iff.mp (by rwa [hx1, hx2] at hle)))
        rfl) rfl

lemma spanEdgeMap_comp_aux {a b c : FV.{u}} (g : a ⟶ b) (w : a ⟶ c)
    (x y z : SpanPoset) (h1 : x ≤ y) (h2 : y ≤ z) :
    spanEdgeMap g w x z (le_trans h1 h2) = spanEdgeMap g w x y h1 ≫ spanEdgeMap g w y z h2 := by
  by_cases hxy : x = y
  · subst hxy
    have hid : spanEdgeMap g w x x h1 = 𝟙 _ := by
      rcases x with ⟨⟨i, j⟩, hx⟩; fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hx
    rw [hid, Category.id_comp]
  · by_cases hyz : y = z
    · subst hyz
      have hid : spanEdgeMap g w y y h2 = 𝟙 _ := by
        rcases y with ⟨⟨i, j⟩, hy⟩; fin_cases i <;> fin_cases j
        · rfl
        · rfl
        · rfl
        · exact absurd rfl hy
      rw [hid, Category.comp_id]
    · exfalso
      rcases x with ⟨⟨i1, j1⟩, hx⟩; rcases y with ⟨⟨i2, j2⟩, hy⟩; rcases z with ⟨⟨i3, j3⟩, hz⟩
      have hne1 : (i1, j1) ≠ (i2, j2) := fun e => hxy (Subtype.ext e)
      have hne2 : (i2, j2) ≠ (i3, j3) := fun e => hyz (Subtype.ext e)
      have hs1 : i1.val + j1.val < i2.val + j2.val := by
        have : i1.val ≤ i2.val := Fin.le_def.mp h1.1
        have : j1.val ≤ j2.val := Fin.le_def.mp h1.2
        by_contra hc
        exact hne1 (Prod.ext (Fin.ext (show i1.val = i2.val by omega))
          (Fin.ext (show j1.val = j2.val by omega)))
      have hs2 : i2.val + j2.val < i3.val + j3.val := by
        have : i2.val ≤ i3.val := Fin.le_def.mp h2.1
        have : j2.val ≤ j3.val := Fin.le_def.mp h2.2
        by_contra hc
        exact hne2 (Prod.ext (Fin.ext (show i2.val = i3.val by omega))
          (Fin.ext (show j2.val = j3.val by omega)))
      have : i3.val < 2 := i3.isLt; have : j3.val < 2 := j3.isLt
      have hnot11 : ¬(i3.val = 1 ∧ j3.val = 1) := fun ⟨p, q⟩ =>
        hz (Prod.ext (Fin.ext p) (Fin.ext q))
      omega

/-- Right-factor object map on `Fin 2` for pushout existence in `FV`. -/
def descRightObj (d t : FV.{u}) (i : Fin 2) : FV.{u} :=
  match i with
  | 0 => d
  | 1 => t

/-- Right-factor edge map on `Fin 2` (diagonal identities, arbitrary `(0, 1)` dummy). -/
def descRightMap {d t : FV.{u}} (i j : Fin 2) (hr : i ≤ j) :
    descRightObj d t i ⟶ descRightObj d t j :=
  match i, j with
  | 0, 0 => 𝟙 d
  | 0, 1 => ULift.up 0
  | 1, 0 => absurd (Fin.le_def.mp hr) (Nat.not_succ_le_zero 0)
  | 1, 1 => 𝟙 t

/-- Cocone edge map on `SpanPoset × Fin 2` for pushout existence in `FV`. -/
def descCoconeMap {a b c d t : FV.{u}} (g : a ⟶ b) (ib : b ⟶ d) (ic : c ⟶ d)
    (jb : b ⟶ t) (jc : c ⟶ t) (x : SpanPoset) (j : Fin 2) :
    spanVertObj a b c x ⟶ descRightObj d t j :=
  match x, j with
  | ⟨(0, 0), _⟩, 0 => g ≫ ib
  | ⟨(0, 1), _⟩, 0 => ib
  | ⟨(1, 0), _⟩, 0 => ic
  | ⟨(0, 0), _⟩, 1 => g ≫ jb
  | ⟨(0, 1), _⟩, 1 => jb
  | ⟨(1, 0), _⟩, 1 => jc
  | ⟨(1, 1), hx⟩, _ => absurd rfl hx

/-- Object map on `SpanPoset ⊕ₗ Fin 2` for pushout existence in `FV`. -/
def descJoinObj (a b c d t : FV.{u}) (z : SpanPoset ⊕ₗ Fin 2) : FV.{u} :=
  match ofLex z with
  | Sum.inl x => spanVertObj a b c x
  | Sum.inr i => descRightObj d t i

/-- Morphism map on `SpanPoset ⊕ₗ Fin 2` for pushout existence in `FV`. -/
def descJoinMap {a b c d t : FV.{u}} (g : a ⟶ b) (w : a ⟶ c) (ib : b ⟶ d) (ic : c ⟶ d)
    (jb : b ⟶ t) (jc : c ⟶ t) (z1 z2 : SpanPoset ⊕ₗ Fin 2) (hle : z1 ≤ z2) :
    descJoinObj a b c d t z1 ⟶ descJoinObj a b c d t z2 :=
  Sum.casesOn (motive := fun s1 => z1 = toLex s1 →
      (descJoinObj a b c d t (toLex s1) ⟶ descJoinObj a b c d t z2))
    (ofLex z1)
    (fun x hx1 =>
      Sum.casesOn (motive := fun s2 => z2 = toLex s2 →
          (spanVertObj a b c x ⟶ descJoinObj a b c d t (toLex s2)))
        (ofLex z2)
        (fun y hx2 => spanEdgeMap g w x y (Sum.Lex.inl_le_inl_iff.mp (by rwa [hx1, hx2] at hle)))
        (fun j _ => descCoconeMap g ib ic jb jc x j) rfl)
    (fun i hx1 =>
      Sum.casesOn (motive := fun s2 => z2 = toLex s2 →
          (descRightObj d t i ⟶ descJoinObj a b c d t (toLex s2)))
        (ofLex z2)
        (fun y hx2 => absurd (by rwa [hx1, hx2] at hle :
          toLex (Sum.inr i) ≤ toLex (Sum.inl y)) (by simp))
        (fun j hx2 => descRightMap i j
          (Sum.Lex.inr_le_inr_iff.mp (by rwa [hx1, hx2] at hle)))
        rfl) rfl

lemma descCoconeMap_precomp {a b c d t : FV.{u}} {g : a ⟶ b} {w : a ⟶ c}
    {ib : b ⟶ d} {ic : c ⟶ d} {jb : b ⟶ t} {jc : c ⟶ t}
    (hcomm : g ≫ ib = w ≫ ic) (hjcomm : g ≫ jb = w ≫ jc)
    (x y : SpanPoset) (hxy : x ≤ y) (l : Fin 2) :
    descCoconeMap g ib ic jb jc x l =
      spanEdgeMap g w x y hxy ≫ descCoconeMap g ib ic jb jc y l := by
  by_cases he : x = y
  · subst he
    have hid : spanEdgeMap g w x x hxy = 𝟙 _ := by
      rcases x with ⟨⟨i, j⟩, hx⟩; fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hx
    rw [hid, Category.id_comp]
  · rcases x with ⟨⟨i1, j1⟩, hx⟩; rcases y with ⟨⟨i2, j2⟩, hy⟩
    have hx0 : i1 = 0 ∧ j1 = 0 := by
      have : i1.val ≤ i2.val := Fin.le_def.mp hxy.1
      have : j1.val ≤ j2.val := Fin.le_def.mp hxy.2
      have : i2.val < 2 := i2.isLt; have : j2.val < 2 := j2.isLt
      have : ¬(i2.val = 1 ∧ j2.val = 1) := fun ⟨p, q⟩ => hy (Prod.ext (Fin.ext p) (Fin.ext q))
      have : ¬(i1.val = i2.val ∧ j1.val = j2.val) := fun ⟨p, q⟩ =>
        he (Subtype.ext (Prod.ext (Fin.ext p) (Fin.ext q)))
      exact ⟨Fin.ext (show i1.val = 0 by omega), Fin.ext (show j1.val = 0 by omega)⟩
    rcases hx0 with ⟨rfl, rfl⟩
    fin_cases i2 <;> fin_cases j2
    · exact absurd rfl he
    · fin_cases l <;> rfl
    · fin_cases l
      · exact hcomm
      · exact hjcomm
    · exact absurd rfl hy

lemma descRightMap_eq_of_miss (miss i j : Fin 2) (hij : i ≤ j)
    (hi : i ≠ miss) (hj : j ≠ miss) : i = j := by
  by_contra hne
  have : i.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne hij hne)
  have := j.isLt; have := miss.isLt
  have : i.val ≠ miss.val := Fin.val_ne_of_ne hi
  have : j.val ≠ miss.val := Fin.val_ne_of_ne hj
  omega

lemma isFVPushout_desc_of_isPushoutSquare {a b c d : FV.{u}}
    {g : a ⟶ b} {w : a ⟶ c} {ib : b ⟶ d} {ic : c ⟶ d} (hcomm : g ≫ ib = w ≫ ic)
    (hsq : IsPushoutSquare C0.{u} (mkSquare g w ib ic hcomm))
    {t : FV.{u}} (jb : b ⟶ t) (jc : c ⟶ t) (hjcomm : g ≫ jb = w ≫ jc) :
    ∃ h : d ⟶ t, ib ≫ h = jb ∧ ic ≫ h = jc := by
  let s01 : SpanPoset := ⟨(0, 1), fun h => Fin.zero_ne_one (congrArg Prod.fst h)⟩
  let s10 : SpanPoset := ⟨(1, 0), fun h => Fin.zero_ne_one (congrArg Prod.snd h)⟩
  have eMap_id : ∀ z : SpanPoset ⊕ₗ Fin 2,
      descJoinMap g w ib ic jb jc z z le_rfl = 𝟙 (descJoinObj a b c d t z) := by
    intro z
    induction z using lexRec with
    | inl x =>
      rcases x with ⟨⟨i, j⟩, hx⟩; fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hx
    | inr i => fin_cases i <;> rfl
  have eMap_comp : ∀ (z1 z2 z3 : SpanPoset ⊕ₗ Fin 2) (miss : Fin 2)
      (hl1 : z1 ≤ z2) (hl2 : z2 ≤ z3),
      z1 ≠ toLex (Sum.inr miss) → z2 ≠ toLex (Sum.inr miss) → z3 ≠ toLex (Sum.inr miss) →
      descJoinMap g w ib ic jb jc z1 z3 (le_trans hl1 hl2) =
        descJoinMap g w ib ic jb jc z1 z2 hl1 ≫ descJoinMap g w ib ic jb jc z2 z3 hl2 := by
    intro z1 z2 z3 miss hl1 hl2 hz1 hz2 hz3
    induction z1 using lexRec with
    | inl x =>
      induction z2 using lexRec with
      | inl y =>
        induction z3 using lexRec with
        | inl z =>
          exact spanEdgeMap_comp_aux g w x y z
            (Sum.Lex.inl_le_inl_iff.mp hl1) (Sum.Lex.inl_le_inl_iff.mp hl2)
        | inr l =>
          exact descCoconeMap_precomp hcomm hjcomm x y (Sum.Lex.inl_le_inl_iff.mp hl1) l
      | inr j =>
        induction z3 using lexRec with
        | inl _ => exact absurd hl2 (by simp)
        | inr l =>
          have hjl := descRightMap_eq_of_miss miss j l (Sum.Lex.inr_le_inr_iff.mp hl2)
            (fun e => hz2 (congrArg (toLex ∘ Sum.inr) e))
            (fun e => hz3 (congrArg (toLex ∘ Sum.inr) e))
          subst hjl
          have hid : descRightMap (d := d) (t := t) j j (Sum.Lex.inr_le_inr_iff.mp hl2) = 𝟙 _ := by
            fin_cases j <;> rfl
          exact (Category.comp_id (descCoconeMap g ib ic jb jc x j)).symm.trans
            (congrArg (descCoconeMap g ib ic jb jc x j ≫ ·) hid.symm)
    | inr i =>
      induction z2 using lexRec with
      | inl _ => exact absurd hl1 (by simp)
      | inr j =>
        induction z3 using lexRec with
        | inl _ => exact absurd hl2 (by simp)
        | inr l =>
          have hij := descRightMap_eq_of_miss miss i j (Sum.Lex.inr_le_inr_iff.mp hl1)
            (fun e => hz1 (congrArg (toLex ∘ Sum.inr) e))
            (fun e => hz2 (congrArg (toLex ∘ Sum.inr) e))
          subst hij
          have hjl := descRightMap_eq_of_miss miss i l (Sum.Lex.inr_le_inr_iff.mp hl2)
            (fun e => hz1 (congrArg (toLex ∘ Sum.inr) e))
            (fun e => hz3 (congrArg (toLex ∘ Sum.inr) e))
          subst hjl
          fin_cases i <;> exact (Category.id_comp _).symm
  let vObj := descJoinObj a b c d t
  let cMap := descCoconeMap g ib ic jb jc
  let eMap := descJoinMap g w ib ic jb jc
  let α : (spanJoinBoundary.{u} 1 : SSet.{u}) ⟶ C0.{u} :=
    { app := fun _ => TypeCat.ofHom fun s =>
        { obj := fun k => vObj (s.1.obj k).down
          map := fun f => eMap _ _ (ulift_le (s.1.map f))
          map_id := fun _ => eMap_id _
          map_comp := fun {k1 k2 k3} f1 f2 => by
            obtain ⟨miss, hmiss⟩ := s.2
            exact eMap_comp (s.1.obj k1).down (s.1.obj k2).down (s.1.obj k3).down miss
              (ulift_le (s.1.map f1)) (ulift_le (s.1.map f2))
              (fun e => hmiss k1 (ULift.ext _ _ e))
              (fun e => hmiss k2 (ULift.ext _ _ e))
              (fun e => hmiss k3 (ULift.ext _ _ e)) }
      naturality := fun _ _ _ => by ext; rfl }
  obtain ⟨β, hβ⟩ := hsq 0 α (fun ι₀ hι₀ => by
    have heq : ι₀ = squareToSpanJoinLift.{u} 0 := by
      rw [← cancel_mono (spanJoinBoundary.{u} 1).ι, hι₀, squareToSpanJoinLift_comm]
    subst heq
    refine NatTrans.ext (funext fun m => ?_)
    induction m using Opposite.rec with
    | op m =>
      ext s
      refine composableArrows_ext_fv (fun k => ?_) (fun k1 k2 hk => ?_)
      · have hobj : ∀ q : SquarePoset,
            vObj (squareToSpanJoinFun 1 q) =
              (mkSquareFunctor g w ib ic hcomm).obj (ULift.up q) := by
          rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
        exact hobj (s.obj k).down
      · have hle : (s.obj k1).down ≤ (s.obj k2).down := ulift_le (s.map (homOfLE hk))
        have haux : ∀ (q1 q2 : SquarePoset) (hq : q1 ≤ q2),
            eMap (squareToSpanJoinFun 1 q1) (squareToSpanJoinFun 1 q2)
              ((squareToSpanJoinOrderHom 1).monotone hq) =
            eqToHom (by rcases q1 with ⟨a1, b1⟩; fin_cases a1 <;> fin_cases b1 <;> rfl) ≫
              (mkSquareFunctor g w ib ic hcomm).map (homOfLE (show q1 ≤ q2 from hq)) ≫
              eqToHom (by rcases q2 with ⟨a2, b2⟩; fin_cases a2 <;> fin_cases b2 <;> rfl) := by
          rintro ⟨a1, b1⟩ ⟨a2, b2⟩ hq
          fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2
          all_goals
            first
              | exact absurd hq.1 (Nat.not_succ_le_zero 0)
              | exact absurd hq.2 (Nat.not_succ_le_zero 0)
              | exact ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
        exact haux (s.obj k1).down (s.obj k2).down hle)
  -- Extract h : d ⟶ t from edge inr 0 ≤ inr 1 of β.
  let Btop : (spanJoinSSet.{u} 1).Subcomplex := ⊤
  let β' : (Btop : SSet.{u}) ⟶ C0.{u} := Btop.ι ≫ β
  have hv_match : ∀ q : SpanPoset ⊕ₗ Fin 2, subVert β' q trivial = vObj q := by
    intro q
    exact Functor.congr_obj
      (ConcreteCategory.congr_hom (NatTrans.congr_app hβ (Opposite.op ⦋0⦌))
        ⟨mkVert.{u} q, spanJoinBdry_vert q⟩) 0
  let h01 : d ⟶ t :=
    eqToHom (hv_match (toLex (Sum.inr 0))).symm ≫
      subEdge β' (Sum.Lex.inr (Fin.zero_le (1 : Fin 2))) trivial trivial trivial ≫
      eqToHom (hv_match (toLex (Sum.inr 1)))
  have he_inl : ∀ (x : SpanPoset) (j : Fin 2),
      subEdge β' (Sum.Lex.sep x j) trivial trivial trivial =
        eqToHom (hv_match (toLex (Sum.inl x))) ≫ cMap x j ≫
          eqToHom (hv_match (toLex (Sum.inr j))).symm := by
    intro x j
    have h1 := Functor.congr_hom
      (ConcreteCategory.congr_hom (NatTrans.congr_app hβ (Opposite.op ⦋1⦌))
        ⟨mkEdge.{u} (Sum.Lex.sep x j), spanJoinBdry_edge_inl _⟩)
      (homOfLE (Fin.zero_le (1 : Fin 2)))
    simp only [subEdge, ComposableArrows.hom]
    exact (congrArg (fun k => eqToHom _ ≫ k ≫ eqToHom _) h1).trans
      (eqToHom_sandwich (cMap x j) _ _ _ _ _ _)
  have hcan : ∀ {x y z x' y' z' : FV.{u}} (f : x ⟶ y) (e : y' ⟶ z') (g : x ⟶ z)
      (kx : x' = x) (ky : y' = y) (kz : z' = z),
      (eqToHom kx ≫ f ≫ eqToHom ky.symm) ≫ e = eqToHom kx ≫ g ≫ eqToHom kz.symm →
      f ≫ (eqToHom ky.symm ≫ e ≫ eqToHom kz) = g := by
    intro _ _ _ _ _ _ _ _ _ kx ky kz hh; cases kx; cases ky; cases kz; simpa using hh
  refine ⟨h01, ?_, ?_⟩
  · have htr := subEdge_comp β' (Sum.Lex.sep s01 0) (Sum.Lex.inr (Fin.zero_le (1 : Fin 2)))
      trivial trivial trivial trivial trivial trivial trivial
    rw [he_inl s01 0, he_inl s01 1] at htr
    exact hcan ib _ jb (hv_match (toLex (Sum.inl s01)))
      (hv_match (toLex (Sum.inr 0))) (hv_match (toLex (Sum.inr 1))) htr
  · have htr := subEdge_comp β' (Sum.Lex.sep s10 0) (Sum.Lex.inr (Fin.zero_le (1 : Fin 2)))
      trivial trivial trivial trivial trivial trivial trivial
    rw [he_inl s10 0, he_inl s10 1] at htr
    exact hcan ic _ jc (hv_match (toLex (Sum.inl s10)))
      (hv_match (toLex (Sum.inr 0))) (hv_match (toLex (Sum.inr 1))) htr
lemma spanEdgeMap_comp {a b c : FV.{u}} (g : a ⟶ b) (w : a ⟶ c)
    (x y z : SpanPoset) (h1 : x ≤ y) (h2 : y ≤ z) :
    spanEdgeMap g w x z (le_trans h1 h2) = spanEdgeMap g w x y h1 ≫ spanEdgeMap g w y z h2 := by
  by_cases hxy : x = y
  · subst hxy
    have hid : spanEdgeMap g w x x h1 = 𝟙 _ := by
      rcases x with ⟨⟨i, j⟩, hx⟩; fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hx
    rw [hid, Category.id_comp]
  · by_cases hyz : y = z
    · subst hyz
      have hid : spanEdgeMap g w y y h2 = 𝟙 _ := by
        rcases y with ⟨⟨i, j⟩, hy⟩; fin_cases i <;> fin_cases j
        · rfl
        · rfl
        · rfl
        · exact absurd rfl hy
      rw [hid, Category.comp_id]
    · exfalso
      rcases x with ⟨⟨i1, j1⟩, hx⟩; rcases y with ⟨⟨i2, j2⟩, hy⟩; rcases z with ⟨⟨i3, j3⟩, hz⟩
      have hne1 : (i1, j1) ≠ (i2, j2) := fun e => hxy (Subtype.ext e)
      have hne2 : (i2, j2) ≠ (i3, j3) := fun e => hyz (Subtype.ext e)
      have hs1 : i1.val + j1.val < i2.val + j2.val := by
        have : i1.val ≤ i2.val := Fin.le_def.mp h1.1
        have : j1.val ≤ j2.val := Fin.le_def.mp h1.2
        by_contra hc
        exact hne1 (Prod.ext (Fin.ext (show i1.val = i2.val by omega))
          (Fin.ext (show j1.val = j2.val by omega)))
      have hs2 : i2.val + j2.val < i3.val + j3.val := by
        have : i2.val ≤ i3.val := Fin.le_def.mp h2.1
        have : j2.val ≤ j3.val := Fin.le_def.mp h2.2
        by_contra hc
        exact hne2 (Prod.ext (Fin.ext (show i2.val = i3.val by omega))
          (Fin.ext (show j2.val = j3.val by omega)))
      have : i3.val < 2 := i3.isLt; have : j3.val < 2 := j3.isLt
      have hnot11 : ¬(i3.val = 1 ∧ j3.val = 1) := fun ⟨a, b⟩ =>
        hz (Prod.ext (Fin.ext a) (Fin.ext b))
      omega

lemma uniqCoconeMap_precomp {a b c d t : FV.{u}} {g : a ⟶ b} {w : a ⟶ c}
    {ib : b ⟶ d} {ic : c ⟶ d} {h1 h2 : d ⟶ t} (hcomm : g ≫ ib = w ≫ ic)
    (x y : SpanPoset) (hxy : x ≤ y) (l : Fin 3) :
    uniqCoconeMap g ib ic h1 h2 x l =
      spanEdgeMap g w x y hxy ≫ uniqCoconeMap g ib ic h1 h2 y l := by
  by_cases he : x = y
  · subst he
    have hid : spanEdgeMap g w x x hxy = 𝟙 _ := by
      rcases x with ⟨⟨i, j⟩, hx⟩; fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hx
    rw [hid, Category.id_comp]
  · have hcm1 : w ≫ ic ≫ h1 = g ≫ ib ≫ h1 := by rw [← Category.assoc, ← hcomm, Category.assoc]
    have hcm2 : w ≫ ic ≫ h2 = g ≫ ib ≫ h2 := by rw [← Category.assoc, ← hcomm, Category.assoc]
    rcases x with ⟨⟨i1, j1⟩, hx⟩; rcases y with ⟨⟨i2, j2⟩, hy⟩
    have hx0 : i1 = 0 ∧ j1 = 0 := by
      have : i1.val ≤ i2.val := hxy.1; have : j1.val ≤ j2.val := hxy.2
      have : i2.val < 2 := i2.isLt; have : j2.val < 2 := j2.isLt
      have : ¬(i2.val = 1 ∧ j2.val = 1) := fun ⟨p, q⟩ => hy (Prod.ext (Fin.ext p) (Fin.ext q))
      have : ¬(i1.val = i2.val ∧ j1.val = j2.val) := fun ⟨p, q⟩ =>
        he (Subtype.ext (Prod.ext (Fin.ext p) (Fin.ext q)))
      exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
    rcases hx0 with ⟨rfl, rfl⟩
    fin_cases i2 <;> fin_cases j2
    · exact absurd rfl he
    · fin_cases l <;> rfl
    · fin_cases l
      · exact hcomm
      · exact hcm1.symm
      · exact hcm2.symm
    · exact absurd rfl hy

lemma uniqCoconeMap_postcomp {a b c d t : FV.{u}} {g : a ⟶ b} {ib : b ⟶ d} {ic : c ⟶ d}
    {h1 h2 : d ⟶ t} (h1b : ib ≫ h1 = ib ≫ h2) (h1c : ic ≫ h1 = ic ≫ h2)
    (x : SpanPoset) (j l : Fin 3) (hjl : j ≤ l) :
    uniqCoconeMap g ib ic h1 h2 x l =
      uniqCoconeMap g ib ic h1 h2 x j ≫ uniqRightMap h1 h2 j l hjl := by
  have hv : j.val ≤ l.val := Fin.le_def.mp hjl
  rcases x with ⟨⟨i1, j1⟩, hx⟩
  fin_cases j <;> fin_cases l
  · exact (Category.comp_id _).symm
  · fin_cases i1 <;> fin_cases j1
    · exact (Category.assoc g ib h1).symm
    · rfl
    · rfl
    · exact absurd rfl hx
  · fin_cases i1 <;> fin_cases j1
    · exact (Category.assoc g ib h2).symm
    · rfl
    · rfl
    · exact absurd rfl hx
  · exact absurd hv (Nat.not_succ_le_zero 0)
  · exact (Category.comp_id _).symm
  · fin_cases i1 <;> fin_cases j1
    · exact (congrArg (g ≫ ·) h1b.symm).trans (Category.comp_id _).symm
    · exact h1b.symm.trans (Category.comp_id _).symm
    · exact h1c.symm.trans (Category.comp_id _).symm
    · exact absurd rfl hx
  · exact absurd hv (Nat.not_succ_le_zero 1)
  · exact absurd hv (Nat.not_succ_le_self 1)
  · exact (Category.comp_id _).symm

lemma uniqRightMap_comp {d t : FV.{u}} (h1 h2 : d ⟶ t) (miss : Fin 3)
    (i j l : Fin 3) (h12 : i ≤ j) (h23 : j ≤ l)
    (hi : i ≠ miss) (hj : j ≠ miss) (hl : l ≠ miss) :
    uniqRightMap h1 h2 i l (le_trans h12 h23) =
      uniqRightMap h1 h2 i j h12 ≫ uniqRightMap h1 h2 j l h23 := by
  by_cases e1 : i = j
  · subst e1
    have hid : uniqRightMap h1 h2 i i h12 = 𝟙 _ := by fin_cases i <;> rfl
    rw [hid, Category.id_comp]
  · by_cases e2 : j = l
    · subst e2
      have hid : uniqRightMap h1 h2 j j h23 = 𝟙 _ := by fin_cases j <;> rfl
      rw [hid, Category.comp_id]
    · exfalso
      have : i.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne h12 e1)
      have : j.val < l.val := Fin.lt_def.mp (lt_of_le_of_ne h23 e2)
      have := l.isLt; have := miss.isLt
      have : i.val ≠ miss.val := Fin.val_ne_of_ne hi
      have : j.val ≠ miss.val := Fin.val_ne_of_ne hj
      have : l.val ≠ miss.val := Fin.val_ne_of_ne hl
      omega

lemma isFVPushout_uniq_of_isPushoutSquare {a b c d : FV.{u}}
    {g : a ⟶ b} {w : a ⟶ c} {ib : b ⟶ d} {ic : c ⟶ d} (hcomm : g ≫ ib = w ≫ ic)
    (hsq : IsPushoutSquare C0.{u} (mkSquare g w ib ic hcomm))
    {t : FV.{u}} {h1 h2 : d ⟶ t} (h1b : ib ≫ h1 = ib ≫ h2) (h1c : ic ≫ h1 = ic ≫ h2) :
    h1 = h2 := by
  have eMap_id : ∀ z : SpanPoset ⊕ₗ Fin 3,
      uniqJoinMap g w ib ic h1 h2 z z le_rfl = 𝟙 (uniqJoinObj a b c d t z) := by
    intro z
    induction z using lexRec with
    | inl x =>
      rcases x with ⟨⟨i, j⟩, hx⟩
      fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hx
    | inr i => fin_cases i <;> rfl
  have eMap_comp : ∀ (z1 z2 z3 : SpanPoset ⊕ₗ Fin 3) (miss : Fin 3)
      (hl1 : z1 ≤ z2) (hl2 : z2 ≤ z3),
      z1 ≠ toLex (Sum.inr miss) → z2 ≠ toLex (Sum.inr miss) → z3 ≠ toLex (Sum.inr miss) →
      uniqJoinMap g w ib ic h1 h2 z1 z3 (le_trans hl1 hl2) =
        uniqJoinMap g w ib ic h1 h2 z1 z2 hl1 ≫ uniqJoinMap g w ib ic h1 h2 z2 z3 hl2 := by
    intro z1 z2 z3 miss hl1 hl2 hz1 hz2 hz3
    induction z1 using lexRec with
    | inl x =>
      induction z2 using lexRec with
      | inl y =>
        induction z3 using lexRec with
        | inl z =>
          exact spanEdgeMap_comp g w x y z
            (Sum.Lex.inl_le_inl_iff.mp hl1) (Sum.Lex.inl_le_inl_iff.mp hl2)
        | inr l =>
          exact uniqCoconeMap_precomp hcomm x y (Sum.Lex.inl_le_inl_iff.mp hl1) l
      | inr j =>
        induction z3 using lexRec with
        | inl _ => exact absurd hl2 (by simp)
        | inr l =>
          exact uniqCoconeMap_postcomp h1b h1c x j l (Sum.Lex.inr_le_inr_iff.mp hl2)
    | inr i =>
      induction z2 using lexRec with
      | inl _ => exact absurd hl1 (by simp)
      | inr j =>
        induction z3 using lexRec with
        | inl _ => exact absurd hl2 (by simp)
        | inr l =>
          exact uniqRightMap_comp h1 h2 miss i j l
            (Sum.Lex.inr_le_inr_iff.mp hl1) (Sum.Lex.inr_le_inr_iff.mp hl2)
            (fun e => hz1 (congrArg (toLex ∘ Sum.inr) e))
            (fun e => hz2 (congrArg (toLex ∘ Sum.inr) e))
            (fun e => hz3 (congrArg (toLex ∘ Sum.inr) e))
  let vObj := uniqJoinObj a b c d t
  let eMap := uniqJoinMap g w ib ic h1 h2
  let α : (spanJoinBoundary.{u} 2 : SSet.{u}) ⟶ C0.{u} :=
    { app := fun _ => TypeCat.ofHom fun s =>
        { obj := fun k => vObj (s.1.obj k).down
          map := fun f => eMap _ _ (ulift_le (s.1.map f))
          map_id := fun _ => eMap_id _
          map_comp := fun {k1 k2 k3} f1 f2 => by
            obtain ⟨miss, hmiss⟩ := s.2
            exact eMap_comp (s.1.obj k1).down (s.1.obj k2).down (s.1.obj k3).down miss
              (ulift_le (s.1.map f1)) (ulift_le (s.1.map f2))
              (fun e => hmiss k1 (ULift.ext _ _ e))
              (fun e => hmiss k2 (ULift.ext _ _ e))
              (fun e => hmiss k3 (ULift.ext _ _ e)) }
      naturality := fun _ _ _ => by ext; rfl }
  obtain ⟨β, hβ⟩ := hsq 1 α (fun ι₀ hι₀ => by
    have heq : ι₀ = squareToSpanJoinLift.{u} 1 := by
      rw [← cancel_mono (spanJoinBoundary.{u} 2).ι, hι₀, squareToSpanJoinLift_comm]
    subst heq
    refine NatTrans.ext (funext fun m => ?_)
    induction m using Opposite.rec with
    | op m =>
      ext s
      refine composableArrows_ext_fv (fun k => ?_) (fun k1 k2 hk => ?_)
      · have hobj : ∀ q : SquarePoset,
            vObj (squareToSpanJoinFun 2 q) =
              (mkSquareFunctor g w ib ic hcomm).obj (ULift.up q) := by
          rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
        exact hobj (s.obj k).down
      · have hle : (s.obj k1).down ≤ (s.obj k2).down := ulift_le (s.map (homOfLE hk))
        have haux : ∀ (q1 q2 : SquarePoset) (hq : q1 ≤ q2),
            eMap (squareToSpanJoinFun 2 q1) (squareToSpanJoinFun 2 q2)
              ((squareToSpanJoinOrderHom 2).monotone hq) =
            eqToHom (by rcases q1 with ⟨a1, b1⟩; fin_cases a1 <;> fin_cases b1 <;> rfl) ≫
              (mkSquareFunctor g w ib ic hcomm).map (homOfLE (show q1 ≤ q2 from hq)) ≫
              eqToHom (by rcases q2 with ⟨a2, b2⟩; fin_cases a2 <;> fin_cases b2 <;> rfl) := by
          rintro ⟨a1, b1⟩ ⟨a2, b2⟩ hq
          fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2
          all_goals
            first
              | exact absurd hq.1 (Nat.not_succ_le_zero 0)
              | exact absurd hq.2 (Nat.not_succ_le_zero 0)
              | exact ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
        exact haux (s.obj k1).down (s.obj k2).down hle)
  let Btop : (spanJoinSSet.{u} 2).Subcomplex := ⊤
  let β' : (Btop : SSet.{u}) ⟶ C0.{u} := Btop.ι ≫ β
  have hv_m : ∀ i : Fin 3, subVert β' (toLex (Sum.inr i)) trivial = vObj (toLex (Sum.inr i)) := by
    intro i
    exact Functor.congr_obj
      (ConcreteCategory.congr_hom (NatTrans.congr_app hβ (Opposite.op ⦋0⦌))
        ⟨mkVert.{u} (toLex (Sum.inr i)), spanJoinBdry_vert (toLex (Sum.inr i))⟩) 0
  have he_m : ∀ (i j : Fin 3) (hij : i ≤ j),
      subEdge β' (Sum.Lex.inr hij : (toLex (Sum.inr i) : SpanPoset ⊕ₗ Fin 3) ≤
        toLex (Sum.inr j)) trivial trivial trivial =
        eqToHom (hv_m i) ≫ uniqRightMap h1 h2 i j hij ≫ eqToHom (hv_m j).symm := by
    intro i j hij
    have h1' := Functor.congr_hom
      (ConcreteCategory.congr_hom (NatTrans.congr_app hβ (Opposite.op ⦋1⦌))
        ⟨mkEdge.{u} (Sum.Lex.inr hij),
          spanJoinBdry_edge_ge2 (n := 0) (Sum.Lex.inr hij)⟩)
      (homOfLE (Fin.zero_le (1 : Fin 2)))
    simp only [subEdge, ComposableArrows.hom]
    exact (congrArg (fun k => eqToHom _ ≫ k ≫ eqToHom _) h1').trans
      (eqToHom_sandwich (uniqRightMap h1 h2 i j hij) _ _ _ _ _ _)
  have h01 : (0 : Fin 3) ≤ 1 := by omega
  have h12 : (1 : Fin 3) ≤ 2 := by omega
  have htr := subEdge_comp β'
    (Sum.Lex.inr h01 : (toLex (Sum.inr 0) : SpanPoset ⊕ₗ Fin 3) ≤ toLex (Sum.inr 1))
    (Sum.Lex.inr h12 : (toLex (Sum.inr 1) : SpanPoset ⊕ₗ Fin 3) ≤ toLex (Sum.inr 2))
    trivial trivial trivial trivial trivial trivial trivial
  rw [he_m 0 1 h01, he_m 1 2 h12, he_m 0 2 (le_trans h01 h12)] at htr
  have hcancel : ∀ {x y x' y' z' : FV.{u}} (f1 f2 : x ⟶ y)
      (kx : x' = x) (kz : z' = y) (ky : y' = y),
      (eqToHom kx ≫ f1 ≫ eqToHom kz.symm) ≫ (eqToHom kz ≫ 𝟙 y ≫ eqToHom ky.symm) =
        eqToHom kx ≫ f2 ≫ eqToHom ky.symm → f1 = f2 := by
    intro _ _ _ _ _ _ _ kx kz ky hh; cases kx; cases kz; cases ky; simpa using hh
  exact hcancel h1 h2 (hv_m 0) (hv_m 1) (hv_m 2) htr
lemma isFVPushout_of_isPushoutSquare {a b c d : FV.{u}}
    {g : a ⟶ b} {w : a ⟶ c} {ib : b ⟶ d} {ic : c ⟶ d} (hcomm : g ≫ ib = w ≫ ic)
    (hsq : IsPushoutSquare C0.{u} (mkSquare g w ib ic hcomm)) :
    IsFVPushout g w ib ic :=
  ⟨hcomm,
    fun jb jc hj => isFVPushout_desc_of_isPushoutSquare hcomm hsq jb jc hj,
    fun hb hc => isFVPushout_uniq_of_isPushoutSquare hcomm hsq hb hc⟩

/-! ### 6. Self-duality of `FV` and homotopy pullbacks in `N(FV)` -/

/-- Standard basis vector `e_i` in `Vec n = Fin n → ZMod 2`. -/
def stdVec {n : ℕ} (i : Fin n) : Vec n :=
  fun j => if j = i then 1 else 0

/-- Matrix transpose of a morphism in `FV`,
  giving a strict contravariant involution `FVᵒᵖ ⥤ FV`. -/
def trHom {a b : FV.{u}} (f : a ⟶ b) : b ⟶ a :=
  ULift.up
    { toFun := fun w i => ∑ j : Fin b.dim, f.down (stdVec i) j * w j
      map_add' := fun w1 w2 => by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext i
        simp [mul_left_comm, Finset.mul_sum] }

lemma vec_expand {n : ℕ} (v : Vec n) : v = ∑ i : Fin n, v i • stdVec i := by
  ext j
  simp [stdVec, Finset.sum_apply]

lemma trHom_pairing {a b : FV.{u}} (f : a ⟶ b) (v : Vec a.dim) (w : Vec b.dim) :
    ∑ i : Fin a.dim, v i * (trHom f).down w i = ∑ j : Fin b.dim, f.down v j * w j := by
  have hv : f.down v = ∑ i : Fin a.dim, v i • f.down (stdVec i) := by
    conv_lhs => rw [vec_expand v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul f.down (v i) (stdVec i)
  calc
    ∑ i : Fin a.dim, v i * (trHom f).down w i
        = ∑ i : Fin a.dim, ∑ j : Fin b.dim, v i * (f.down (stdVec i) j * w j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          change v i * ∑ j : Fin b.dim, f.down (stdVec i) j * w j = _
          rw [Finset.mul_sum]
    _ = ∑ j : Fin b.dim, (∑ i : Fin a.dim, v i * f.down (stdVec i) j) * w j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    _ = ∑ j : Fin b.dim, f.down v j * w j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hv]
          simp [Finset.sum_apply]

lemma trHom_ext {a b : FV.{u}} {f g : b ⟶ a}
    (h : ∀ (v : Vec a.dim) (w : Vec b.dim),
      ∑ i : Fin a.dim, v i * f.down w i = ∑ i : Fin a.dim, v i * g.down w i) :
    f = g := by
  apply fv_hom_ext
  refine LinearMap.ext fun w => funext fun i => ?_
  simpa [stdVec] using h (stdVec i) w

@[local simp]
lemma trHom_id (a : FV.{u}) : trHom (𝟙 a) = 𝟙 a := by
  apply trHom_ext
  intro v w
  rw [trHom_pairing]
  rfl

@[local simp]
lemma trHom_eqToHom {a b : FV.{u}} (h : a = b) : trHom (eqToHom h) = eqToHom h.symm := by
  subst h; simp

@[local simp]
lemma trHom_comp {a b c : FV.{u}} (f : a ⟶ b) (g : b ⟶ c) :
    trHom (f ≫ g) = trHom g ≫ trHom f := by
  apply trHom_ext
  intro v w
  change ∑ i, v i * (trHom (f ≫ g)).down w i = ∑ i, v i * (trHom f).down ((trHom g).down w) i
  rw [trHom_pairing, trHom_pairing, trHom_pairing]
  rfl

@[local simp]
lemma trHom_trHom {a b : FV.{u}} (f : a ⟶ b) : trHom (trHom f) = f := by
  apply fv_hom_ext
  refine LinearMap.ext fun v => funext fun j => ?_
  have h := trHom_pairing f v (stdVec j)
  have hL : (trHom (trHom f)).down v j = ∑ i : Fin a.dim, v i * (trHom f).down (stdVec j) i := by
    change ∑ i : Fin a.dim, (trHom f).down (stdVec j) i * v i = _
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hL, h]
  simp [stdVec]

lemma isFVPullback_iff_tr_pushout {a b c d : FV.{u}}
    (g : a ⟶ b) (w : a ⟶ c) (ib : b ⟶ d) (ic : c ⟶ d) :
    IsFVPullback g w ib ic ↔
      IsFVPushout (trHom ib) (trHom ic) (trHom g) (trHom w) := by
  have comm_iff : g ≫ ib = w ≫ ic ↔ trHom ib ≫ trHom g = trHom ic ≫ trHom w := by
    constructor <;> intro h
    · simpa using congrArg trHom h
    · have := congrArg trHom h
      simpa using this
  constructor
  · intro hp
    refine ⟨comm_iff.mp hp.comm, ?_, ?_⟩
    · intro t jb jc hj
      have hj' : trHom jb ≫ ib = trHom jc ≫ ic := by
        have := congrArg trHom hj
        simpa using this
      obtain ⟨h, h1, h2⟩ := hp.lift (trHom jb) (trHom jc) hj'
      refine ⟨trHom h, ?_, ?_⟩
      · have := congrArg trHom h1; simpa using this
      · have := congrArg trHom h2; simpa using this
    · intro t h1 h2 hb hc
      have hb' : trHom h1 ≫ g = trHom h2 ≫ g := by
        have := congrArg trHom hb; simpa using this
      have hc' : trHom h1 ≫ w = trHom h2 ≫ w := by
        have := congrArg trHom hc; simpa using this
      have := congrArg trHom (hp.uniq hb' hc')
      simpa using this
  · intro hpo
    refine ⟨comm_iff.mpr hpo.comm, ?_, ?_⟩
    · intro t kg kw hk
      have hk' : trHom ib ≫ trHom kg = trHom ic ≫ trHom kw := by
        have := congrArg trHom hk; simpa using this
      obtain ⟨h, h1, h2⟩ := hpo.desc (trHom kg) (trHom kw) hk'
      refine ⟨trHom h, ?_, ?_⟩
      · have := congrArg trHom h1; simpa using this
      · have := congrArg trHom h2; simpa using this
    · intro t h1 h2 hb hc
      have hb' : trHom g ≫ trHom h1 = trHom g ≫ trHom h2 := by
        have := congrArg trHom hb; simpa using this
      have hc' : trHom w ≫ trHom h1 = trHom w ≫ trHom h2 := by
        have := congrArg trHom hc; simpa using this
      have := congrArg trHom (hpo.uniq hb' hc')
      simpa using this

/-- Order-reversing simplicial operation on `C0 = N(FV)` via `trHom` and `SimplexCategory.rev`. -/
noncomputable def dualSimplex {d : ℕ} (s : C0.{u} _⦋d⦌) : C0.{u} _⦋d⦌ where
  obj k := s.obj k.rev
  map f := trHom (s.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom f))))
  map_id k := by
    have hid : s.map (homOfLE (le_refl k.rev)) = 𝟙 (s.obj k.rev) := s.map_id k.rev
    rw [hid, trHom_id]
  map_comp f g := by
    rw [← trHom_comp, ← s.map_comp]
    rfl

lemma dualSimplex_dualSimplex {d : ℕ} (s : C0.{u} _⦋d⦌) :
    dualSimplex (dualSimplex s) = s := by
  refine composableArrows_ext_fv (fun k => ?_) (fun i j hij => ?_)
  ·
    change s.obj k.rev.rev = s.obj k
    rw [Fin.rev_rev]
  · change trHom (trHom (s.map (homOfLE (Fin.rev_le_rev.mpr (Fin.rev_le_rev.mpr hij))))) = _
    rw [trHom_trHom]
    exact functor_map_cast s _ (homOfLE hij) (Fin.rev_rev i) (Fin.rev_rev j)
      (Subsingleton.elim _ _)

/-- Order-reversing reflection on `SquarePoset`: `(i, j) ↦ (1 - j, 1 - i)`. -/
def dualSq (p : SquarePoset) : SquarePoset := (p.2.rev, p.1.rev)

lemma dualSq_invol (p : SquarePoset) : dualSq (dualSq p) = p :=
  Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2)

lemma dualSq_anti {p q : SquarePoset} (h : p ≤ q) : dualSq q ≤ dualSq p :=
  ⟨Fin.rev_le_rev.mpr h.2, Fin.rev_le_rev.mpr h.1⟩

lemma dualSq_ne00 {p : SquarePoset} (h : p ≠ (1, 1)) : dualSq p ≠ (0, 0) := by
  intro h0
  apply h
  have := congrArg dualSq h0
  rw [dualSq_invol] at this
  exact this

lemma dualSq_ne11 {p : SquarePoset} (h : p ≠ (0, 0)) : dualSq p ≠ (1, 1) := by
  intro h1
  apply h
  have := congrArg dualSq h1
  rw [dualSq_invol] at this
  exact this

/-- Order-reversing bijection `SpanPoset ⊕ₗ Fin (n + 1) → Fin (n + 1) ⊕ₗ CospanPoset`. -/
def spanToCospanDual (n : ℕ) (z : SpanPoset ⊕ₗ Fin (n + 1)) : Fin (n + 1) ⊕ₗ CospanPoset :=
  match ofLex z with
  | Sum.inl s => toLex (Sum.inr ⟨dualSq s.1, dualSq_ne00 s.2⟩)
  | Sum.inr i => toLex (Sum.inl i.rev)

/-- Inverse order-reversing bijection `Fin (n + 1) ⊕ₗ CospanPoset → SpanPoset ⊕ₗ Fin (n + 1)`. -/
def cospanToSpanDual (n : ℕ) (z : Fin (n + 1) ⊕ₗ CospanPoset) : SpanPoset ⊕ₗ Fin (n + 1) :=
  match ofLex z with
  | Sum.inl i => toLex (Sum.inr i.rev)
  | Sum.inr s => toLex (Sum.inl ⟨dualSq s.1, dualSq_ne11 s.2⟩)

lemma spanToCospanDual_anti {n : ℕ} {x y : SpanPoset ⊕ₗ Fin (n + 1)} (h : x ≤ y) :
    spanToCospanDual n y ≤ spanToCospanDual n x := by
  cases hx : ofLex x with
  | inl sx =>
    cases hy : ofLex y with
    | inl sy =>
      have hxy : sx ≤ sy := Sum.Lex.inl_le_inl_iff.mp (by
        rwa [show x = toLex (Sum.inl sx) from congrArg toLex hx,
          show y = toLex (Sum.inl sy) from congrArg toLex hy] at h)
      simp only [spanToCospanDual, hx, hy]
      exact Sum.Lex.inr (dualSq_anti hxy)
    | inr j =>
      simp only [spanToCospanDual, hx, hy]
      exact Sum.Lex.sep _ _
  | inr i =>
    cases hy : ofLex y with
    | inl sy =>
      have h' : toLex (Sum.inr i) ≤ toLex (Sum.inl sy) := by
        rwa [show x = toLex (Sum.inr i) from congrArg toLex hx,
          show y = toLex (Sum.inl sy) from congrArg toLex hy] at h
      exact absurd h' (by simp)
    | inr j =>
      have hij : i ≤ j := Sum.Lex.inr_le_inr_iff.mp (by
        rwa [show x = toLex (Sum.inr i) from congrArg toLex hx,
          show y = toLex (Sum.inr j) from congrArg toLex hy] at h)
      simp only [spanToCospanDual, hx, hy]
      exact Sum.Lex.inl (Fin.rev_le_rev.mpr hij)

lemma cospanToSpanDual_anti {n : ℕ} {x y : Fin (n + 1) ⊕ₗ CospanPoset} (h : x ≤ y) :
    cospanToSpanDual n y ≤ cospanToSpanDual n x := by
  cases hx : ofLex x with
  | inl i =>
    cases hy : ofLex y with
    | inl j =>
      have hij : i ≤ j := Sum.Lex.inl_le_inl_iff.mp (by
        rwa [show x = toLex (Sum.inl i) from congrArg toLex hx,
          show y = toLex (Sum.inl j) from congrArg toLex hy] at h)
      simp only [cospanToSpanDual, hx, hy]
      exact Sum.Lex.inr (Fin.rev_le_rev.mpr hij)
    | inr sy =>
      simp only [cospanToSpanDual, hx, hy]
      exact Sum.Lex.sep _ _
  | inr sx =>
    cases hy : ofLex y with
    | inl j =>
      have h' : toLex (Sum.inr sx) ≤ toLex (Sum.inl j) := by
        rwa [show x = toLex (Sum.inr sx) from congrArg toLex hx,
          show y = toLex (Sum.inl j) from congrArg toLex hy] at h
      exact absurd h' (by simp)
    | inr sy =>
      have hxy : sx ≤ sy := Sum.Lex.inr_le_inr_iff.mp (by
        rwa [show x = toLex (Sum.inr sx) from congrArg toLex hx,
          show y = toLex (Sum.inr sy) from congrArg toLex hy] at h)
      simp only [cospanToSpanDual, hx, hy]
      exact Sum.Lex.inl (dualSq_anti hxy)

lemma cospan_span_dual (n : ℕ) (z : SpanPoset ⊕ₗ Fin (n + 1)) :
    cospanToSpanDual n (spanToCospanDual n z) = z := by
  cases hz : ofLex z with
  | inl s =>
    rw [show z = toLex (Sum.inl s) from congrArg toLex hz]
    simp only [spanToCospanDual, cospanToSpanDual, ofLex_toLex]
    exact congrArg (fun p : SpanPoset => (toLex (Sum.inl p) : SpanPoset ⊕ₗ Fin (n + 1)))
      (Subtype.ext (dualSq_invol s.1))
  | inr i =>
    rw [show z = toLex (Sum.inr i) from congrArg toLex hz]
    simp only [spanToCospanDual, cospanToSpanDual, ofLex_toLex, Fin.rev_rev]

lemma span_cospan_dual (n : ℕ) (z : Fin (n + 1) ⊕ₗ CospanPoset) :
    spanToCospanDual n (cospanToSpanDual n z) = z := by
  cases hz : ofLex z with
  | inl i =>
    rw [show z = toLex (Sum.inl i) from congrArg toLex hz]
    simp only [cospanToSpanDual, spanToCospanDual, ofLex_toLex, Fin.rev_rev]
  | inr s =>
    rw [show z = toLex (Sum.inr s) from congrArg toLex hz]
    simp only [cospanToSpanDual, spanToCospanDual, ofLex_toLex]
    exact congrArg (fun p : CospanPoset => (toLex (Sum.inr p) : Fin (n + 1) ⊕ₗ CospanPoset))
      (Subtype.ext (dualSq_invol s.1))

/-- Contravariant reversal of a poset simplex along an antitone map `φ : P → Q`. -/
def revPosetSimplex {P Q : Type} [Preorder P] [Preorder Q]
    (φ : P → Q) (hφ : ∀ {x y : P}, x ≤ y → φ y ≤ φ x) {d : ℕ}
    (s : (posetNerve.{u} P) _⦋d⦌) : (posetNerve.{u} Q) _⦋d⦌ where
  obj k := ULift.up (φ (s.obj k.rev).down)
  map f := homOfLE (hφ (ulift_le (s.map (homOfLE (Fin.rev_le_rev.mpr (leOfHom f))))))

/-- Reversal of a simplicial ordering map `θ : ⦋d₁⦌ ⟶ ⦋d₂⦌`. -/
def revSimplexHom {d1 d2 : ℕ} (θ : (⦋d1⦌ : SimplexCategory) ⟶ ⦋d2⦌) :
    (⦋d1⦌ : SimplexCategory) ⟶ ⦋d2⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun k => (θ.toOrderHom k.rev).rev,
      fun _ _ h => Fin.rev_le_rev.mpr (θ.toOrderHom.monotone (Fin.rev_le_rev.mpr h))⟩

/-- Dualize any morphism `posetNerve Q ⟶ C0` along an antitone map `φ : P → Q`. -/
noncomputable def dualPosetMap {P Q : Type} [Preorder P] [Preorder Q]
    (φ : P → Q) (hφ : ∀ {x y : P}, x ≤ y → φ y ≤ φ x)
    (f : posetNerve.{u} Q ⟶ C0.{u}) : posetNerve.{u} P ⟶ C0.{u} where
  app m := TypeCat.ofHom fun s =>
    dualSimplex (d := m.unop.len)
      (f.app (Opposite.op ⦋m.unop.len⦌) (revPosetSimplex φ hφ s))
  naturality m1 m2 θ := by
    induction m1 using Opposite.rec with
    | op m1 =>
      induction m2 using Opposite.rec with
      | op m2 =>
        induction m1 using SimplexCategory.rec with
        | _ d1 =>
          induction m2 using SimplexCategory.rec with
          | _ d2 =>
            ext s
            have hnat := NatTrans.naturality_apply f (revSimplexHom θ.unop).op
              (revPosetSimplex φ hφ s)
            have harg : (posetNerve.{u} Q).map (revSimplexHom θ.unop).op
                (revPosetSimplex φ hφ s) =
                revPosetSimplex φ hφ ((posetNerve.{u} P).map θ s) :=
              CategoryTheory.Functor.ext
                (fun k => by
                  change ULift.up (φ (s.obj (θ.unop.toOrderHom k.rev).rev.rev).down) =
                    ULift.up (φ (s.obj (θ.unop.toOrderHom k.rev)).down)
                  rw [Fin.rev_rev])
                (fun _ _ _ => Subsingleton.elim _ _)
            change dualSimplex (f.app (Opposite.op ⦋d2⦌)
              (revPosetSimplex φ hφ ((posetNerve.{u} P).map θ s))) = _
            rw [← harg, hnat]
            set A := f.app (Opposite.op ⦋d1⦌) (revPosetSimplex φ hφ s)
            refine composableArrows_ext_fv (fun k =>
              congrArg A.obj (congrArg (fun t => (θ.unop.toOrderHom t).rev) (Fin.rev_rev k)))
              (fun i j hij => ?_)
            dsimp [dualSimplex, revSimplexHom]
            have hc := functor_map_cast A
              (homOfLE (Fin.rev_le_rev.mpr (θ.unop.toOrderHom.monotone
                (Fin.rev_le_rev.mpr (Fin.rev_le_rev.mpr hij)))))
              (homOfLE (Fin.rev_le_rev.mpr (θ.unop.toOrderHom.monotone hij)))
              (congrArg (fun t => (θ.unop.toOrderHom t).rev) (Fin.rev_rev j))
              (congrArg (fun t => (θ.unop.toOrderHom t).rev) (Fin.rev_rev i))
              (Subsingleton.elim _ _)
            have htr := congrArg trHom hc
            simp only [trHom_comp, trHom_eqToHom, Category.assoc] at htr
            exact htr

lemma revSimplex_mem_cospanBdry {n d : ℕ} (s : (spanJoinSSet.{u} n) _⦋d⦌)
    (hs : s ∈ (spanJoinBoundary.{u} n).obj (Opposite.op ⦋d⦌)) :
    revPosetSimplex (spanToCospanDual n) spanToCospanDual_anti s ∈
      (cospanJoinBoundary.{u} n).obj (Opposite.op ⦋d⦌) := by
  obtain ⟨i, hi⟩ := hs
  refine ⟨i.rev, fun k hk => ?_⟩
  have h1 : spanToCospanDual n (s.obj k.rev).down = toLex (Sum.inl i.rev) :=
    congrArg ULift.down hk
  have h2 := congrArg (cospanToSpanDual n) h1
  rw [cospan_span_dual] at h2
  simp only [cospanToSpanDual, ofLex_toLex, Fin.rev_rev] at h2
  exact hi k.rev (ULift.ext _ _ h2)

lemma revSimplex_mem_spanBdry {n d : ℕ} (s : (cospanJoinSSet.{u} n) _⦋d⦌)
    (hs : s ∈ (cospanJoinBoundary.{u} n).obj (Opposite.op ⦋d⦌)) :
    revPosetSimplex (cospanToSpanDual n) cospanToSpanDual_anti s ∈
      (spanJoinBoundary.{u} n).obj (Opposite.op ⦋d⦌) := by
  obtain ⟨i, hi⟩ := hs
  refine ⟨i.rev, fun k hk => ?_⟩
  have h1 : cospanToSpanDual n (s.obj k.rev).down = toLex (Sum.inr i.rev) :=
    congrArg ULift.down hk
  have h2 := congrArg (spanToCospanDual n) h1
  rw [span_cospan_dual] at h2
  simp only [spanToCospanDual, ofLex_toLex, Fin.rev_rev] at h2
  exact hi k.rev (ULift.ext _ _ h2)

/-- Dualize a boundary map `cospanJoinBoundary n ⟶ C0` to `spanJoinBoundary n ⟶ C0`. -/
noncomputable def dualCospanBdryMap {n : ℕ}
    (α : (cospanJoinBoundary.{u} n : SSet.{u}) ⟶ C0.{u}) :
    (spanJoinBoundary.{u} n : SSet.{u}) ⟶ C0.{u} where
  app m := TypeCat.ofHom fun s =>
    dualSimplex (d := m.unop.len)
      (α.app (Opposite.op ⦋m.unop.len⦌)
        ⟨revPosetSimplex (spanToCospanDual n) spanToCospanDual_anti s.1,
          revSimplex_mem_cospanBdry s.1 s.2⟩)
  naturality m1 m2 θ := by
    induction m1 using Opposite.rec with
    | op m1 =>
      induction m2 using Opposite.rec with
      | op m2 =>
        induction m1 using SimplexCategory.rec with
        | _ d1 =>
          induction m2 using SimplexCategory.rec with
          | _ d2 =>
            ext s
            let rs : (cospanJoinBoundary.{u} n : SSet.{u}) _⦋d1⦌ :=
              ⟨revPosetSimplex (spanToCospanDual n) spanToCospanDual_anti s.1,
                revSimplex_mem_cospanBdry s.1 s.2⟩
            have hnat := NatTrans.naturality_apply α (revSimplexHom θ.unop).op rs
            have harg : (cospanJoinBoundary.{u} n : SSet.{u}).map (revSimplexHom θ.unop).op rs =
                ⟨revPosetSimplex (spanToCospanDual n) spanToCospanDual_anti
                  ((spanJoinSSet.{u} n).map θ s.1),
                  revSimplex_mem_cospanBdry _ ((spanJoinBoundary.{u} n).map θ s.2)⟩ :=
              Subtype.ext (CategoryTheory.Functor.ext
                (fun k => by
                  change ULift.up (spanToCospanDual n
                    (s.1.obj (θ.unop.toOrderHom k.rev).rev.rev).down) = _
                  rw [Fin.rev_rev]; rfl)
                (fun _ _ _ => Subsingleton.elim _ _))
            rw [harg] at hnat
            exact (congrArg dualSimplex hnat).trans
              (composableArrows_ext_fv
                (fun k => congrArg (α.app (Opposite.op ⦋d1⦌) rs).obj
                  (congrArg (fun t => (θ.unop.toOrderHom t).rev) (Fin.rev_rev k)))
                (fun i j hij => by
                  dsimp [dualSimplex, revSimplexHom]
                  have hc := functor_map_cast (α.app (Opposite.op ⦋d1⦌) rs)
                    (homOfLE (Fin.rev_le_rev.mpr (θ.unop.toOrderHom.monotone
                      (Fin.rev_le_rev.mpr (Fin.rev_le_rev.mpr hij)))))
                    (homOfLE (Fin.rev_le_rev.mpr (θ.unop.toOrderHom.monotone hij)))
                    (congrArg (fun t => (θ.unop.toOrderHom t).rev) (Fin.rev_rev j))
                    (congrArg (fun t => (θ.unop.toOrderHom t).rev) (Fin.rev_rev i))
                    (Subsingleton.elim _ _)
                  have htr := congrArg trHom hc
                  simp only [trHom_comp, trHom_eqToHom, Category.assoc] at htr
                  exact htr))

/-- Dualize a boundary map `spanJoinBoundary n ⟶ C0` to `cospanJoinBoundary n ⟶ C0`. -/
noncomputable def dualSpanBdryMap {n : ℕ}
    (α : (spanJoinBoundary.{u} n : SSet.{u}) ⟶ C0.{u}) :
    (cospanJoinBoundary.{u} n : SSet.{u}) ⟶ C0.{u} where
  app m := TypeCat.ofHom fun s =>
    dualSimplex (d := m.unop.len)
      (α.app (Opposite.op ⦋m.unop.len⦌)
        ⟨revPosetSimplex (cospanToSpanDual n) cospanToSpanDual_anti s.1,
          revSimplex_mem_spanBdry s.1 s.2⟩)
  naturality m1 m2 θ := by
    induction m1 using Opposite.rec with
    | op m1 =>
      induction m2 using Opposite.rec with
      | op m2 =>
        induction m1 using SimplexCategory.rec with
        | _ d1 =>
          induction m2 using SimplexCategory.rec with
          | _ d2 =>
            ext s
            let rs : (spanJoinBoundary.{u} n : SSet.{u}) _⦋d1⦌ :=
              ⟨revPosetSimplex (cospanToSpanDual n) cospanToSpanDual_anti s.1,
                revSimplex_mem_spanBdry s.1 s.2⟩
            have hnat := NatTrans.naturality_apply α (revSimplexHom θ.unop).op rs
            have harg : (spanJoinBoundary.{u} n : SSet.{u}).map (revSimplexHom θ.unop).op rs =
                ⟨revPosetSimplex (cospanToSpanDual n) cospanToSpanDual_anti
                  ((cospanJoinSSet.{u} n).map θ s.1),
                  revSimplex_mem_spanBdry _ ((cospanJoinBoundary.{u} n).map θ s.2)⟩ :=
              Subtype.ext (CategoryTheory.Functor.ext
                (fun k => by
                  change ULift.up (cospanToSpanDual n
                    (s.1.obj (θ.unop.toOrderHom k.rev).rev.rev).down) = _
                  rw [Fin.rev_rev]; rfl)
                (fun _ _ _ => Subsingleton.elim _ _))
            rw [harg] at hnat
            exact (congrArg dualSimplex hnat).trans
              (composableArrows_ext_fv
                (fun k => congrArg (α.app (Opposite.op ⦋d1⦌) rs).obj
                  (congrArg (fun t => (θ.unop.toOrderHom t).rev) (Fin.rev_rev k)))
                (fun i j hij => by
                  dsimp [dualSimplex, revSimplexHom]
                  have hc := functor_map_cast (α.app (Opposite.op ⦋d1⦌) rs)
                    (homOfLE (Fin.rev_le_rev.mpr (θ.unop.toOrderHom.monotone
                      (Fin.rev_le_rev.mpr (Fin.rev_le_rev.mpr hij)))))
                    (homOfLE (Fin.rev_le_rev.mpr (θ.unop.toOrderHom.monotone hij)))
                    (congrArg (fun t => (θ.unop.toOrderHom t).rev) (Fin.rev_rev j))
                    (congrArg (fun t => (θ.unop.toOrderHom t).rev) (Fin.rev_rev i))
                    (Subsingleton.elim _ _)
                  have htr := congrArg trHom hc
                  simp only [trHom_comp, trHom_eqToHom, Category.assoc] at htr
                  exact htr))

/-- Canonical lift of `squareToCospanJoin (n + 1)` into `cospanJoinBoundary (n + 1)`. -/
noncomputable def squareToCospanJoinLift (n : ℕ) :
    squareSSet.{u} ⟶ (cospanJoinBoundary.{u} (n + 1) : SSet.{u}) where
  app m := TypeCat.ofHom fun s =>
    ⟨(squareToCospanJoin.{u} (n + 1)).app m s, ⟨0, fun k hk => by
      have h1 : squareToCospanJoinFun (n + 1) (s.obj k).down = toLex (Sum.inl 0) :=
        congrArg ULift.down hk
      simp only [squareToCospanJoinFun] at h1
      split_ifs at h1 with hp
      · have hv := congrArg Fin.val (Sum.inl.inj (congrArg ofLex h1))
        simp [Fin.last] at hv
      · exact nomatch congrArg ofLex h1⟩⟩
  naturality _ _ _ := by ext; rfl

lemma squareToCospanJoinLift_comm (n : ℕ) :
    squareToCospanJoinLift.{u} n ≫ (cospanJoinBoundary.{u} (n + 1)).ι =
      squareToCospanJoin.{u} (n + 1) := by
  ext m s; rfl

lemma spanToCospan_square (n : ℕ) (p : SquarePoset) :
    spanToCospanDual n (squareToSpanJoinFun n p) = squareToCospanJoinFun n (dualSq p) := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

lemma cospanToSpan_square (n : ℕ) (p : SquarePoset) :
    cospanToSpanDual n (squareToCospanJoinFun n p) = squareToSpanJoinFun n (dualSq p) := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [cospanToSpanDual, squareToCospanJoinFun, squareToSpanJoinFun, dualSq, Fin.rev]

lemma trHom_sandwich {x1 x2 y1 y2 z1 z2 : FV.{u}} (f : x2 ⟶ y2) (g : z1 ⟶ z2)
    (h1 : x1 = x2) (h2 : y2 = y1) (h3 : y2 = z1) (h4 : z2 = x2)
    (hf : trHom f = eqToHom h3 ≫ g ≫ eqToHom h4) (ka : y1 = z1) (kb : z2 = x1) :
    trHom (eqToHom h1 ≫ f ≫ eqToHom h2) = eqToHom ka ≫ g ≫ eqToHom kb := by
  cases h1; cases h2; cases h3; cases h4; exact hf

lemma dualPosetMap_mkSquare {a b c d : FV.{u}}
    (g : a ⟶ b) (w : a ⟶ c) (ib : b ⟶ d) (ic : c ⟶ d) (hcomm : g ≫ ib = w ≫ ic)
    (hcomm' : trHom ib ≫ trHom g = trHom ic ≫ trHom w) :
    dualPosetMap dualSq dualSq_anti (mkSquare g w ib ic hcomm) =
      mkSquare (trHom ib) (trHom ic) (trHom g) (trHom w) hcomm' := by
  refine NatTrans.ext (funext fun m => ?_)
  induction m using Opposite.rec with
  | op m =>
    induction m using SimplexCategory.rec with
    | _ l =>
      ext s
      let F1 := mkSquareFunctor g w ib ic hcomm
      let F2 := mkSquareFunctor (trHom ib) (trHom ic) (trHom g) (trHom w) hcomm'
      have hobj_eq : ∀ q : SquarePoset, F1.obj (ULift.up (dualSq q)) = F2.obj (ULift.up q) := by
        rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
      have hmap_eq : ∀ (q1 q2 : SquarePoset) (hq : q1 ≤ q2),
          trHom (F1.map (homOfLE (show dualSq q2 ≤ dualSq q1 from dualSq_anti hq))) =
            eqToHom (hobj_eq q1) ≫ F2.map (homOfLE (show q1 ≤ q2 from hq)) ≫
              eqToHom (hobj_eq q2).symm := by
        rintro ⟨i1, j1⟩ ⟨i2, j2⟩ hq
        fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2
        all_goals
          first
            | exact absurd hq.1 (Nat.not_succ_le_zero 0)
            | exact absurd hq.2 (Nat.not_succ_le_zero 0)
            | (refine (?_ : trHom _ = _).trans
                 ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
               first
                 | exact trHom_id _
                 | rfl
                 | exact trHom_comp g ib)
      refine composableArrows_ext_fv (fun k => ?_) (fun k1 k2 hk => ?_)
      · change F1.obj (ULift.up (dualSq (s.obj k.rev.rev).down)) = F2.obj (s.obj k)
        rw [Fin.rev_rev]; exact hobj_eq (s.obj k).down
      · have hle : (s.obj k1).down ≤ (s.obj k2).down := ulift_le (s.map (homOfLE hk))
        have hstep := hmap_eq (s.obj k1).down (s.obj k2).down hle
        change trHom (F1.map (homOfLE (dualSq_anti (ulift_le (s.map (homOfLE
          (Fin.rev_le_rev.mpr (Fin.rev_le_rev.mpr hk)))))))) = _
        have harg : F1.map (homOfLE (dualSq_anti (ulift_le (s.map (homOfLE
            (Fin.rev_le_rev.mpr (Fin.rev_le_rev.mpr hk))))))) =
            eqToHom (congrArg (fun t => F1.obj (ULift.up (dualSq (s.obj t).down)))
              (Fin.rev_rev k2)) ≫
            F1.map (homOfLE (show dualSq (s.obj k2).down ≤ dualSq (s.obj k1).down from
              dualSq_anti hle)) ≫
            eqToHom (congrArg (fun t => F1.obj (ULift.up (dualSq (s.obj t).down)))
              (Fin.rev_rev k1).symm) := by
          exact functor_map_cast F1 _ _
            (congrArg (fun t => ULift.up (dualSq (s.obj t).down)) (Fin.rev_rev k2))
            (congrArg (fun t => ULift.up (dualSq (s.obj t).down)) (Fin.rev_rev k1))
            (Subsingleton.elim _ _)
        exact (congrArg trHom harg).trans (trHom_sandwich _ _ _ _ _ _ hstep _ _)

lemma isPullbackSquare_iff_pushout_dual {a b c d : FV.{u}}
    (g : a ⟶ b) (w : a ⟶ c) (ib : b ⟶ d) (ic : c ⟶ d) (hcomm : g ≫ ib = w ≫ ic)
    (hcomm' : trHom ib ≫ trHom g = trHom ic ≫ trHom w) :
    IsPullbackSquare C0.{u} (mkSquare g w ib ic hcomm) ↔
      IsPushoutSquare C0.{u} (mkSquare (trHom ib) (trHom ic) (trHom g) (trHom w) hcomm') := by
  constructor
  · intro hpb n α hα
    let α' := dualSpanBdryMap α
    obtain ⟨β', hβ'⟩ := hpb n α' (fun ι₁ hι₁ => by
      have heq : ι₁ = squareToCospanJoinLift.{u} n := by
        rw [← cancel_mono (cospanJoinBoundary.{u} (n + 1)).ι, hι₁, squareToCospanJoinLift_comm]
      subst heq
      have h0 : squareToSpanJoinLift.{u} n ≫ α =
          mkSquare (trHom ib) (trHom ic) (trHom g) (trHom w) hcomm' :=
        hα _ (squareToSpanJoinLift_comm n)
      have hdual : squareToCospanJoinLift.{u} n ≫ α' =
          dualPosetMap dualSq dualSq_anti (squareToSpanJoinLift.{u} n ≫ α) := by
        refine NatTrans.ext (funext fun m => ?_)
        induction m using Opposite.rec with
        | op m =>
          induction m using SimplexCategory.rec with
          | _ l =>
            ext s
            change dualSimplex (α.app (Opposite.op ⦋l⦌) _) =
              dualSimplex (α.app (Opposite.op ⦋l⦌) _)
            congr 2
            apply Subtype.ext
            refine CategoryTheory.Functor.ext (fun k => ULift.ext _ _ ?_)
              (fun _ _ _ => Subsingleton.elim _ _)
            exact cospanToSpan_square (n + 1) (s.obj k.rev).down
      have hcomm'' : trHom (trHom g) ≫ trHom (trHom ib) =
          trHom (trHom w) ≫ trHom (trHom ic) := by simpa using hcomm
      rw [hdual, h0,
        dualPosetMap_mkSquare (trHom ib) (trHom ic) (trHom g) (trHom w) hcomm' hcomm'']
      congr 1 <;> simp only [trHom_trHom])
    refine ⟨dualPosetMap (spanToCospanDual (n + 1)) spanToCospanDual_anti β', ?_⟩
    refine NatTrans.ext (funext fun m => ?_)
    induction m using Opposite.rec with
    | op m =>
      induction m using SimplexCategory.rec with
      | _ l =>
        ext s
        let rs : (cospanJoinBoundary.{u} (n + 1) : SSet.{u}) _⦋l⦌ :=
          ⟨revPosetSimplex (spanToCospanDual (n + 1)) spanToCospanDual_anti s.1,
            revSimplex_mem_cospanBdry s.1 s.2⟩
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hβ' (Opposite.op ⦋l⦌)) rs
        change dualSimplex (β'.app (Opposite.op ⦋l⦌) rs.1) = α.app (Opposite.op ⦋l⦌) s
        change β'.app (Opposite.op ⦋l⦌) rs.1 = α'.app (Opposite.op ⦋l⦌) rs at h1
        rw [h1]
        change dualSimplex (dualSimplex (α.app (Opposite.op ⦋l⦌) _)) = _
        rw [dualSimplex_dualSimplex]
        congr 1
        apply Subtype.ext
        refine CategoryTheory.Functor.ext (fun k => ULift.ext _ _ ?_)
          (fun _ _ _ => Subsingleton.elim _ _)
        change cospanToSpanDual (n + 1) (spanToCospanDual (n + 1) (s.1.obj k.rev.rev).down) = _
        rw [cospan_span_dual, Fin.rev_rev]
  · intro hpo n α hα
    let α' := dualCospanBdryMap α
    obtain ⟨β', hβ'⟩ := hpo n α' (fun ι₀ hι₀ => by
      have heq : ι₀ = squareToSpanJoinLift.{u} n := by
        rw [← cancel_mono (spanJoinBoundary.{u} (n + 1)).ι, hι₀, squareToSpanJoinLift_comm]
      subst heq
      have h0 : squareToCospanJoinLift.{u} n ≫ α = mkSquare g w ib ic hcomm :=
        hα _ (squareToCospanJoinLift_comm n)
      have hdual : squareToSpanJoinLift.{u} n ≫ α' =
          dualPosetMap dualSq dualSq_anti (squareToCospanJoinLift.{u} n ≫ α) := by
        refine NatTrans.ext (funext fun m => ?_)
        induction m using Opposite.rec with
        | op m =>
          induction m using SimplexCategory.rec with
          | _ l =>
            ext s
            change dualSimplex (α.app (Opposite.op ⦋l⦌) _) =
              dualSimplex (α.app (Opposite.op ⦋l⦌) _)
            congr 2
            apply Subtype.ext
            refine CategoryTheory.Functor.ext (fun k => ULift.ext _ _ ?_)
              (fun _ _ _ => Subsingleton.elim _ _)
            exact spanToCospan_square (n + 1) (s.obj k.rev).down
      rw [hdual, h0, dualPosetMap_mkSquare g w ib ic hcomm hcomm'])
    refine ⟨dualPosetMap (cospanToSpanDual (n + 1)) cospanToSpanDual_anti β', ?_⟩
    refine NatTrans.ext (funext fun m => ?_)
    induction m using Opposite.rec with
    | op m =>
      induction m using SimplexCategory.rec with
      | _ l =>
        ext s
        let rs : (spanJoinBoundary.{u} (n + 1) : SSet.{u}) _⦋l⦌ :=
          ⟨revPosetSimplex (cospanToSpanDual (n + 1)) cospanToSpanDual_anti s.1,
            revSimplex_mem_spanBdry s.1 s.2⟩
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hβ' (Opposite.op ⦋l⦌)) rs
        change dualSimplex (β'.app (Opposite.op ⦋l⦌) rs.1) = α.app (Opposite.op ⦋l⦌) s
        change β'.app (Opposite.op ⦋l⦌) rs.1 = α'.app (Opposite.op ⦋l⦌) rs at h1
        rw [h1]
        change dualSimplex (dualSimplex (α.app (Opposite.op ⦋l⦌) _)) = _
        rw [dualSimplex_dualSimplex]
        congr 1
        apply Subtype.ext
        refine CategoryTheory.Functor.ext (fun k => ULift.ext _ _ ?_)
          (fun _ _ _ => Subsingleton.elim _ _)
        change spanToCospanDual (n + 1) (cospanToSpanDual (n + 1) (s.1.obj k.rev.rev).down) = _
        rw [span_cospan_dual, Fin.rev_rev]

lemma isPullbackSquare_iff_isFVPullback {a b c d : FV.{u}}
    (g : a ⟶ b) (w : a ⟶ c) (ib : b ⟶ d) (ic : c ⟶ d) (hcomm : g ≫ ib = w ≫ ic) :
    IsPullbackSquare C0.{u} (mkSquare g w ib ic hcomm) ↔ IsFVPullback g w ib ic := by
  have hcomm' : trHom ib ≫ trHom g = trHom ic ≫ trHom w := by
    simpa using congrArg trHom hcomm
  rw [isPullbackSquare_iff_pushout_dual g w ib ic hcomm hcomm',
      isFVPullback_iff_tr_pushout]
  exact ⟨isFVPushout_of_isPushoutSquare hcomm', isPushoutSquare_of_isFVPushout⟩

/-! ### 7. Linear-algebraic verification of all axioms of `IsExactInftyCategory C0 M0 E0` -/

lemma fv_pushout_exists {a b c : FV.{u}} (g : a ⟶ b) (w : a ⟶ c) :
    ∃ (d : FV.{u}) (ib : b ⟶ d) (ic : c ⟶ d), IsFVPushout g w ib ic := by
  let S : Submodule (ZMod 2) (Vec b.dim × Vec c.dim) :=
    LinearMap.range (g.down.prod (-w.down))
  let Q := (Vec b.dim × Vec c.dim) ⧸ S
  let n : ℕ := Module.finrank (ZMod 2) Q
  let e : Q ≃ₗ[ZMod 2] Vec n := (Module.finBasis (ZMod 2) Q).equivFun
  let ib : b ⟶ (⟨n⟩ : FV.{u}) :=
    ULift.up (e.toLinearMap.comp (S.mkQ.comp (LinearMap.inl (ZMod 2) (Vec b.dim) (Vec c.dim))))
  let ic : c ⟶ (⟨n⟩ : FV.{u}) :=
    ULift.up (e.toLinearMap.comp (S.mkQ.comp (LinearMap.inr (ZMod 2) (Vec b.dim) (Vec c.dim))))
  have hcomm : g ≫ ib = w ≫ ic := by
    refine fv_hom_ext (LinearMap.ext fun x => ?_)
    change e (S.mkQ (g.down x, 0)) = e (S.mkQ (0, w.down x))
    apply congrArg e
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨x, by simp⟩
  refine ⟨⟨n⟩, ib, ic, hcomm, ?_, ?_⟩
  · intro t jb jc hj
    let φ : Vec b.dim × Vec c.dim →ₗ[ZMod 2] Vec t.dim := jb.down.coprod jc.down
    have hker : S ≤ LinearMap.ker φ := by
      rintro _ ⟨x, rfl⟩
      have hx : jb.down (g.down x) = jc.down (w.down x) :=
        congrArg (fun k => k.down x) hj
      simp [φ, hx]
    let ψ : Q →ₗ[ZMod 2] Vec t.dim := S.liftQ φ hker
    refine ⟨ULift.up (ψ.comp e.symm.toLinearMap), ?_, ?_⟩
    · refine fv_hom_ext (LinearMap.ext fun y => ?_)
      change ψ (e.symm (e (S.mkQ (y, 0)))) = jb.down y
      rw [LinearEquiv.symm_apply_apply]
      change jb.down y + jc.down 0 = jb.down y
      rw [map_zero, add_zero]
    · refine fv_hom_ext (LinearMap.ext fun z => ?_)
      change ψ (e.symm (e (S.mkQ (0, z)))) = jc.down z
      rw [LinearEquiv.symm_apply_apply]
      change jb.down 0 + jc.down z = jc.down z
      rw [map_zero, zero_add]
  · intro t h1 h2 hb hc
    refine fv_hom_ext (LinearMap.ext fun v => ?_)
    obtain ⟨⟨y, z⟩, hyz⟩ := S.mkQ_surjective (e.symm v)
    have hv : v = ib.down y + ic.down z := by
      have h1' : e (S.mkQ (y, z)) = v := by rw [hyz, e.apply_symm_apply]
      rw [← h1']
      have hpair : ((y, z) : Vec b.dim × Vec c.dim) = (y, 0) + (0, z) := by simp
      rw [hpair, map_add, map_add]
      rfl
    rw [hv, map_add, map_add,
        show h1.down (ib.down y) = h2.down (ib.down y) from congrArg (fun k => k.down y) hb,
        show h1.down (ic.down z) = h2.down (ic.down z) from congrArg (fun k => k.down z) hc]

lemma fv_pullback_exists {b c d : FV.{u}} (ib : b ⟶ d) (ic : c ⟶ d) :
    ∃ (a : FV.{u}) (g : a ⟶ b) (w : a ⟶ c), IsFVPullback g w ib ic := by
  obtain ⟨a, tg, tw, hpo⟩ := fv_pushout_exists (trHom ib) (trHom ic)
  refine ⟨a, trHom tg, trHom tw, (isFVPullback_iff_tr_pushout _ _ _ _).mpr ?_⟩
  simpa using hpo

lemma fv_left_inv_of_injective {a b : FV.{u}} {g : a ⟶ b} (hg : Function.Injective g.down) :
    ∃ r : b ⟶ a, g ≫ r = 𝟙 a := by
  obtain ⟨r, hr⟩ := g.down.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  exact ⟨ULift.up r, fv_hom_ext hr⟩

lemma fv_right_inv_of_surjective {a b : FV.{u}} {f : a ⟶ b} (hf : Function.Surjective f.down) :
    ∃ s : b ⟶ a, s ≫ f = 𝟙 b := by
  obtain ⟨s, hs⟩ := f.down.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  exact ⟨ULift.up s, fv_hom_ext hs⟩

lemma fv_pushout_mono {a b c d : FV.{u}} {g : a ⟶ b} {w : a ⟶ c} {ib : b ⟶ d} {ic : c ⟶ d}
    (hg : Function.Injective g.down) (hpo : IsFVPushout g w ib ic) :
    Function.Injective ic.down := by
  obtain ⟨r, hr⟩ := fv_left_inv_of_injective hg
  obtain ⟨h, _, hhc⟩ := hpo.desc (r ≫ w) (𝟙 c) (by rw [← Category.assoc, hr, Category.id_comp,
    Category.comp_id])
  intro z1 z2 hz
  have h1 : h.down (ic.down z1) = z1 := congrArg (fun k => k.down z1) hhc
  have h2 : h.down (ic.down z2) = z2 := congrArg (fun k => k.down z2) hhc
  rw [← h1, ← h2, hz]

lemma fv_pullback_epi {a b c d : FV.{u}} {g : a ⟶ b} {w : a ⟶ c} {ib : b ⟶ d} {ic : c ⟶ d}
    (hib : Function.Surjective ib.down) (hpb : IsFVPullback g w ib ic) :
    Function.Surjective w.down := by
  obtain ⟨s, hs⟩ := fv_right_inv_of_surjective hib
  obtain ⟨h, _, hhw⟩ := hpb.lift (ic ≫ s) (𝟙 c) (by rw [Category.assoc, hs, Category.comp_id,
    Category.id_comp])
  exact fun z => ⟨h.down z, congrArg (fun k => k.down z) hhw⟩

lemma fv_cocart_to_cart {a b c d : FV.{u}} {g : a ⟶ b} {w : a ⟶ c} {ib : b ⟶ d} {ic : c ⟶ d}
    (hc : c.dim = 0) (hg : Function.Injective g.down) (hpo : IsFVPushout g w ib ic) :
    Function.Surjective ib.down ∧ IsFVPullback g w ib ic := by
  have hc0 : c = ⟨0⟩ := by cases c; subst hc; rfl
  subst hc0
  have hsurj : Function.Surjective ib.down := by
    let Q := Vec d.dim ⧸ LinearMap.range ib.down
    let n := Module.finrank (ZMod 2) Q
    let e : Q ≃ₗ[ZMod 2] Vec n := (Module.finBasis (ZMod 2) Q).equivFun
    let π : d ⟶ (⟨n⟩ : FV.{u}) := ULift.up (e.toLinearMap.comp (LinearMap.range ib.down).mkQ)
    have hπb : ib ≫ π = ib ≫ ULift.up 0 := by
      refine fv_hom_ext (LinearMap.ext fun y => ?_)
      change e ((LinearMap.range ib.down).mkQ (ib.down y)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (LinearMap.range ib.down)).mpr ⟨y,
        rfl⟩, map_zero]
    have hπ0 : π = ULift.up 0 := hpo.uniq hπb (fv_from_zero_eq _ _)
    intro z
    have hz : e ((LinearMap.range ib.down).mkQ z) = 0 := congrArg (fun k => k.down z) hπ0
    exact (Submodule.Quotient.mk_eq_zero _).mp (e.injective (hz.trans (map_zero e).symm))
  refine ⟨hsurj, hpo.comm, ?_, ?_⟩
  · intro t kg kw hk
    let Q := Vec b.dim ⧸ LinearMap.range g.down
    let n := Module.finrank (ZMod 2) Q
    let e : Q ≃ₗ[ZMod 2] Vec n := (Module.finBasis (ZMod 2) Q).equivFun
    let qg : b ⟶ (⟨n⟩ : FV.{u}) := ULift.up (e.toLinearMap.comp (LinearMap.range g.down).mkQ)
    have hqg : g ≫ qg = w ≫ ULift.up 0 := by
      refine fv_hom_ext (LinearMap.ext fun x => ?_)
      change e ((LinearMap.range g.down).mkQ (g.down x)) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (LinearMap.range g.down)).mpr ⟨x,
        rfl⟩, map_zero]
    obtain ⟨u, hub, _⟩ := hpo.desc qg (ULift.up 0) hqg
    obtain ⟨r, hr⟩ := fv_left_inv_of_injective hg
    refine ⟨kg ≫ r, ?_, fv_to_zero_eq _ _⟩
    refine fv_hom_ext (LinearMap.ext fun v => ?_)
    have hib0 : ib.down (kg.down v) = 0 := by
      have h1 : ib.down (kg.down v) = ic.down (kw.down v) := congrArg (fun k => k.down v) hk
      have hkw : kw.down v = 0 := Subsingleton.elim _ _
      rw [h1, hkw, map_zero]
    have hqv : qg.down (kg.down v) = 0 := by
      have h1 : u.down (ib.down (kg.down v)) = qg.down (kg.down v) :=
        congrArg (fun k => k.down (kg.down v)) hub
      rw [← h1, hib0, map_zero]
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp
      (e.injective (hqv.trans (map_zero e).symm))
    change g.down (r.down (kg.down v)) = kg.down v
    rw [← hx, show r.down (g.down x) = x from congrArg (fun k => k.down x) hr]
  · intro t h1 h2 hb _
    refine fv_hom_ext (LinearMap.ext fun v => ?_)
    exact hg (congrArg (fun k => k.down v) hb)

lemma fv_cart_to_cocart {a b c d : FV.{u}} {g : a ⟶ b} {w : a ⟶ c} {ib : b ⟶ d} {ic : c ⟶ d}
    (hc : c.dim = 0) (hib : Function.Surjective ib.down) (hpb : IsFVPullback g w ib ic) :
    Function.Injective g.down ∧ IsFVPushout g w ib ic := by
  have hc0 : c = ⟨0⟩ := by cases c; subst hc; rfl
  subst hc0
  have hinj : Function.Injective g.down := by
    intro x1 x2 hx
    let f1 : (⟨1⟩ : FV.{u}) ⟶ a := ULift.up
      { toFun := fun r => r 0 • x1
        map_add' := fun r1 r2 => by simp [add_smul]
        map_smul' := fun r s => by simp [mul_smul] }
    let f2 : (⟨1⟩ : FV.{u}) ⟶ a := ULift.up
      { toFun := fun r => r 0 • x2
        map_add' := fun r1 r2 => by simp [add_smul]
        map_smul' := fun r s => by simp [mul_smul] }
    have hf : f1 = f2 := hpb.uniq
      (by refine fv_hom_ext (LinearMap.ext fun r => ?_)
          change g.down (r 0 • x1) = g.down (r 0 • x2)
          rw [map_smul, map_smul, hx])
      (fv_to_zero_eq _ _)
    simpa [f1, f2] using congrArg (fun k => k.down (fun _ => 1)) hf
  refine ⟨hinj, hpb.comm, ?_, ?_⟩
  · intro t jb jc hj
    obtain ⟨s, hs⟩ := fv_right_inv_of_surjective hib
    refine ⟨s ≫ jb, ?_, fv_from_zero_eq _ _⟩
    refine fv_hom_ext (LinearMap.ext fun y => ?_)
    set diff : Vec b.dim := s.down (ib.down y) - y
    have hdiff : ib.down diff = 0 := by
      simp only [diff, map_sub, sub_eq_zero]
      exact congrArg (fun k => k.down (ib.down y)) hs
    let kd : (⟨1⟩ : FV.{u}) ⟶ b := ULift.up
      { toFun := fun r => r 0 • diff
        map_add' := fun r1 r2 => by simp [add_smul]
        map_smul' := fun r q => by simp [mul_smul] }
    obtain ⟨l, hl, _⟩ := hpb.lift kd (ULift.up 0) (by
      refine fv_hom_ext (LinearMap.ext fun r => ?_)
      change ib.down (r 0 • diff) = ic.down 0
      rw [map_zero]
      rw [map_smul, hdiff, smul_zero])
    have hgd : g.down (l.down (fun _ => 1)) = diff := by
      have h1 : g.down (l.down (fun _ => 1)) = kd.down (fun _ => 1) :=
        congrArg (fun k => k.down (fun _ => 1)) hl
      exact h1.trans (one_smul (ZMod 2) diff)
    have hjdiff : jb.down diff = 0 := by
      rw [← hgd]
      have h1 : jb.down (g.down (l.down (fun _ => 1))) =
          jc.down (w.down (l.down (fun _ => 1))) :=
        congrArg (fun k => k.down (l.down (fun _ => 1))) hj
      have hw0 : w.down (l.down (fun _ => 1)) = 0 := Subsingleton.elim _ _
      rw [h1, hw0, map_zero]
    exact sub_eq_zero.mp (by simpa [diff, map_sub] using hjdiff)
  · intro t h1 h2 hb _
    refine fv_hom_ext (LinearMap.ext fun z => ?_)
    obtain ⟨y, rfl⟩ := hib z
    exact congrArg (fun k => k.down y) hb

lemma exactInfty_C0 : IsExactInftyCategory C0.{u} M0.{u} E0.{u} where
  pointed := ⟨zeroObj0.{u}, isZero_zeroObj0.{u}⟩
  subM := subM0.{u}
  subE := subE0.{u}
  memM_obj := memM0_obj.{u}
  memE_obj := memE0_obj.{u}
  memM_equiv := memM0_equiv.{u}
  memE_equiv := memE0_equiv.{u}
  pushout_exists := fun p _ => by
    let B : spanSSet.{u}.Subcomplex := ⊤
    let α : (B : SSet.{u}) ⟶ C0.{u} := B.ι ≫ p
    let s00 : SpanPoset := ⟨(0, 0), fun h => Fin.zero_ne_one (congrArg Prod.fst h)⟩
    let s01 : SpanPoset := ⟨(0, 1), fun h => Fin.zero_ne_one (congrArg Prod.fst h)⟩
    let s10 : SpanPoset := ⟨(1, 0), fun h => Fin.zero_ne_one (congrArg Prod.snd h)⟩
    have hs01 : s00 ≤ s01 := ⟨le_rfl, Fin.zero_le _⟩
    have hs10 : s00 ≤ s10 := ⟨Fin.zero_le _, le_rfl⟩
    let a := subVert α s00 trivial
    let b := subVert α s01 trivial
    let c := subVert α s10 trivial
    let g : a ⟶ b := subEdge α hs01 trivial trivial trivial
    let w : a ⟶ c := subEdge α hs10 trivial trivial trivial
    obtain ⟨d, ib, ic, hpo⟩ := fv_pushout_exists g w
    refine ⟨mkSquare g w ib ic hpo.comm, ?_, isPushoutSquare_of_isFVPushout hpo⟩
    have h1 : B.ι ≫ (spanToSquare.{u} ≫ mkSquare g w ib ic hpo.comm) = α := by
      let incS : ULift.{u} SpanPoset ⥤ ULift.{u} SquarePoset :=
        { obj := fun x => ULift.up x.down.1
          map := fun f => homOfLE (ulift_le f) }
      have hfn : spanToSquare.{u} ≫ mkSquare g w ib ic hpo.comm =
          nerveMap (incS ⋙ mkSquareFunctor g w ib ic hpo.comm) := by
        ext m s; rfl
      rw [hfn]
      refine subcomplex_nerveMap_eq α _
        (fun x _ => by
          rcases x with ⟨⟨i, j⟩, hx⟩
          fin_cases i <;> fin_cases j
          · rfl
          · rfl
          · rfl
          · exact absurd rfl hx)
        (fun {x y} h _ _ _ => ?_)
      rcases x with ⟨⟨i1, j1⟩, hx⟩; rcases y with ⟨⟨i2, j2⟩, hy⟩
      fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2
      all_goals
        first
          | exact absurd rfl hx
          | exact absurd rfl hy
          | exact absurd h.1 (Nat.not_succ_le_zero 0)
          | exact absurd h.2 (Nat.not_succ_le_zero 0)
          | exact (subEdge_refl α _ trivial trivial).symm
          | rfl
    refine NatTrans.ext (funext fun m => ?_)
    ext s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 m) ⟨s, trivial⟩
  pushout_memM := fun σ htop hpo => by
    rw [memM0_edge_iff] at htop ⊢
    obtain ⟨a, b, c, d, g, w, ib, ic, hcomm, hσ, _, _, _, _, hginj, hicinj, _, _⟩ :=
      square_eq_mkSquare σ
    rw [hσ] at hpo
    exact hicinj.mpr (fv_pushout_mono (hginj.mp htop) (isFVPushout_of_isPushoutSquare hcomm hpo))
  pullback_exists := fun q _ => by
    let B : cospanSSet.{u}.Subcomplex := ⊤
    let α : (B : SSet.{u}) ⟶ C0.{u} := B.ι ≫ q
    let t01 : CospanPoset := ⟨(0, 1), fun h => Fin.zero_ne_one (congrArg Prod.snd h).symm⟩
    let t10 : CospanPoset := ⟨(1, 0), fun h => Fin.zero_ne_one (congrArg Prod.fst h).symm⟩
    let t11 : CospanPoset := ⟨(1, 1), fun h => Fin.zero_ne_one (congrArg Prod.fst h).symm⟩
    have ht01 : t01 ≤ t11 := ⟨Fin.zero_le _, le_rfl⟩
    have ht10 : t10 ≤ t11 := ⟨le_rfl, Fin.zero_le _⟩
    let b := subVert α t01 trivial
    let c := subVert α t10 trivial
    let d := subVert α t11 trivial
    let ib : b ⟶ d := subEdge α ht01 trivial trivial trivial
    let ic : c ⟶ d := subEdge α ht10 trivial trivial trivial
    obtain ⟨a, g, w, hpb⟩ := fv_pullback_exists ib ic
    refine ⟨mkSquare g w ib ic hpb.comm, ?_,
      (isPullbackSquare_iff_isFVPullback g w ib ic hpb.comm).mpr hpb⟩
    have h1 : B.ι ≫ (cospanToSquare.{u} ≫ mkSquare g w ib ic hpb.comm) = α := by
      let incC : ULift.{u} CospanPoset ⥤ ULift.{u} SquarePoset :=
        { obj := fun x => ULift.up x.down.1
          map := fun f => homOfLE (ulift_le f) }
      have hfn : cospanToSquare.{u} ≫ mkSquare g w ib ic hpb.comm =
          nerveMap (incC ⋙ mkSquareFunctor g w ib ic hpb.comm) := by
        ext m s; rfl
      rw [hfn]
      refine subcomplex_nerveMap_eq α _
        (fun x _ => by
          rcases x with ⟨⟨i, j⟩, hx⟩
          fin_cases i <;> fin_cases j
          · exact absurd rfl hx
          · rfl
          · rfl
          · rfl)
        (fun {x y} h _ _ _ => ?_)
      rcases x with ⟨⟨i1, j1⟩, hx⟩; rcases y with ⟨⟨i2, j2⟩, hy⟩
      fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2
      all_goals
        first
          | exact absurd rfl hx
          | exact absurd rfl hy
          | exact absurd h.1 (Nat.not_succ_le_zero 0)
          | exact absurd h.2 (Nat.not_succ_le_zero 0)
          | exact (subEdge_refl α _ trivial trivial).symm
          | rfl
    refine NatTrans.ext (funext fun m => ?_)
    ext s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 m) ⟨s, trivial⟩
  pullback_memE := fun σ hright hpb => by
    rw [memE0_edge_iff] at hright ⊢
    obtain ⟨a, b, c, d, g, w, ib, ic, hcomm, hσ, _, _, _, _, _, _, hibs, hws⟩ :=
      square_eq_mkSquare σ
    rw [hσ, isPullbackSquare_iff_isFVPullback] at hpb
    exact hws.mpr (fv_pullback_epi (hibs.mp hright) hpb)
  cocart_to_cart := fun σ hz htop hpo => by
    rw [memM0_edge_iff] at htop
    rw [memE0_edge_iff]
    obtain ⟨a, b, c, d, g, w, ib, ic, hcomm, hσ, _, _, hc, _, hginj, _, hibs, _⟩ :=
      square_eq_mkSquare σ
    have hcdim : c.dim = 0 := hc ▸ dim_eq_zero_of_isZeroObject hz
    have hpo' : IsFVPushout g w ib ic := isFVPushout_of_isPushoutSquare hcomm (hσ ▸ hpo)
    obtain ⟨hs, hpb⟩ := fv_cocart_to_cart hcdim (hginj.mp htop) hpo'
    exact ⟨hibs.mpr hs, hσ ▸ (isPullbackSquare_iff_isFVPullback g w ib ic hcomm).mpr hpb⟩
  cart_to_cocart := fun σ hz hright hpb => by
    rw [memE0_edge_iff] at hright
    rw [memM0_edge_iff]
    obtain ⟨a, b, c, d, g, w, ib, ic, hcomm, hσ, _, _, hc, _, hginj, _, hibs, _⟩ :=
      square_eq_mkSquare σ
    have hcdim : c.dim = 0 := hc ▸ dim_eq_zero_of_isZeroObject hz
    have hpb' : IsFVPullback g w ib ic :=
      (isPullbackSquare_iff_isFVPullback g w ib ic hcomm).mp (hσ ▸ hpb)
    obtain ⟨hi, hpo⟩ := fv_cart_to_cocart hcdim (hibs.mp hright) hpb'
    exact ⟨hginj.mpr hi, hσ ▸ isPushoutSquare_of_isFVPushout hpo⟩

/-! ### 8. Explicit counterexample refuting `OMA.S_mo_481228.main` -/

/-- Canonical morphism `Δ[1] ⨯ posetNerve P ⟶ C0` induced by a functor on `Fin 2 × P`. -/
noncomputable def arrowDiagramMap {P : Type} [Preorder P]
    (G : ULift.{u} (Fin 2 × P) ⥤ FV.{u}) :
    (Δ[1] : SSet.{u}) ⨯ posetNerve.{u} P ⟶ C0.{u} :=
  prod.map (stdSimplexIsoPosetNerve.{u} 1).hom (𝟙 (posetNerve.{u} P)) ≫
    { app := fun m => TypeCat.ofHom fun pair =>
        { obj := fun k => G.obj (ULift.up
            ((((prod.fst : posetNerve.{u} (Fin 2) ⨯ posetNerve.{u} P ⟶ _).app m pair).obj k).down,
             (((prod.snd : posetNerve.{u} (Fin 2) ⨯ posetNerve.{u} P ⟶ _).app m pair).obj k).down))
          map := fun f => G.map (homOfLE
            ⟨ulift_le (((prod.fst : posetNerve.{u}
              (Fin 2) ⨯ posetNerve.{u} P ⟶ _).app m pair).map f),
             ulift_le (((prod.snd : posetNerve.{u}
               (Fin 2) ⨯ posetNerve.{u} P ⟶ _).app m pair).map f)⟩)
          map_id := fun k => G.map_id _
          map_comp := fun f g => G.map_comp _ _ }
      naturality := fun m1 m2 θ => by
        ext pair
        have h1 := NatTrans.naturality_apply
          (prod.fst : posetNerve.{u} (Fin 2) ⨯ posetNerve.{u} P ⟶ _) θ pair
        have h2 := NatTrans.naturality_apply
          (prod.snd : posetNerve.{u} (Fin 2) ⨯ posetNerve.{u} P ⟶ _) θ pair
        refine composableArrows_ext_fv (fun k => ?_) (fun i j hij => ?_)
        ·
          exact congrArg (fun pq : Fin 2 × P => G.obj (ULift.up pq))
            (Prod.ext (congrArg ULift.down (Functor.congr_obj h1 k))
              (congrArg ULift.down (Functor.congr_obj h2 k)))
        · exact functor_map_cast G _ _
            (congrArg ULift.up (Prod.ext (congrArg ULift.down (Functor.congr_obj h1 i))
              (congrArg ULift.down (Functor.congr_obj h2 i))))
            (congrArg ULift.up (Prod.ext (congrArg ULift.down (Functor.congr_obj h1 j))
              (congrArg ULift.down (Functor.congr_obj h2 j))))
            (Subsingleton.elim _ _) }

/-- First coordinate embedding `F₂ ↪ F₂²`, `x ↦ (x 0, 0)`. -/
def inlF2 : (⟨1⟩ : FV.{u}) ⟶ ⟨2⟩ :=
  ULift.up
    { toFun := fun v i => if i = 0 then v 0 else 0
      map_add' := fun v1 v2 => by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' :=
        fun r v => by ext i; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp }

/-- Second coordinate embedding `F₂ ↪ F₂²`, `x ↦ (0, x 0)`. -/
def inrF2 : (⟨1⟩ : FV.{u}) ⟶ ⟨2⟩ :=
  ULift.up
    { toFun := fun v i => if i = 0 then 0 else v 0
      map_add' := fun v1 v2 => by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' :=
        fun r v => by ext i; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp }

/-- Summation map `F₂² → F₂`, `w ↦ w 0 + w 1` (the induced pushout map, NOT injective). -/
def sumF2 : (⟨2⟩ : FV.{u}) ⟶ ⟨1⟩ :=
  ULift.up
    { toFun := fun w _ => w 0 + w 1
      map_add' := fun w1 w2 => by ext _; simp; ring
      map_smul' := fun r w => by ext _; simp [mul_add] }

lemma isFVPushout_coprod :
    IsFVPushout (ULift.up 0 : (⟨0⟩ : FV.{u}) ⟶ ⟨1⟩) (ULift.up 0 : (⟨0⟩ : FV.{u}) ⟶ ⟨1⟩)
      inlF2.{u} inrF2.{u} := by
  refine ⟨fv_from_zero_eq _ _, ?_, ?_⟩
  · intro t jb jc _
    refine ⟨ULift.up
      { toFun := fun w => w 0 • jb.down (fun _ => 1) + w 1 • jc.down (fun _ => 1)
        map_add' := fun w1 w2 => by simp [add_smul]; abel
        map_smul' := fun r w => by simp [mul_smul, smul_add] }, ?_, ?_⟩
    · refine fv_hom_ext (LinearMap.ext fun v => ?_)
      have hv : v = v 0 • (fun _ : Fin 1 => (1 : ZMod 2)) := by ext i; fin_cases i; simp
      conv_rhs => rw [hv, map_smul]
      change (if (0 : Fin 2) = 0 then v 0 else 0) • jb.down (fun _ => 1) +
        (if (1 : Fin 2) = 0 then v 0 else 0) • jc.down (fun _ => 1) = _
      simp
    · refine fv_hom_ext (LinearMap.ext fun v => ?_)
      have hv : v = v 0 • (fun _ : Fin 1 => (1 : ZMod 2)) := by ext i; fin_cases i; simp
      conv_rhs => rw [hv, map_smul]
      change (if (0 : Fin 2) = 0 then 0 else v 0) • jb.down (fun _ => 1) +
        (if (1 : Fin 2) = 0 then 0 else v 0) • jc.down (fun _ => 1) = _
      simp
  · intro t h1 h2 hb hc
    refine fv_hom_ext (LinearMap.ext fun w => ?_)
    have hw : w = inlF2.{u}.down (fun _ => w 0) + inrF2.{u}.down (fun _ => w 1) := by
      ext i; fin_cases i <;> simp [inlF2, inrF2]
    have hb' : h1.down (inlF2.{u}.down (fun _ => w 0)) =
        h2.down (inlF2.{u}.down (fun _ => w 0)) :=
      congrArg (fun k => k.down (fun _ => w 0)) hb
    have hc' : h1.down (inrF2.{u}.down (fun _ => w 1)) =
        h2.down (inrF2.{u}.down (fun _ => w 1)) :=
      congrArg (fun k => k.down (fun _ => w 1)) hc
    rw [hw, map_add, map_add, hb', hc']

lemma isFVPushout_id :
    IsFVPushout (𝟙 (⟨1⟩ : FV.{u})) (𝟙 (⟨1⟩ : FV.{u})) (𝟙 (⟨1⟩ : FV.{u})) (𝟙 (⟨1⟩ : FV.{u})) :=
  ⟨rfl, fun jb _ h => ⟨jb, Category.id_comp jb, (Category.id_comp jb).trans h⟩,
    fun hb _ => by simpa using hb⟩

/-- Cube functor `Fin 2 × SquarePoset ⥤ FV` from `F₂ ← 0 → F₂` (pushout `F₂²`)
to `F₂ ← F₂ → F₂` (pushout `F₂`). -/
def counterCubeObj (x : Fin 2 × SquarePoset) : FV.{u} :=
  match x with
  | (0, (0, 0)) => ⟨0⟩
  | (0, (1, 1)) => ⟨2⟩
  | _ => ⟨1⟩

/-- Morphism assignment of the counterexample cube functor. -/
def counterCubeHom (x y : Fin 2 × SquarePoset) (h : x ≤ y) :
    counterCubeObj.{u} x ⟶ counterCubeObj.{u} y :=
  match x with
  | (0, (0, 0)) => ULift.up 0
  | (0, (0, 1)) =>
    match y with
    | (0, (0, 0)) => absurd h.2.2 (Nat.not_succ_le_zero 0)
    | (0, (0, 1)) => 𝟙 (⟨1⟩ : FV.{u})
    | (0, (1, 0)) => absurd h.2.2 (Nat.not_succ_le_zero 0)
    | (0, (1, 1)) => inlF2.{u}
    | (1, (0, 0)) => absurd h.2.2 (Nat.not_succ_le_zero 0)
    | (1, (0, 1)) => 𝟙 (⟨1⟩ : FV.{u})
    | (1, (1, 0)) => absurd h.2.2 (Nat.not_succ_le_zero 0)
    | (1, (1, 1)) => 𝟙 (⟨1⟩ : FV.{u})
  | (0, (1, 0)) =>
    match y with
    | (0, (0, 0)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (0, (0, 1)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (0, (1, 0)) => 𝟙 (⟨1⟩ : FV.{u})
    | (0, (1, 1)) => inrF2.{u}
    | (1, (0, 0)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (1, (0, 1)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (1, (1, 0)) => 𝟙 (⟨1⟩ : FV.{u})
    | (1, (1, 1)) => 𝟙 (⟨1⟩ : FV.{u})
  | (0, (1, 1)) =>
    match y with
    | (0, (0, 0)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (0, (0, 1)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (0, (1, 0)) => absurd h.2.2 (Nat.not_succ_le_zero 0)
    | (0, (1, 1)) => 𝟙 (⟨2⟩ : FV.{u})
    | (1, (0, 0)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (1, (0, 1)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (1, (1, 0)) => absurd h.2.2 (Nat.not_succ_le_zero 0)
    | (1, (1, 1)) => sumF2.{u}
  | (1, (0, 0)) =>
    match y with
    | (0, _) => absurd h.1 (Nat.not_succ_le_zero 0)
    | (1, (0, 0)) => 𝟙 (⟨1⟩ : FV.{u})
    | (1, (0, 1)) => 𝟙 (⟨1⟩ : FV.{u})
    | (1, (1, 0)) => 𝟙 (⟨1⟩ : FV.{u})
    | (1, (1, 1)) => 𝟙 (⟨1⟩ : FV.{u})
  | (1, (0, 1)) =>
    match y with
    | (0, _) => absurd h.1 (Nat.not_succ_le_zero 0)
    | (1, (0, 0)) => absurd h.2.2 (Nat.not_succ_le_zero 0)
    | (1, (0, 1)) => 𝟙 (⟨1⟩ : FV.{u})
    | (1, (1, 0)) => absurd h.2.2 (Nat.not_succ_le_zero 0)
    | (1, (1, 1)) => 𝟙 (⟨1⟩ : FV.{u})
  | (1, (1, 0)) =>
    match y with
    | (0, _) => absurd h.1 (Nat.not_succ_le_zero 0)
    | (1, (0, 0)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (1, (0, 1)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (1, (1, 0)) => 𝟙 (⟨1⟩ : FV.{u})
    | (1, (1, 1)) => 𝟙 (⟨1⟩ : FV.{u})
  | (1, (1, 1)) =>
    match y with
    | (0, _) => absurd h.1 (Nat.not_succ_le_zero 0)
    | (1, (0, 0)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (1, (0, 1)) => absurd h.2.1 (Nat.not_succ_le_zero 0)
    | (1, (1, 0)) => absurd h.2.2 (Nat.not_succ_le_zero 0)
    | (1, (1, 1)) => 𝟙 (⟨1⟩ : FV.{u})

lemma inlF2_comp_sumF2 : inlF2.{u} ≫ sumF2.{u} = 𝟙 (⟨1⟩ : FV.{u}) := by
  refine fv_hom_ext (LinearMap.ext fun v => funext fun i => ?_)
  change inlF2.{u}.down v 0 + inlF2.{u}.down v 1 = v i
  fin_cases i; simp [inlF2]

lemma inrF2_comp_sumF2 : inrF2.{u} ≫ sumF2.{u} = 𝟙 (⟨1⟩ : FV.{u}) := by
  refine fv_hom_ext (LinearMap.ext fun v => funext fun i => ?_)
  change inrF2.{u}.down v 0 + inrF2.{u}.down v 1 = v i
  fin_cases i; simp [inrF2]

/-- The assembled cube functor `ULift.{u} (Fin 2 × SquarePoset) ⥤ FV.{u}`. -/
def counterCubeFunctor : ULift.{u} (Fin 2 × SquarePoset) ⥤ FV.{u} :=
  mkPosetFunctor counterCubeObj.{u} (fun {x y} h => counterCubeHom x y h)
    (fun x => by
      rcases x with ⟨ε, i, j⟩
      fin_cases ε <;> fin_cases i <;> fin_cases j
      all_goals
        first
          | rfl
          | exact fv_from_zero_eq _ _)
    (fun {x y z} h1 h2 => by
      rcases x with ⟨e1, i1, j1⟩
      rcases y with ⟨e2, i2, j2⟩
      rcases z with ⟨e3, i3, j3⟩
      fin_cases e1 <;> fin_cases i1 <;> fin_cases j1
      · exact fv_from_zero_eq _ _
      all_goals
        fin_cases e2 <;> fin_cases i2 <;> fin_cases j2
        all_goals
          first
            | exact absurd h1.1 (Nat.not_succ_le_zero 0)
            | exact absurd h1.2.1 (Nat.not_succ_le_zero 0)
            | exact absurd h1.2.2 (Nat.not_succ_le_zero 0)
            | (fin_cases e3 <;> fin_cases i3 <;> fin_cases j3
               all_goals
                 first
                  | exact absurd h2.1 (Nat.not_succ_le_zero 0)
                  | exact absurd h2.2.1 (Nat.not_succ_le_zero 0)
                  | exact absurd h2.2.2 (Nat.not_succ_le_zero 0)
                  | rfl
                  | exact inlF2_comp_sumF2
                  | exact inrF2_comp_sumF2))

lemma endpointIncl_arrowDiagramMap {P : Type} [Preorder P]
    (G : ULift.{u} (Fin 2 × P) ⥤ FV.{u}) (ε : Fin 2) :
    endpointIncl (posetNerve.{u} P) ε ≫ arrowDiagramMap G =
      nerveMap (mkPosetFunctor (fun p => G.obj (ULift.up (ε, p)))
        (fun {p q} h => G.map (homOfLE (show ((ε, p) : Fin 2 × P) ≤ (ε, q) from ⟨le_rfl, h⟩)))
        (fun p => G.map_id (ULift.up (ε, p)))
        (fun {p q r} h1 h2 => (G.map_comp
          (homOfLE (show ((ε, p) : Fin 2 × P) ≤ (ε, q) from ⟨le_rfl, h1⟩))
          (homOfLE (show ((ε, q) : Fin 2 × P) ≤ (ε, r) from ⟨le_rfl, h2⟩))).symm)) := by
  refine NatTrans.ext (funext fun m => ?_)
  induction m using Opposite.rec with
  | op m =>
    ext s
    have hfst : ((endpointIncl (posetNerve.{u} P) ε ≫
        prod.map (stdSimplexIsoPosetNerve.{u} 1).hom (𝟙 _)) ≫ prod.fst).app (Opposite.op m) s =
        ((SSet.stdSimplex.isTerminalObj₀.from (posetNerve.{u} P) ≫
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ε) ≫
          (stdSimplexIsoPosetNerve.{u} 1).hom).app (Opposite.op m) s) := by
      have heq : (endpointIncl (posetNerve.{u} P) ε ≫
          prod.map (stdSimplexIsoPosetNerve.{u} 1).hom (𝟙 (posetNerve.{u} P))) ≫ prod.fst =
          SSet.stdSimplex.isTerminalObj₀.from (posetNerve.{u} P) ≫
            SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ε) ≫
            (stdSimplexIsoPosetNerve.{u} 1).hom := by
        simp only [endpointIncl, Category.assoc, prod.map_fst, prod.lift_fst_assoc]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app heq (Opposite.op m)) s
    have hsnd : ((endpointIncl (posetNerve.{u} P) ε ≫
        prod.map (stdSimplexIsoPosetNerve.{u} 1).hom (𝟙 _)) ≫ prod.snd).app (Opposite.op m) s =
        s := by
      have heq : (endpointIncl (posetNerve.{u} P) ε ≫
          prod.map (stdSimplexIsoPosetNerve.{u} 1).hom (𝟙 (posetNerve.{u} P))) ≫ prod.snd =
          𝟙 (posetNerve.{u} P) := by
        simp only [endpointIncl, Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app heq (Opposite.op m)) s
    refine composableArrows_ext_fv (fun k => ?_) (fun i j hij => ?_)
    ·
      have hk1 : ((((endpointIncl (posetNerve.{u} P) ε ≫
          prod.map (stdSimplexIsoPosetNerve.{u} 1).hom (𝟙 _)) ≫ prod.fst).app
          (Opposite.op m) s).obj k).down = ε := by
        rw [hfst]; rfl
      have hk2 : ((((endpointIncl (posetNerve.{u} P) ε ≫
          prod.map (stdSimplexIsoPosetNerve.{u} 1).hom (𝟙 _)) ≫ prod.snd).app
          (Opposite.op m) s).obj k).down = (s.obj k).down := by
        rw [hsnd]
      exact congrArg (fun pq : Fin 2 × P => G.obj (ULift.up pq)) (Prod.ext hk1 hk2)
    · have hk1 : ∀ t, ((((endpointIncl (posetNerve.{u} P) ε ≫
          prod.map (stdSimplexIsoPosetNerve.{u} 1).hom (𝟙 _)) ≫ prod.fst).app
          (Opposite.op m) s).obj t).down = ε := fun t => by rw [hfst]; rfl
      have hk2 : ∀ t, ((((endpointIncl (posetNerve.{u} P) ε ≫
          prod.map (stdSimplexIsoPosetNerve.{u} 1).hom (𝟙 _)) ≫ prod.snd).app
          (Opposite.op m) s).obj t).down = (s.obj t).down := fun t => by rw [hsnd]
      exact functor_map_cast G _ _
        (congrArg ULift.up (Prod.ext (hk1 i) (hk2 i)))
        (congrArg ULift.up (Prod.ext (hk1 j) (hk2 j)))
        (Subsingleton.elim _ _)

lemma componentEdge_arrowDiagramMap {P : Type} [Preorder P]
    (G : ULift.{u} (Fin 2 × P) ⥤ FV.{u}) (p : P) :
    Function.Injective (componentEdge (arrowDiagramMap G) p).hom.down ↔
      Function.Injective (G.map (homOfLE (show ((0, p) : Fin 2 × P) ≤ (1, p) from
        ⟨Fin.zero_le 1, le_rfl⟩))).down := by
  let ψ : (Δ[1] : SSet.{u}) ⟶ posetNerve.{u} (Fin 2) ⨯ posetNerve.{u} P :=
    prod.lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ posetVertex.{u} p) ≫
      prod.map (stdSimplexIsoPosetNerve.{u} 1).hom (𝟙 (posetNerve.{u} P))
  let id1 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have hfst : ∀ k : Fin 2, (((ψ ≫ prod.fst).app (Opposite.op ⦋1⦌) id1).obj k).down = k := by
    intro k
    have h1 : ψ ≫ prod.fst = (stdSimplexIsoPosetNerve.{u} 1).hom := by
      simp only [ψ, Category.assoc, prod.map_fst, prod.lift_fst_assoc, Category.id_comp]
    rw [h1]
    change (stdSimplex.objEquiv id1).toOrderHom k = k
    simp [id1]
  have hsnd : ∀ k : Fin 2, (((ψ ≫ prod.snd).app (Opposite.op ⦋1⦌) id1).obj k).down = p := by
    intro k
    have h1 : ψ ≫ prod.snd =
        SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ posetVertex.{u} p := by
      simp only [ψ, Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd]
    rw [h1]
    have h2 : SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h2]
    change (((posetVertex.{u} p).app (Opposite.op ⦋1⦌)
      ((SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app (Opposite.op ⦋1⦌) id1)).obj
        k).down = p
    have hnat := NatTrans.naturality_apply (posetVertex.{u} p) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    have harg : (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
        (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app (Opposite.op ⦋1⦌) id1 :=
      stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
    rw [← harg, hnat]
    change (((posetNerve.{u} P).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      (SSet.yonedaEquiv (posetVertex.{u} p))).obj k).down = p
    rw [show SSet.yonedaEquiv (posetVertex.{u} p) = ComposableArrows.mk₀ (ULift.up p) from
      SSet.yonedaEquiv.apply_symm_apply _]
    rfl
  have he0 : (componentEdge (arrowDiagramMap G) p).obj 0 = G.obj (ULift.up (0, p)) :=
    congrArg (fun pq : Fin 2 × P => G.obj (ULift.up pq)) (Prod.ext (hfst 0) (hsnd 0))
  have he1 : (componentEdge (arrowDiagramMap G) p).obj 1 = G.obj (ULift.up (1, p)) :=
    congrArg (fun pq : Fin 2 × P => G.obj (ULift.up pq)) (Prod.ext (hfst 1) (hsnd 1))
  have hhom : (componentEdge (arrowDiagramMap G) p).hom =
      eqToHom he0 ≫ G.map (homOfLE (show ((0, p) : Fin 2 × P) ≤ (1, p) from
        ⟨Fin.zero_le 1, le_rfl⟩)) ≫ eqToHom he1.symm := by
    exact functor_map_cast G _
      (homOfLE (show ((0, p) : Fin 2 × P) ≤ (1, p) from ⟨Fin.zero_le 1, le_rfl⟩))
      (congrArg ULift.up (Prod.ext (hfst 0) (hsnd 0)))
      (congrArg ULift.up (Prod.ext (hfst 1) (hsnd 1)))
      (Subsingleton.elim _ _)
  rw [hhom]
  constructor
  · exact inj_of_conj_eqToHom he0 he1.symm
  · intro hg
    exact (fv_injective_eqToHom he1.symm).comp (hg.comp (fv_injective_eqToHom he0))

lemma sumF2_not_injective : ¬ Function.Injective sumF2.{u}.down := by
  intro hinj
  have heq : sumF2.{u}.down (fun _ => 1) = sumF2.{u}.down 0 := by
    ext i
    change (1 : ZMod 2) + 1 = 0
    exact CharTwo.add_self_eq_zero 1
  have h10 : (1 : ZMod 2) = 0 := congrFun (hinj heq) 0
  exact one_ne_zero h10

lemma not_main : ¬ (type_of% @OMA.S_mo_481228.main.{u}) := by
  intro hmain
  let σ₀ : squareSSet.{u} ⟶ C0.{u} :=
    mkSquare (ULift.up 0 : (⟨0⟩ : FV.{u}) ⟶ ⟨1⟩) (ULift.up 0 : (⟨0⟩ : FV.{u}) ⟶ ⟨1⟩)
      inlF2.{u} inrF2.{u} isFVPushout_coprod.comm
  let σ₁ : squareSSet.{u} ⟶ C0.{u} :=
    mkSquare (𝟙 (⟨1⟩ : FV.{u})) (𝟙 (⟨1⟩ : FV.{u})) (𝟙 (⟨1⟩ : FV.{u})) (𝟙 (⟨1⟩ : FV.{u})) rfl
  let p₀ : spanSSet.{u} ⟶ C0.{u} := spanToSquare.{u} ≫ σ₀
  let p₁ : spanSSet.{u} ⟶ C0.{u} := spanToSquare.{u} ≫ σ₁
  let Φ : (Δ[1] : SSet.{u}) ⨯ squareSSet.{u} ⟶ C0.{u} :=
    arrowDiagramMap counterCubeFunctor.{u}
  let F : (Δ[1] : SSet.{u}) ⨯ spanSSet.{u} ⟶ C0.{u} :=
    prod.map (𝟙 (Δ[1] : SSet.{u})) spanToSquare.{u} ≫ Φ
  have hΦ0 : endpointIncl squareSSet.{u} 0 ≫ Φ = σ₀ := by
    rw [endpointIncl_arrowDiagramMap]
    refine congrArg nerveMap (CategoryTheory.Functor.ext
      (fun x => by rcases x with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)
      (fun x y f => by
        have h : x.down ≤ y.down := ulift_le f
        rcases x with ⟨i1, j1⟩; rcases y with ⟨i2, j2⟩
        fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2
        all_goals
          first
            | exact absurd h.1 (Nat.not_succ_le_zero 0)
            | exact absurd h.2 (Nat.not_succ_le_zero 0)
            | (simp [mkPosetFunctor, counterCubeFunctor, counterCubeHom]; rfl)
            | (simp [mkPosetFunctor, counterCubeFunctor, counterCubeHom]
               exact fv_from_zero_eq _ _)))
  have hΦ1 : endpointIncl squareSSet.{u} 1 ≫ Φ = σ₁ := by
    rw [endpointIncl_arrowDiagramMap]
    refine congrArg nerveMap (CategoryTheory.Functor.ext
      (fun x => by rcases x with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl)
      (fun x y f => by
        have h : x.down ≤ y.down := ulift_le f
        rcases x with ⟨i1, j1⟩; rcases y with ⟨i2, j2⟩
        fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2
        all_goals
          first
            | exact absurd h.1 (Nat.not_succ_le_zero 0)
            | exact absurd h.2 (Nat.not_succ_le_zero 0)
            | (simp [mkPosetFunctor, counterCubeFunctor, counterCubeHom]; rfl)))
  have hEndSpan : ∀ ε : Fin 2,
      endpointIncl spanSSet.{u} ε ≫ prod.map (𝟙 (Δ[1] : SSet.{u})) spanToSquare.{u} =
        spanToSquare.{u} ≫ endpointIncl squareSSet.{u} ε := by
    intro ε
    apply Limits.prod.hom_ext
    · simp only [endpointIncl, Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
      rw [← Category.assoc spanToSquare.{u},
        SSet.stdSimplex.isTerminalObj₀.hom_ext
          (spanToSquare.{u} ≫ SSet.stdSimplex.isTerminalObj₀.from squareSSet.{u})
          (SSet.stdSimplex.isTerminalObj₀.from spanSSet.{u})]
    · simp only [endpointIncl, Category.assoc, prod.map_snd, prod.lift_snd_assoc,
        prod.lift_snd, Category.id_comp, Category.comp_id]
  have hFmor : IsSpanMorphism p₀ p₁ F :=
    ⟨by change (endpointIncl spanSSet.{u} 0 ≫ prod.map (𝟙 _) spanToSquare.{u}) ≫ Φ = p₀
        rw [hEndSpan 0, Category.assoc, hΦ0],
     by change (endpointIncl spanSSet.{u} 1 ≫ prod.map (𝟙 _) spanToSquare.{u}) ≫ Φ = p₁
        rw [hEndSpan 1, Category.assoc, hΦ1]⟩
  have hFcof : IsSpanCofibration M0.{u} F := by
    intro v
    have hcomp : componentEdge F v = componentEdge Φ v.1 := by
      have hlift : prod.lift (𝟙 (Δ[1] : SSet.{u}))
          (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ posetVertex.{u} v) ≫
          prod.map (𝟙 (Δ[1] : SSet.{u})) spanToSquare.{u} =
          prod.lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ posetVertex.{u} v.1) := by
        apply Limits.prod.hom_ext
        · simp only [Category.assoc, prod.map_fst, prod.lift_fst, Category.comp_id]
        · simp only [Category.assoc, prod.map_snd, prod.lift_snd_assoc, prod.lift_snd]
          refine congrArg (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ ·) ?_
          apply SSet.yonedaEquiv.injective
          change spanToSquare.{u}.app (Opposite.op ⦋0⦌) (SSet.yonedaEquiv (posetVertex.{u} v)) =
            SSet.yonedaEquiv (posetVertex.{u} v.1)
          simp only [posetVertex]
          exact CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
      dsimp only [componentEdge, F]
      rw [← Category.assoc, hlift]
    rw [hcomp, memM0_edge_iff, componentEdge_arrowDiagramMap]
    rcases v with ⟨⟨i, j⟩, hv⟩
    fin_cases i <;> fin_cases j
    · intro x y _
      ext k; exact Fin.elim0 k
    · exact Function.injective_id
    · exact Function.injective_id
    · exact absurd rfl hv
  have hExt : ExtendsToPushouts σ₀ σ₁ F Φ := ⟨hΦ0, hΦ1, rfl⟩
  have hres := hmain C0.{u} M0.{u} E0.{u} exactInfty_C0.{u} p₀ p₁ σ₀ σ₁ rfl rfl
    (isPushoutSquare_of_isFVPushout isFVPushout_coprod)
    (isPushoutSquare_of_isFVPushout isFVPushout_id)
    F hFmor hFcof Φ hExt
  rw [memM0_edge_iff, componentEdge_arrowDiagramMap] at hres
  exact sumF2_not_injective.{u} hres

end OMA.Proof_mo_481228

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481228.main) :=
  OMA.Proof_mo_481228.not_main

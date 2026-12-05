import OMAStatements.S_mo_371041

open CategoryTheory Opposite Limits Bicategory OMA.S_mo_371041

namespace OMA.P_mo_371041

theorem Equivariant.ext {X Y : Test} {f g : Equivariant X Y}
    (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

@[simp] theorem id_apply (X : Test) (x : X) : (𝟙 X) x = x := rfl

@[simp] theorem comp_apply {X Y Z : Test} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

@[simp] theorem orbitAt_false (T : Test) (t : T) :
    orbitAt T t false = t := rfl

@[simp] theorem orbitAt_true (T : Test) (t : T) :
    orbitAt T t true = T.flip t := rfl

def terminalTestIsTerminal : IsTerminal terminalTest :=
  IsTerminal.ofUniqueHom terminalMap (fun _ _ => Equivariant.ext fun _ => Subsingleton.elim (α := PUnit) _ _)

theorem fiberIsPullback {X Y Z : Test} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (fiberFst f g) (fiberSnd f g) f g := by
  have w : fiberFst f g ≫ f = fiberSnd f g ≫ g := Equivariant.ext fun a => a.2
  apply IsPullback.mk' w
  · intro W a b h₁ h₂
    apply Equivariant.ext
    intro x
    exact Subtype.ext (Prod.ext (congrArg (fun k : W ⟶ X => k x) h₁)
      (congrArg (fun k : W ⟶ Y => k x) h₂))
  · intro W a b h
    refine ⟨⟨fun x => ⟨⟨a x, b x⟩, congrArg (fun k : W ⟶ Z => k x) h⟩, ?_⟩, rfl, rfl⟩
    intro x
    exact Subtype.ext (Prod.ext ((a : Equivariant W X).equivariant x)
      ((b : Equivariant W Y).equivariant x))

instance {X Y Z : Test} (f : X ⟶ Z) (g : Y ⟶ Z) : HasLimit (cospan f g) :=
  ⟨⟨_, (fiberIsPullback f g).isLimit⟩⟩

instance : HasPullbacks Test := hasPullbacks_of_hasLimit_cospan Test

theorem orbit_ext {Y : Test} {f g : orbitTest ⟶ Y} (h : f false = g false) : f = g := by
  apply Equivariant.ext
  intro b
  cases b
  · exact h
  · change f (orbitTest.flip false) = g (orbitTest.flip false)
    exact ((f : Equivariant _ _).equivariant false).trans
      ((congrArg Y.flip h).trans ((g : Equivariant _ _).equivariant false).symm)

theorem comp_orbitAt {X Y : Test} (f : X ⟶ Y) (x : X) :
    orbitAt X x ≫ f = orbitAt Y (f x) :=
  orbit_ext rfl

theorem fiber_const_of_compatible {X Z : Test} {S : Sieve X}
    (x : S.arrows.FamilyOfElements (yoneda.obj Z)) (hx : x.Compatible)
    {U V : Test} (f : U ⟶ X) (g : V ⟶ X) (hf : S f) (hg : S g)
    (u : U) (v : V) (e : f u = g v) :
    (show U ⟶ Z from x f hf) u = (show V ⟶ Z from x g hg) v := by
  have h : orbitAt U u ≫ f = orbitAt V v ≫ g := orbit_ext e
  have he : orbitAt U u ≫ (show U ⟶ Z from x f hf) =
      orbitAt V v ≫ (show V ⟶ Z from x g hg) :=
    hx (orbitAt U u) (orbitAt V v) hf hg h
  exact congrArg (fun k : orbitTest ⟶ Z => k false) he

theorem topology_subcanonical : topology.Subcanonical := by
  apply GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj
  intro Z X S hS x hx
  obtain ⟨V, f, hf, hs⟩ := hS
  classical
  let s (a : X) : V := (hs a).choose
  have hs' (a : X) : f (s a) = a := (hs a).choose_spec
  let p : V ⟶ Z := x f hf
  let l : X ⟶ Z := ⟨p ∘ s, fun a => by
    change p (s (X.flip a)) = Z.flip (p (s a))
    rw [← (p : Equivariant V Z).equivariant]
    apply fiber_const_of_compatible x hx f f hf hf
    exact (hs' _).trans (by rw [(f : Equivariant V X).equivariant, hs' a])⟩
  refine ⟨l, ?_, ?_⟩
  · intro Y g hg
    change g ≫ l = (show Y ⟶ Z from x g hg)
    apply Equivariant.ext
    intro y
    exact fiber_const_of_compatible x hx f g hf hg (s (g y)) y (hs' _)
  · intro k hk
    let k' : X ⟶ Z := k
    change k' = l
    apply Equivariant.ext
    intro a
    have h : f ≫ k' = p := hk f hf
    have e := congrArg (fun j : V ⟶ Z => j (s a)) h
    change k' (f (s a)) = l a at e
    simpa only [hs'] using e

def readValue {X : Test} {a b : stack.obj (.mk (op X))} (m : a ⟶ b) (x : X) :
    Coeff := (Multiplicative.toAdd (α := Values X) m).val x

@[simp] theorem readValue_id {X : Test} (a : stack.obj (.mk (op X))) (x : X) :
    readValue (𝟙 a) x = 0 := rfl

@[simp] theorem readValue_comp {X : Test} {a b c : stack.obj (.mk (op X))}
    (f : a ⟶ b) (g : b ⟶ c) (x : X) :
    readValue (f ≫ g) x = readValue g x + readValue f x := rfl

@[simp] theorem readValue_restrict {X Y : Test} (f : X ⟶ Y)
    {a b : stack.obj (.mk (op Y))} (m : a ⟶ b) (x : X) :
    readValue ((stack.map f.op.toLoc).toFunctor.map m) x = readValue m (f x) := rfl

theorem readValue_invariant {X : Test} {a b : stack.obj (.mk (op X))}
    (m : a ⟶ b) (x : X) : readValue m (X.flip x) = readValue m x :=
  (Multiplicative.toAdd (α := Values X) m).property x

theorem value_ext {X : Test} {a b : stack.obj (.mk (op X))}
    {m n : a ⟶ b} (h : ∀ x, readValue m x = readValue n x) : m = n :=
  Subtype.ext (funext h)

open Pseudofunctor in
@[simp] theorem readValue_mapComp {X Y Z : Test} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : stack.obj (.mk (op Z))) (x : X) :
    readValue ((stack.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app a) x = 0 := by
  cases a
  rfl

open Pseudofunctor in
@[simp] theorem readValue_mapComp_inv {X Y Z : Test} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : stack.obj (.mk (op Z))) (x : X) :
    readValue ((stack.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app a) x = 0 := by
  cases a
  rfl

open Pseudofunctor in
@[simp] theorem readValue_mapComp' {X Y Z : Test} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (eh : f ≫ g = h) (a : stack.obj (.mk (op Z))) (x : X) :
    readValue ((stack.mapComp' g.op.toLoc f.op.toLoc h.op.toLoc (by
      rw [← eh, op_comp, Quiver.Hom.comp_toLoc])).hom.toNatTrans.app a) x = 0 := by
  subst h
  exact readValue_mapComp f g a x

open Pseudofunctor in
@[simp] theorem readValue_mapComp'_inv {X Y Z : Test} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (eh : f ≫ g = h) (a : stack.obj (.mk (op Z))) (x : X) :
    readValue ((stack.mapComp' g.op.toLoc f.op.toLoc h.op.toLoc (by
      rw [← eh, op_comp, Quiver.Hom.comp_toLoc])).inv.toNatTrans.app a) x = 0 := by
  subst h
  exact readValue_mapComp_inv f g a x

open Pseudofunctor.LocallyDiscreteOpToCat in
@[simp] theorem readValue_pullHom {X₁ X₂ Y W : Test} {a : stack.obj (.mk (op X₁))}
    {b : stack.obj (.mk (op X₂))} (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂)
    (m : (stack.map f₁.op.toLoc).toFunctor.obj a ⟶ (stack.map f₂.op.toLoc).toFunctor.obj b)
    (g : W ⟶ Y) (gf₁ : W ⟶ X₁) (gf₂ : W ⟶ X₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) (w : W) :
    readValue (pullHom (F := stack) m g gf₁ gf₂ h₁ h₂) w = readValue m (g w) := by
  subst gf₁
  subst gf₂
  simp [pullHom, Pseudofunctor.mapComp'_eq_mapComp]

section Descent

variable {I : Type*} {S : Test} {U : I → Test} {f : ∀ i, U i ⟶ S}

def datumValue (D : stack.DescentData f) (i j : I) (u : U i) (v : U j)
    (e : f i u = f j v) : Coeff :=
  readValue (D.hom (orbitAt S (f i u)) (orbitAt (U i) u) (orbitAt (U j) v)
    (comp_orbitAt (f i) u) (orbit_ext e.symm)) false

theorem datumValue_agrees (D : stack.DescentData f) {Y : Test} (q : Y ⟶ S)
    {i j : I} (a : Y ⟶ U i) (b : Y ⟶ U j) (ha : a ≫ f i = q) (hb : b ≫ f j = q)
    (y : Y) (e : f i (a y) = f j (b y)) :
    datumValue D i j (a y) (b y) e = readValue (D.hom q a b ha hb) y := by
  have hq : orbitAt Y y ≫ q = orbitAt S (f i (a y)) :=
    orbit_ext ((congrArg (fun m : Y ⟶ S => m y) ha).symm)
  have h := D.pullHom_hom (orbitAt Y y) q (orbitAt S (f i (a y))) hq a b ha hb
    (orbitAt (U i) (a y)) (orbitAt (U j) (b y)) (comp_orbitAt a y) (comp_orbitAt b y)
  have he := congrArg (fun m => readValue m false) h
  exact he.symm.trans (readValue_pullHom a b (D.hom q a b ha hb) (orbitAt Y y)
    (orbitAt (U i) (a y)) (orbitAt (U j) (b y)) (comp_orbitAt a y) (comp_orbitAt b y) false)

theorem datumValue_cocycle (D : stack.DescentData f) (i j k : I)
    (u : U i) (v : U j) (w : U k) (e₁ : f i u = f j v) (e₂ : f j v = f k w) :
    datumValue D i j u v e₁ + datumValue D j k v w e₂ = datumValue D i k u w (e₁.trans e₂) := by
  let q := orbitAt S (f i u)
  let a := orbitAt (U i) u
  let b := orbitAt (U j) v
  let c := orbitAt (U k) w
  have ha : a ≫ f i = q := comp_orbitAt _ _
  have hb : b ≫ f j = q := orbit_ext e₁.symm
  have hc : c ≫ f k = q := orbit_ext (e₁.trans e₂).symm
  have eab := datumValue_agrees D q a b ha hb false e₁
  have ebc := datumValue_agrees D q b c hb hc false e₂
  have eac := datumValue_agrees D q a c ha hc false (e₁.trans e₂)
  have h := congrArg (fun m => readValue m false) (D.hom_comp q a b c ha hb hc)
  change readValue (D.hom q b c hb hc) false + readValue (D.hom q a b ha hb) false =
    readValue (D.hom q a c ha hc) false at h
  rw [← eab, ← ebc, ← eac] at h
  exact (add_comm _ _).trans h

theorem datumValue_invariant (D : stack.DescentData f) (i j : I)
    (u : U i) (v : U j) (e : f i u = f j v)
    (e' : f i ((U i).flip u) = f j ((U j).flip v)) :
    datumValue D i j ((U i).flip u) ((U j).flip v) e' = datumValue D i j u v e := by
  let q := orbitAt S (f i u)
  let a := orbitAt (U i) u
  let b := orbitAt (U j) v
  have ha : a ≫ f i = q := comp_orbitAt _ _
  have hb : b ≫ f j = q := orbit_ext e.symm
  have he := datumValue_agrees D q a b ha hb true e'
  exact he.trans (readValue_invariant (D.hom q a b ha hb) false)

theorem invariantPotential (D : stack.DescentData f) (i₀ : I)
    (hs : Function.Surjective (f i₀)) :
    ∃ b : ∀ i, Values (U i), ∀ i j u v (e : f i u = f j v),
      datumValue D i j u v e + (b i).val u = (b j).val v := by
  classical
  let s (x : S) : U i₀ := (hs x).choose
  have hsec (x : S) : f i₀ (s x) = x := (hs x).choose_spec
  let d (i : I) (u : U i) : Coeff := datumValue D i₀ i (s (f i u)) u (hsec (f i u))
  have hd (i j : I) (u : U i) (v : U j) (e : f i u = f j v) :
      datumValue D i j u v e + d i u = d j v := by
    have h := datumValue_cocycle D i₀ i j (s (f i u)) u v (hsec (f i u)) e
    have h' : datumValue D i₀ j (s (f i u)) v ((hsec (f i u)).trans e) = d j v := by
      unfold d
      congr 1
      exact congrArg s e
    rw [h'] at h
    exact (add_comm _ _).trans h
  let b (i : I) : Values (U i) := ⟨fun u => (2 : Coeff) * (d i u + d i ((U i).flip u)),
    fun u => by
      change (2 : Coeff) * (d i ((U i).flip u) + d i ((U i).flip ((U i).flip u))) =
        (2 : Coeff) * (d i u + d i ((U i).flip u))
      rw [(U i).involutive u, add_comm]⟩
  refine ⟨b, fun i j u v e => ?_⟩
  have e' : f i ((U i).flip u) = f j ((U j).flip v) := by
    rw [(f i : Equivariant _ _).equivariant, (f j : Equivariant _ _).equivariant, e]
  have h₁ := hd i j u v e
  have h₂ := hd i j ((U i).flip u) ((U j).flip v) e'
  rw [datumValue_invariant D i j u v e e'] at h₂
  change datumValue D i j u v e + 2 * (d i u + d i ((U i).flip u)) =
    2 * (d j v + d j ((U j).flip v))
  rw [← h₁, ← h₂]
  have h4 : (2 : Coeff) * (1 + 1) = 1 := by decide
  generalize datumValue D i j u v e = c
  calc
    c + 2 * (d i u + d i ((U i).flip u)) =
        (2 * (1 + 1)) * c + 2 * (d i u + d i ((U i).flip u)) := by rw [h4, one_mul]
    _ = 2 * (c + d i u + (c + d i ((U i).flip u))) := by ring

@[simp] theorem readValue_trivialDescent {a : stack.obj (.mk (op S))}
    {Y : Test} (q : Y ⟶ S) {i j : I} (u : Y ⟶ U i) (v : Y ⟶ U j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) (y : Y) :
    readValue (((stack.toDescentData f).obj a).hom q u v hu hv) y = 0 := by
  simp [Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj,
    readValue_mapComp' v (f j) q hv, readValue_mapComp'_inv u (f i) q hu]

theorem effectiveDescent {i₀ : I} (hs : Function.Surjective (f i₀)) :
    (stack.toDescentData f).EssSurj where
  mem_essImage D := by
    obtain ⟨b, hb⟩ := invariantPotential D i₀ hs
    let B := (stack.toDescentData f).obj (component S)
    let e (i : I) : B.obj i ≅ D.obj i :=
      { hom := Multiplicative.ofAdd (b i)
        inv := Multiplicative.ofAdd (-(b i))
        hom_inv_id := by
          change -(b i) + b i = 0
          exact neg_add_cancel _
        inv_hom_id := by
          change b i + -(b i) = 0
          exact add_neg_cancel _ }
    refine ⟨component S, ⟨Pseudofunctor.DescentData.isoMk e ?_⟩⟩
    intro Y q i j u v hu hv
    apply value_ext
    intro y
    have he : f i (u y) = f j (v y) :=
      congrArg (fun k : Y ⟶ S => k y) (hu.trans hv.symm)
    have h := hb i j (u y) (v y) he
    rw [datumValue_agrees D q u v hu hv y he] at h
    simp only [readValue_comp, readValue_restrict, readValue_trivialDescent, add_zero]
    exact h

theorem descentMap_bijective {i₀ : I} (hs : Function.Surjective (f i₀))
    (A B : stack.obj (.mk (op S))) :
    Function.Bijective ((stack.toDescentData f).map : (A ⟶ B) → _) := by
  constructor
  · intro a b h
    apply value_ext
    intro x
    obtain ⟨y, rfl⟩ := hs x
    exact congrArg (fun D : (stack.toDescentData f).obj A ⟶ (stack.toDescentData f).obj B =>
      readValue (D.hom i₀) y) h
  · intro D
    classical
    have compat (i j : I) (u : U i) (v : U j) (e : f i u = f j v) :
        readValue (D.hom i) u = readValue (D.hom j) v := by
      let q := orbitAt S (f i u)
      have h := D.comm q (orbitAt (U i) u) (orbitAt (U j) v)
        (comp_orbitAt (f i) u) (orbit_ext e.symm)
      have h' := congrArg (fun m => readValue m false) h
      let l := orbitAt (U i) u
      let r := orbitAt (U j) v
      have hl : l ≫ f i = q := comp_orbitAt _ _
      have hr : r ≫ f j = q := orbit_ext e.symm
      change readValue (((stack.toDescentData f).obj B).hom q l r hl hr) false +
          readValue (D.hom i) u =
        readValue (D.hom j) v +
          readValue (((stack.toDescentData f).obj A).hom q l r hl hr) false at h'
      rw [readValue_trivialDescent q l r hl hr false, readValue_trivialDescent q l r hl hr false,
        zero_add, add_zero] at h'
      exact h'
    let s (x : S) : U i₀ := (hs x).choose
    have hsec (x : S) : f i₀ (s x) = x := (hs x).choose_spec
    let m : Values S := ⟨fun x => readValue (D.hom i₀) (s x), fun x => by
      change readValue (D.hom i₀) (s (S.flip x)) = readValue (D.hom i₀) (s x)
      rw [← readValue_invariant (D.hom i₀) (s x)]
      apply compat
      rw [hsec, (f i₀ : Equivariant _ _).equivariant, hsec]⟩
    refine ⟨Multiplicative.ofAdd m, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    apply value_ext
    intro u
    exact compat i₀ i (s (f i u)) u (hsec (f i u))

end Descent

theorem stack_isStack : stack.IsStack topology := by
  apply Pseudofunctor.IsStack.of_isStackFor
  intro S R hR
  obtain ⟨V, f, hf, hs⟩ := hR
  let i₀ : R.arrows.category := ⟨Over.mk f, hf⟩
  let g (i : R.arrows.category) : i.obj.left ⟶ S := i.obj.hom
  let H := stack.toDescentData g
  have hs' : Function.Surjective (g i₀) := hs
  have hbij := descentMap_bijective (f := g) (i₀ := i₀) hs'
  have hfull : H.Full := ⟨fun {A B} g => (hbij A B).surjective g⟩
  have hfaithful : H.Faithful := ⟨fun {A B} _ _ e => (hbij A B).injective e⟩
  have hess : H.EssSurj := effectiveDescent (f := g) (i₀ := i₀) hs'
  exact ⟨⟨hfaithful, hfull, hess⟩⟩

theorem everyObject_eq_component (T : Test) (x : stack.obj (.mk (op T))) :
    x = component T := by
  cases x
  rfl

theorem everyMorphism_isIso (T : Test) {a b : stack.obj (.mk (op T))} (f : a ⟶ b) : IsIso f := by
  let z : Multiplicative (Values T) := f
  let zi : Multiplicative (Values T) := z⁻¹
  refine ⟨⟨zi, ?_, ?_⟩⟩
  · change z⁻¹ * z = 1
    exact inv_mul_cancel _
  · change z * z⁻¹ = 1
    exact mul_inv_cancel _

def atlasObject (T : Test) : Test where
  carrier := orbitTest × T × Coeff
  flip z := ⟨orbitTest.flip z.1, T.flip z.2.1, z.2.2⟩
  involutive z := Prod.ext (orbitTest.involutive z.1)
    (Prod.ext (T.involutive z.2.1) rfl)
  admissible := Or.inl (fun z e => by
    have h : orbitTest.flip z.1 = z.1 := congrArg Prod.fst e
    change Bool.not z.1 = z.1 at h
    exact Bool.not_ne_self z.1 h)

def atlasLeft (T : Test) : atlasObject T ⟶ orbitTest :=
  ⟨fun z => z.1, fun _ => rfl⟩

def atlasRight (T : Test) : atlasObject T ⟶ T :=
  ⟨fun z => z.2.1, fun _ => rfl⟩

theorem atlasRight_surjective (T : Test) : Function.Surjective (atlasRight T) :=
  fun t => ⟨⟨false, t, 0⟩, rfl⟩

def atlasHomEquiv (T W : Test) : (W ⟶ atlasObject T) ≃ (atlasFiber T).obj (op W) where
  toFun h :=
    ⟨h ≫ atlasLeft T, h ≫ atlasRight T, Multiplicative.ofAdd (⟨fun w => (h w).2.2, fun w => by
      have he := congrArg (fun a : atlasObject T => a.2.2)
        ((h : Equivariant W (atlasObject T)).equivariant w)
      exact he⟩
      : Values W)⟩
  invFun a :=
    ⟨fun w => ⟨a.1 w, a.2.1 w, readValue a.2.2 w⟩, fun w =>
      Prod.ext ((a.1 : Equivariant W orbitTest).equivariant w)
        (Prod.ext ((a.2.1 : Equivariant W T).equivariant w) (readValue_invariant a.2.2 w))⟩
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨l, r, h⟩
    rfl

def atlasRepresentation (T : Test) : yoneda.obj (atlasObject T) ≅ atlasFiber T :=
  NatIso.ofComponents (fun W => (atlasHomEquiv T W.unop).toIso) (fun _ => rfl)

theorem atlasRepresentation_projections (T W : Test) (a : W ⟶ atlasObject T) :
    ((atlasRepresentation T).hom.app (op W) a).1 = a ≫ atlasLeft T ∧
    ((atlasRepresentation T).hom.app (op W) a).2.1 = a ≫ atlasRight T :=
  ⟨rfl, rfl⟩

theorem atlasRight_cover (T : Test) :
    Sieve.generate (Presieve.singleton (atlasRight T)) ∈ topology T :=
  ⟨atlasObject T, atlasRight T, Sieve.le_generate _ _ _ (Presieve.singleton_self _), atlasRight_surjective T⟩

theorem terminalHom_subsingleton (T : Test) : Subsingleton (terminalTest ⟶ T) := by
  constructor
  intro f g
  rcases T.admissible with h | h
  · exact False.elim (h (f PUnit.unit)
      ((f : Equivariant terminalTest T).equivariant PUnit.unit).symm)
  · exact Equivariant.ext fun _ => h.elim _ _

theorem diagonalFiber_not_representable :
    ¬ ∃ T : Test, Nonempty (yoneda.obj T ≅ diagonalFiber) := by
  rintro ⟨T, ⟨e⟩⟩
  let a : diagonalFiber.obj (op terminalTest) :=
    Multiplicative.ofAdd (α := Values terminalTest) 0
  let b : diagonalFiber.obj (op terminalTest) :=
    Multiplicative.ofAdd (α := Values terminalTest) ⟨fun _ => 1, fun _ => rfl⟩
  have h : e.inv.app (op terminalTest) a = e.inv.app (op terminalTest) b :=
    (terminalHom_subsingleton T).elim _ _
  have he : a = b := ((e.app (op terminalTest)).symm.toEquiv.injective h)
  have h01 : (0 : Coeff) = 1 :=
    congrArg (fun m : diagonalFiber.obj (op terminalTest) => readValue (X := terminalTest) m PUnit.unit) he
  exact zero_ne_one h01

def diagonalComparison : diagonalFiber ≅ nativeDiagonal :=
  NatIso.ofComponents (fun _ => (Equiv.refl _).toIso) fun {X Y} f => by
    apply ConcreteCategory.hom_ext
    intro a
    apply value_ext
    intro y
    let g := f.unop
    have eg : g ≫ terminalMap X.unop = terminalMap Y.unop :=
      Equivariant.ext fun _ => Subsingleton.elim (α := PUnit) _ _
    exact (readValue_pullHom (terminalMap X.unop) (terminalMap X.unop) a g
      (terminalMap Y.unop) (terminalMap Y.unop) eg eg y).symm

/-- The comparison in the atlas base change is an isomorphism of the
actual restricted stack objects. -/
noncomputable def atlasComparison (T W : Test) : (atlasFiber T).obj (op W) ≃
    (Σ (a : W ⟶ orbitTest) (b : W ⟶ T),
      (stack.map a.op.toLoc).toFunctor.obj (component orbitTest) ≅
        (stack.map b.op.toLoc).toFunctor.obj (component T)) where
  toFun a := by
    let m : (stack.map a.1.op.toLoc).toFunctor.obj (component orbitTest) ⟶
        (stack.map a.2.1.op.toLoc).toFunctor.obj (component T) := a.2.2
    have : IsIso m := everyMorphism_isIso W m
    exact ⟨a.1, a.2.1, asIso m⟩
  invFun a := ⟨a.1, a.2.1, a.2.2.hom⟩
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨a, b, e⟩
    have he : @asIso _ _ _ _ e.hom (everyMorphism_isIso W e.hom) = e := by
      apply Iso.ext
      rfl
    exact congrArg (fun h : (stack.map a.op.toLoc).toFunctor.obj (component orbitTest) ≅
        (stack.map b.op.toLoc).toFunctor.obj (component T) =>
      (⟨a, b, h⟩ : Σ (a : W ⟶ orbitTest) (b : W ⟶ T),
        (stack.map a.op.toLoc).toFunctor.obj (component orbitTest) ≅
          (stack.map b.op.toLoc).toFunctor.obj (component T))) he

open Pseudofunctor.LocallyDiscreteOpToCat in
theorem atlasComparison_restriction (T : Test) {V W : Test} (g : V ⟶ W)
    (a : (atlasFiber T).obj (op W)) :
    ((atlasComparison T V ((atlasFiber T).map g.op a)).2.2).hom =
      pullHom (F := stack) (atlasComparison T W a).2.2.hom g (g ≫ a.1) (g ≫ a.2.1) := by
  apply value_ext
  intro v
  exact (readValue_pullHom a.1 a.2.1 a.2.2 g (g ≫ a.1) (g ≫ a.2.1) rfl rfl v).symm

theorem proof : type_of% @OMA.S_mo_371041.main := by
  refine ⟨inferInstance, topology_subcanonical, stack_isStack, everyObject_eq_component,
    everyMorphism_isIso, fun T W => ⟨atlasComparison T W⟩, ?_, ?_⟩
  · intro T
    exact ⟨atlasObject T, atlasRight T, atlasRepresentation T, atlasRight_cover T,
      fun W a => (atlasRepresentation_projections T W a).2⟩
  · rintro ⟨V, ⟨e⟩⟩
    exact diagonalFiber_not_representable ⟨V, ⟨e ≪≫ diagonalComparison.symm⟩⟩

end OMA.P_mo_371041

theorem OMA.solution : type_of% @OMA.S_mo_371041.main :=
  OMA.P_mo_371041.proof

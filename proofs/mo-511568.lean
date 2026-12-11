import OMAStatements.S_mo_511568

open OMA.S_mo_511568

namespace OMA.P_mo_511568
open Function

theorem ntEq {C : SmallCat} {P Q : Presheaf C} {α β : NatTrans P Q}
    (h : ∀ d x, α.app d x = β.app d x) : α = β := by
  have h' : α.app = β.app := funext fun d => funext (h d)
  cases α; cases β; cases h'; rfl

theorem injTransfer {A B E : Type} (e : B → E) (he : Injective e) (f : A → B) :
    Injective f ↔ Injective (e ∘ f) :=
  ⟨fun hf => he.comp hf, fun hf _ _ h => hf (congrArg e h)⟩

theorem bijTransfer {A B E : Type} (e : B → E) (he : Bijective e) (f : A → B) :
    Bijective f ↔ Bijective (e ∘ f) := by
  refine ⟨fun hf => he.comp hf, fun hf => ⟨(injTransfer e he.1 f).2 hf.1, ?_⟩⟩
  intro b
  obtain ⟨a, ha⟩ := hf.2 (e b)
  exact ⟨a, he.1 ha⟩

def lanEval {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (d : D.Obj) :
    (lan F (yoneda C v)).obj d → D.Hom d (F.obj v) :=
  Quot.lift (fun p => D.comp p.2.1 (F.map p.2.2)) (by
    intro _ _ h
    cases h with
    | step f g x => change D.comp (D.comp g (F.map f)) (F.map x) = D.comp g (F.map (C.comp f x))
                    exact (D.assoc g (F.map f) (F.map x)).trans (congrArg (D.comp g) (F.map_comp f x).symm))

theorem lanEvalBij {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) (d : D.Obj) :
    Bijective (lanEval F v d) := by
  let inv : D.Hom d (F.obj v) → (lan F (yoneda C v)).obj d := fun g => Quot.mk _ ⟨v,g,C.id v⟩
  have hi : LeftInverse inv (lanEval F v d) := by
    intro q
    induction q using Quot.ind with
    | _ p =>
      rcases p with ⟨c,g,f⟩
      change Quot.mk (LanRel F (yoneda C v) d) ⟨v,D.comp g (F.map f),C.id v⟩ = Quot.mk _ ⟨c,g,f⟩
      have h := Quot.sound (LanRel.step (F := F) (X := yoneda C v) f g (C.id v))
      exact h.trans (congrArg (fun k : C.Hom c v => Quot.mk (LanRel F (yoneda C v) d) ⟨c,g,k⟩) (C.comp_id f))
  have hs : RightInverse inv (lanEval F v d) := by
    intro g
    change D.comp g (F.map (C.id v)) = g
    rw [F.map_id, D.comp_id]
  exact ⟨hi.injective,hs.surjective⟩

theorem lanEvalUnit {C D : SmallCat} (F : CatFunctor C D) (v u : C.Obj) :
    lanEval F v (F.obj u) ∘ (lanUnit F (yoneda C v)).app u = F.map := by
  funext f
  change D.comp (D.id (F.obj u)) (F.map f) = F.map f
  exact D.id_comp _

theorem lanRep {C D : SmallCat} (F : CatFunctor C D) (v : C.Obj) :
    ((lanUnit F (yoneda C v)).IsMonic ↔ ∀ u : C.Obj, Injective (F.map (X := u) (Y := v))) ∧
    ((lanUnit F (yoneda C v)).IsIso ↔ ∀ u : C.Obj, Bijective (F.map (X := u) (Y := v))) := by
  constructor
  · unfold NatTrans.IsMonic
    exact forall_congr' fun u => by rw [← lanEvalUnit F v u]; exact injTransfer _ (lanEvalBij F v _).1 _
  · unfold NatTrans.IsIso
    exact forall_congr' fun u => by rw [← lanEvalUnit F v u]; exact bijTransfer _ (lanEvalBij F v _) _

theorem adj {C D : SmallCat} (F : CatFunctor C D) (X : Presheaf C) (Y : Presheaf D) :
    (∀ α : NatTrans (lan F X) Y, lanAdjBackward F X Y (lanAdjForward F X Y α) = α) ∧
    (∀ β : NatTrans X (precomp F Y), lanAdjForward F X Y (lanAdjBackward F X Y β) = β) := by
  constructor
  · intro α
    apply ntEq
    intro d q
    induction q using Quot.ind with
    | _ p =>
      rcases p with ⟨c,g,x⟩
      change Y.map g (α.app (F.obj c) ((lanUnit F X).app c x)) = _
      have h := α.naturality g (Quot.mk (LanRel F X (F.obj c)) ⟨c,D.id (F.obj c),x⟩)
      exact h.trans (congrArg (fun k : D.Hom d (F.obj c) => α.app d (Quot.mk (LanRel F X d) ⟨c,k,x⟩)) (D.comp_id g))
  · intro β
    apply ntEq
    intro c x
    exact Y.map_id _ _

theorem lanAll {C D : SmallCat} (F : CatFunctor C D) (hf : F.FullyFaithful) (X : Presheaf C) :
    (lanUnit F X).IsIso := by
  classical
  intro u
  let inv : ∀ c, D.Hom (F.obj u) (F.obj c) → C.Hom u c := fun c g => Classical.choose ((hf (X := u) (Y := c)).2 g)
  have hi (c : C.Obj) (g : D.Hom (F.obj u) (F.obj c)) : F.map (inv c g) = g := Classical.choose_spec ((hf (X := u) (Y := c)).2 g)
  let ret : (lan F X).obj (F.obj u) → X.obj u := Quot.lift (fun p => X.map (inv p.1 p.2.1) p.2.2) (by
    intro _ _ h
    cases h with
    | step f g x =>
      have he : inv _ (D.comp g (F.map f)) = C.comp (inv _ g) f := (hf (X := u)).1 (by rw [hi, F.map_comp, hi])
      change X.map (inv _ (D.comp g (F.map f))) x = X.map (inv _ g) (X.map f x)
      rw [he, X.map_comp])
  constructor
  · apply LeftInverse.injective (g := ret)
    intro x
    change X.map (inv u (D.id (F.obj u))) x = x
    have h : inv u (D.id (F.obj u)) = C.id u := (hf (X := u) (Y := u)).1 (by rw [hi,F.map_id])
    rw [h,X.map_id]
  · intro q
    induction q using Quot.ind with
    | _ p =>
      rcases p with ⟨c,g,x⟩
      refine ⟨X.map (inv c g) x, ?_⟩
      change Quot.mk (LanRel F X _) ⟨u,D.id (F.obj u),X.map (inv c g) x⟩ = Quot.mk _ ⟨c,g,x⟩
      have h := Quot.sound (LanRel.step (X := X) (inv c g) (D.id (F.obj u)) x)
      rw [hi,D.id_comp] at h
      exact h.symm

theorem yonedaBij (C : SmallCat) (u v : C.Obj) : Bijective (@yonedaMap C u v) := by
  constructor
  · intro f g h
    have h' := congrArg (fun (a : NatTrans (yoneda C u) (yoneda C v)) => a.app u (C.id u)) h
    change C.comp (C.id u) f = C.comp (C.id u) g at h'
    simpa only [C.id_comp] using h'
  · intro α
    refine ⟨α.app u (C.id u), ntEq fun d x => ?_⟩
    change C.comp x (α.app u (C.id u)) = α.app d x
    have h := α.naturality x (C.id u)
    change C.comp x (α.app u (C.id u)) = α.app d (C.comp x (C.id u)) at h
    exact h.trans (congrArg (α.app d) (C.comp_id x))

theorem realFwdBwd {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (d : D.Obj) (s : (F.obj v).obj d) :
    (realYonedaFwd F v).app d ((realYonedaBwd F v).app d s) = s := by
  change (F.map (C.id v)).app d s = s
  rw [F.map_id]; rfl

theorem realBwdFwd {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (d : D.Obj) (q : (real F (yoneda C v)).obj d) :
    (realYonedaBwd F v).app d ((realYonedaFwd F v).app d q) = q := by
  induction q using Quot.ind with
  | _ p =>
    rcases p with ⟨c,s,f⟩
    change Quot.mk (RealRel F (yoneda C v) d) ⟨v,(F.map f).app d s,C.id v⟩ = Quot.mk _ ⟨c,s,f⟩
    have h := Quot.sound (RealRel.step (P := yoneda C v) f s (C.id v))
    change _ = Quot.mk (RealRel F (yoneda C v) d) ⟨c,s,C.comp f (C.id v)⟩ at h
    exact h.trans (congrArg (fun k : C.Hom c v => Quot.mk (RealRel F (yoneda C v) d) ⟨c,s,k⟩) (C.comp_id f))

theorem realEvalBij {C D : SmallCat} (F : PshFunctor C D) (u v : C.Obj) :
    Bijective (fun α : NatTrans (F.obj u) (real F (yoneda C v)) => NatTrans.comp α (realYonedaFwd F v)) := by
  constructor
  · intro α β h
    apply ntEq
    intro d x
    have he := congrArg (fun a : NatTrans (F.obj u) (F.obj v) => a.app d x) h
    exact (realBwdFwd F v d (α.app d x)).symm.trans ((congrArg ((realYonedaBwd F v).app d) he).trans (realBwdFwd F v d (β.app d x)))
  · intro α
    exact ⟨NatTrans.comp α (realYonedaBwd F v), ntEq fun d x => realFwdBwd F v d (α.app d x)⟩

theorem realRep {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) :
    ((realUnit F (yoneda C v)).IsMonic ↔ ∀ u : C.Obj, Injective (F.map (X := u) (Y := v))) ∧
    ((realUnit F (yoneda C v)).IsIso ↔ ∀ u : C.Obj, Bijective (F.map (X := u) (Y := v))) := by
  constructor
  · unfold NatTrans.IsMonic
    exact forall_congr' fun u => injTransfer _ (realEvalBij F u v).1 _
  · unfold NatTrans.IsIso
    exact forall_congr' fun u => bijTransfer _ (realEvalBij F u v) _

abbrev interpObj {C D : SmallCat} (F : PshFunctor C D) : FreeExtOb F → Presheaf C
  | .inl x => yoneda C x
  | .inr A => carrPsh F A

def interpGen {C D : SmallCat} (F : PshFunctor C D) :
    ∀ {X Y : FreeExtOb F}, FreeExtGen F X Y → NatTrans (interpObj F X) (interpObj F Y)
  | _, _, .ofBase f => yonedaMap C f
  | _, _, .ofCarr α => α
  | _, _, .anchorK v _ => kernelProj1 F v
  | _, _, .anchorQ v _ => imageQuot F v

def interpPath {C D : SmallCat} (F : PshFunctor C D) :
    ∀ {X Y : FreeExtOb F}, FreeExtPath F X Y → NatTrans (interpObj F X) (interpObj F Y)
  | _, _, .nil X => NatTrans.id (interpObj F X)
  | _, _, .cons e p => NatTrans.comp (interpGen F e) (interpPath F p)

theorem interpAppend {C D : SmallCat} (F : PshFunctor C D) {X Y Z : FreeExtOb F}
    (p : FreeExtPath F X Y) (q : FreeExtPath F Y Z) : interpPath F (p.append q) = NatTrans.comp (interpPath F p) (interpPath F q) := by
  induction p with
  | nil => rfl
  | cons e p ih => exact congrArg (NatTrans.comp (interpGen F e)) (ih q)

theorem interpRel {C D : SmallCat} (F : PshFunctor C D) {X Y : FreeExtOb F} {p q : FreeExtPath F X Y}
    (h : FreeExtRel F p q) : interpPath F p = interpPath F q := by
  induction h with
  | base_id x => exact (PshFunctor.ofFunctor (C := C) (D := C) ⟨id, fun f => f, fun _ => rfl, fun _ _ => rfl⟩).map_id x
  | base_comp f g => apply ntEq; intro d x; exact (C.assoc x f g).symm
  | carr_id => rfl
  | carr_comp => rfl
  | congr_left p _ ih => rw [interpAppend,interpAppend,ih]
  | congr_right q _ ih => rw [interpAppend,interpAppend,ih]

def interp {C D : SmallCat} (F : PshFunctor C D) : PshFunctor (FreeExtCat F) C where
  obj := interpObj F
  map := Quot.lift (interpPath F) (fun _ _ h => interpRel F h)
  map_id := fun _ => rfl
  map_comp := Quot.ind fun p => Quot.ind fun q => interpAppend F p q

theorem promoteFaith {C D : SmallCat} (F : PshFunctor C D) : (promote F).Faithful := by
  intro X Y f g h
  exact (yonedaBij C X Y).1 (congrArg ((interp F).map) h)

theorem reflectIso {C D : SmallCat} (F : PshFunctor C D) (X Y : C.Obj) (f : C.Hom X Y)
    (g : (FreeExtCat F).Hom (.inl Y) (.inl X))
    (h1 : (FreeExtCat F).comp ((promote F).map f) g = (FreeExtCat F).id (.inl X))
    (h2 : (FreeExtCat F).comp g ((promote F).map f) = (FreeExtCat F).id (.inl Y)) :
    ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y := by
  obtain ⟨k,hk⟩ := (yonedaBij C Y X).2 ((interp F).map g)
  have h1' : NatTrans.comp (yonedaMap C f) ((interp F).map g) = NatTrans.id (yoneda C X) :=
    ((interp F).map_comp ((promote F).map f) g).symm.trans ((congrArg (fun z => (interp F).map z) h1).trans ((interp F).map_id (.inl X)))
  have h2' : NatTrans.comp ((interp F).map g) (yonedaMap C f) = NatTrans.id (yoneda C Y) :=
    ((interp F).map_comp g ((promote F).map f)).symm.trans ((congrArg (fun z => (interp F).map z) h2).trans ((interp F).map_id (.inl Y)))
  rw [← hk] at h1' h2'
  refine ⟨k,(yonedaBij C X X).1 ?_,(yonedaBij C Y Y).1 ?_⟩
  · exact (ntEq (fun d z => (C.assoc z f k).symm)).trans (h1'.trans (ntEq fun d z => (C.comp_id z).symm))
  · exact (ntEq (fun d z => (C.assoc z k f).symm)).trans (h2'.trans (ntEq fun d z => (C.comp_id z).symm))

def edgeWeight {C D : SmallCat} {F : PshFunctor C D} : ∀ {X Y : FreeExtOb F}, FreeExtGen F X Y → Nat
  | _, _, .anchorQ _ _ => 1
  | _, _, _ => 0

def pathWeight {C D : SmallCat} {F : PshFunctor C D} : ∀ {X Y : FreeExtOb F}, FreeExtPath F X Y → Nat
  | _, _, .nil _ => 0
  | _, _, .cons e p => edgeWeight e + pathWeight p

theorem weightAppend {C D : SmallCat} {F : PshFunctor C D} {X Y Z : FreeExtOb F}
    (p : FreeExtPath F X Y) (q : FreeExtPath F Y Z) : pathWeight (p.append q) = pathWeight p + pathWeight q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons e p ih => change edgeWeight e + pathWeight (p.append q) = (edgeWeight e + pathWeight p) + pathWeight q
                   rw [ih q,Nat.add_assoc]

theorem weightRel {C D : SmallCat} {F : PshFunctor C D} {X Y : FreeExtOb F} {p q : FreeExtPath F X Y}
    (h : FreeExtRel F p q) : pathWeight p = pathWeight q := by
  induction h with
  | base_id | base_comp | carr_id | carr_comp => rfl
  | congr_left p _ ih => rw [weightAppend,weightAppend,ih]
  | congr_right q _ ih => rw [weightAppend,weightAppend,ih]

def diagonal {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) (hf : (realUnit F (yoneda C v)).IsMonic) :
    NatTrans (ImagePsh F v) (KernelPair F v) where
  app := fun u => Quot.lift (fun f => ⟨(f,f),rfl⟩) (fun f g h => congrArg (fun f : C.Hom u v => (⟨(f,f),rfl⟩ : (KernelPair F v).obj u)) (hf u h))
  naturality := fun f => Quot.ind (fun _ => rfl)

theorem extendBad {C D : SmallCat} (F : PshFunctor C D) (h : Nonempty (CarrOb F)) : ¬ (extendFunctor F).Faithful := by
  intro he
  have hf : F.Faithful := by
    intro X Y f g h
    exact @promoteFaith C D F X Y f g (@he (.inl X) (.inl Y) _ _ (show (extendFunctor F).map ((promote F).map f) = (extendFunctor F).map ((promote F).map g) from h))
  obtain ⟨⟨⟨v,_⟩,hv⟩⟩ := h
  have hm := (realRep F v).1.2 (fun _ => hf)
  let p : FreeExtPath F (.inl v) (.inl v) := .cons (.anchorQ v hv) (.cons (.ofCarr (A := ⟨(v,true),hv⟩) (B := ⟨(v,false),hv⟩) (diagonal F v hm)) (.cons (.anchorK v hv) (.nil _)))
  have hp : (extendFunctor F).map (Quot.mk _ p) = (extendFunctor F).map (Quot.mk _ (.nil (.inl v))) := by
    apply ntEq
    intro d s
    exact realFwdBwd F v d s
  have eq := he hp
  have eq' := congrArg (Quot.lift pathWeight (fun _ _ h => weightRel h)) eq
  change 1 = 0 at eq'
  exact Nat.noConfusion eq'

theorem badCarr {C D : SmallCat} (F : PshFunctor C D) (hf : ¬ F.Faithful) : Nonempty (CarrOb F) := by
  classical
  by_contra hn
  apply hf
  intro u v
  have hv : (realUnit F (yoneda C v)).IsIso := by
    by_contra h; exact hn ⟨⟨(v,false),h⟩⟩
  exact ((realRep F v).2.1 hv u).1

theorem baseCarr {C D : SmallCat} (F : CatFunctor C D) : ¬ Nonempty (CarrOb (PshFunctor.ofFunctor F)) ↔ F.FullyFaithful := by
  classical
  constructor
  · intro hn u v
    have hv : (realUnit (PshFunctor.ofFunctor F) (yoneda C v)).IsIso := by
      by_contra h; exact hn ⟨⟨(v,false),h⟩⟩
    exact (bijTransfer _ (yonedaBij D (F.obj u) (F.obj v)) _).2 ((realRep _ v).2.1 hv u)
  · intro hf ⟨⟨⟨v,_⟩,hv⟩⟩
    apply hv
    exact (realRep _ v).2.2 (fun u => (yonedaBij D (F.obj u) (F.obj v)).comp hf)

theorem towerBad {C D : SmallCat} (F : CatFunctor C D) (h : ¬ F.FullyFaithful) : ∀ n, Nonempty (CarrOb (towerFunc F n)) := by
  intro n
  induction n with
  | zero => by_contra hn; exact h ((baseCarr F).1 hn)
  | succ n ih => exact badCarr _ (extendBad (towerFunc F n) ih)

theorem bicyclicBad : ¬ (lanUnit bicyclicIncl bicyclicTorsionPsh).IsMonic := by
  intro h
  let g : EndNatCat.Hom () () := Nat.pred
  have h0 (x : Fin 3) : (lanUnit bicyclicIncl bicyclicTorsionPsh).app () x = Quot.mk (LanRel bicyclicIncl bicyclicTorsionPsh ()) ⟨(),g,(2 : Fin 3)⟩ := by
    have hh := Quot.sound (LanRel.step (F := bicyclicIncl) (X := bicyclicTorsionPsh) (c' := ()) (c := ()) (1 : Nat) g x)
    have hg : EndNatCat.comp g (bicyclicIncl.map (X := ()) (Y := ()) (1 : Nat)) = EndNatCat.id () := by funext n; rfl
    exact (congrArg (fun k : EndNatCat.Hom () () => Quot.mk (LanRel bicyclicIncl bicyclicTorsionPsh ()) ⟨(),k,x⟩) hg.symm).trans hh
  have he := h () ((h0 0).trans (h0 1).symm)
  exact (by decide : (0 : Fin 3) ≠ 1) he

theorem crownBad : ¬ (lanUnit crownToTerm crownMobiusPsh).IsMonic := by
  intro h
  have e {u v : CrownObj} (f : CrownHom u v) (b : Bool) :
      (lanUnit crownToTerm crownMobiusPsh).app v b = (lanUnit crownToTerm crownMobiusPsh).app u (crownMobiusPsh.map f b) := Quot.sound (LanRel.step (F := crownToTerm) (X := crownMobiusPsh) f () b)
  have he : (lanUnit crownToTerm crownMobiusPsh).app .a0 false = (lanUnit crownToTerm crownMobiusPsh).app .a0 true :=
    (e CrownHom.f0 false).trans ((e CrownHom.g0 false).symm.trans ((e CrownHom.g1 false).trans (e CrownHom.f1 true).symm))
  exact Bool.false_ne_true (h .a0 he)

end OMA.P_mo_511568

open OMA.P_mo_511568

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_511568.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro C D F
    exact ⟨adj F,lanRep F⟩
  · intro C D F
    refine ⟨@promoteFaith C D F,?_,?_,fun _ => rfl,fun {_ _} _ => rfl⟩
    · intro X Y f ⟨g,h1,h2⟩
      exact reflectIso F X Y f g h1 h2
    · intro X Y
      exact ⟨fun ⟨g⟩ => ⟨((interp F).map g).app X (C.id X)⟩,fun ⟨f⟩ => ⟨(promote F).map f⟩⟩
  · intro C D F
    refine ⟨baseCarr F,fun h => ⟨extendBad _ (towerBad F h 0),towerBad F h⟩,?_⟩
    constructor
    · rintro ⟨n,hn⟩
      by_contra h
      exact hn (towerBad F h n)
    · intro h
      exact ⟨0,(baseCarr F).2 h⟩
  · intro C D F
    exact ⟨lanAll F,fun h u v => (lanRep F v).1.1 (h (yoneda C v)) u⟩
  · refine ⟨?_,bicyclicBad⟩
    intro u v f g h
    have hh := congrFun h 0
    change Nat.add 0 f = Nat.add 0 g at hh
    exact (Nat.zero_add _).symm.trans (hh.trans (Nat.zero_add _))
  · refine ⟨?_,?_,?_,crownBad⟩
    · intro u v f g _; cases f <;> cases g <;> rfl
    · intro u v f a b h; cases f <;> cases a <;> cases b <;> first | rfl | cases h
    · intro u v f
      constructor
      · intro a b h; cases f <;> cases a <;> cases b <;> first | rfl | cases h
      · intro b; cases f <;> cases b <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩

import OMAStatements.S_mo_438215
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace Ray
universe u v
structure S where
  P : Type v
  D : Type v
  z : D
structure H (A B : S.{v}) where
  p : A.P → B.P
  r : A.P → A.D → B.D → Prop
  l : ∀ p b, r p A.z b ↔ b = B.z
  t : ∀ p a, r p a B.z ↔ a = A.z
lemma hext {A B : S} {f g : H A B} (hp : ∀ p, f.p p = g.p p) (hr : ∀ p a b, f.r p a b ↔ g.r p a b) : f = g := by
  cases f; cases g; congr <;> funext
  · apply hp
  · apply propext; apply hr
abbrev ident (A : S) : H A A := ⟨id, fun _ a b => b = a, fun _ _ => Iff.rfl, fun _ _ => eq_comm⟩
abbrev seq {A B C : S} (f : H A B) (g : H B C) : H A C := ⟨fun s => g.p (f.p s), fun s a c => ∃ b, f.r s a b ∧ g.r (f.p s) b c, by simp [f.l,g.l], by simp [f.t,g.t]⟩
abbrev one : S.{v} := ⟨PUnit,PUnit,PUnit.unit⟩
abbrev prod (A B : S.{v}) : S.{v} := ⟨A.P × B.P,A.D × B.D,(A.z,B.z)⟩
abbrev bi {A B C D : S} (f : H A C) (g : H B D) : H (prod A B) (prod C D) := ⟨fun s => (f.p s.1,g.p s.2), fun s a b => f.r s.1 a.1 b.1 ∧ g.r s.2 a.2 b.2, fun s ⟨_,_⟩ => by simp [f.l,g.l,prod], fun s ⟨_,_⟩ => by simp [f.t,g.t,prod]⟩
abbrev expS (A B : S.{v}) : S.{v} := ⟨H A B, Option (A.P × A.D × {b : B.D // b ≠ B.z}), none⟩
inductive O : Type u where
  | unit | atom | mul (A B : O) | arr (A B : O)
@[local simp] def ev : O.{u} → S.{v}
  | .unit => one
  | .atom => ⟨PUnit, ULift Bool, ⟨false⟩⟩
  | .mul A B => prod (ev A) (ev B)
  | .arr A B => expS (ev A) (ev B)
instance cat : Category.{v} O.{u} where
  Hom A B := H (ev A) (ev B)
  id _ := ident _
  comp f g := seq f g
  id_comp := by intros; apply hext <;> simp [ident, seq]
  comp_id := by intros; apply hext <;> simp [ident, seq]
  assoc := by intros; apply hext <;> simp [seq]; aesop
abbrev perm {A B : O.{u}} (e : (ev.{u,v} A).P ≃ (ev B).P) (d : (ev A).D ≃ (ev B).D) (h : d (ev A).z = (ev B).z) : A ≅ B where
  hom := ⟨e.toFun,fun _ a b => b = d.toFun a, fun _ _ => by change _ = d _ ↔ _; rw [h], fun _ a => by change _ = d a ↔ _; rw [← h]; simp [eq_comm]⟩
  inv := ⟨e.invFun,fun _ b a => a = d.invFun b, by change ∀ p a, a = d.symm _ ↔ _; simp [← h], fun _ b => by change _ = d.symm b ↔ _; rw [← d.symm_apply_apply (ev A).z, h]; simp [eq_comm]⟩
  hom_inv_id := by apply hext <;> simp [CategoryStruct.comp, CategoryStruct.id, seq, ident]
  inv_hom_id := by apply hext <;> simp [CategoryStruct.comp, CategoryStruct.id, seq, ident]
abbrev lu (A : Type v) : PUnit.{v+1} × A ≃ A := ⟨Prod.snd,fun a => (PUnit.unit,a),fun _ => rfl, fun _ => rfl⟩
instance ms : MonoidalCategoryStruct.{v} O.{u} where
  tensorObj := O.mul
  whiskerLeft X _ _ f := bi (ident (ev X)) f
  whiskerRight f X := bi f (ident (ev X))
  tensorHom := bi
  tensorUnit := O.unit
  associator _ _ _ := perm (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) rfl
  leftUnitor _ := perm (lu _) (lu _) rfl
  rightUnitor _ := perm (Equiv.prodPUnit ..) (Equiv.prodPUnit ..) rfl
set_option maxHeartbeats 500000 in
instance mon : MonoidalCategory.{v} O.{u} := by
  refine MonoidalCategory.ofTensorHom ?_ (by intros; rfl) (by intros; rfl) ?_ ?_ ?_ ?_ ?_ ?_ <;> intros <;> apply hext <;> intros <;> first | rfl | simp only [MonoidalCategoryStruct.tensorHom, MonoidalCategoryStruct.associator, MonoidalCategoryStruct.leftUnitor, MonoidalCategoryStruct.rightUnitor, MonoidalCategoryStruct.tensorObj, MonoidalCategoryStruct.tensorUnit, CategoryStruct.comp, CategoryStruct.id, cat, bi, seq, ident, perm, prod, one, Equiv.prodAssoc, Equiv.prodPUnit, ev, id_eq, Prod.exists, Prod.ext_iff]
  all_goals try simp [and_assoc, exists_and_left, exists_and_right]
  constructor
  · rintro ⟨x,h,y,k,l,m⟩; exact ⟨⟨x,h,l⟩,y,k,m⟩
  · rintro ⟨⟨x,h,l⟩,y,k,m⟩; exact ⟨x,h,y,k,l,m⟩
instance sym : SymmetricCategory.{v} O.{u} := by
  refine { braiding := fun _ _ => perm (Equiv.prodComm ..) (Equiv.prodComm ..) rfl, braiding_naturality_right := ?_, braiding_naturality_left := ?_, hexagon_forward := ?_, hexagon_reverse := ?_, symmetry := ?_ } <;> intros <;> apply hext <;> intros <;> first | rfl | simp only [MonoidalCategoryStruct.whiskerLeft, MonoidalCategoryStruct.whiskerRight, MonoidalCategoryStruct.associator, MonoidalCategoryStruct.tensorObj, CategoryStruct.comp, CategoryStruct.id, cat, bi, seq, ident, perm, prod, Equiv.prodAssoc, Equiv.prodComm, Prod.swap, ev, id_eq, Prod.exists, Prod.ext_iff]
  all_goals try simp [and_assoc, exists_and_left, exists_and_right]
  all_goals tauto
section
variable {A X Y B : S.{v}}
def slice (f : H (prod A X) B) (s : X.P) : H A B where
  p p := f.p (p,s)
  r p a b := f.r (p,s) (a,X.z) b
  l p b := f.l _ _
  t p a := by simpa [prod] using f.t (p,s) (a,X.z)
def cur (f : H (prod A X) B) : H X (expS A B) where
  p := slice f
  r s t b := match b with
    | none => t = X.z
    | some (p,a,b) => t ≠ X.z ∧ f.r (p,s) (a,t) b.val
  l s := by intro b; cases b <;> simp [expS]
  t _ _ := Iff.rfl
def uncur (f : H X (expS A B)) : H (prod A X) B where
  p s := (f.p s.2).p s.1
  r s t b := (t.2 = X.z ∧ (f.p s.2).r s.1 t.1 b) ∨ (∃ h : b ≠ B.z, f.r s.2 t.2 (some (s.1,t.1,⟨b,h⟩)))
  l s b := by simp [prod, (f.p s.2).l, f.l, expS]
  t s t := by simp [prod, (f.p s.2).t, Prod.ext_iff, and_comm]
lemma inv1 (f : H (prod A X) B) : uncur (cur f) = f := by
  refine hext (fun _ => rfl) ?_; intro ⟨p,s⟩ ⟨a,t⟩ b
  by_cases h : t = X.z
  · subst t; simp [uncur,cur,slice]
  · by_cases hb : b = B.z
    · subst b; simp [uncur,cur,slice,h,f.t,prod]
    · simp [uncur,cur,slice,h,hb]
lemma inv2 (f : H X (expS A B)) : cur (uncur f) = f := by
  apply hext
  · intro s; refine hext (fun _ => rfl) ?_; intro p a b; simp [cur,slice,uncur,f.l,expS]
  · intro s t b; cases b with
    | none => exact (f.t s t).symm
    | some b =>
      rcases b with ⟨p,a,b,hb⟩
      by_cases h : t = X.z
      · subst t; simp [cur,uncur,f.l,expS]
      · simp [cur,uncur,h,hb]
def ceq (A X B : S) : H (prod A X) B ≃ H X (expS A B) := ⟨cur,uncur,inv1,inv2⟩
lemma cnat (f : H X Y) (g : H (prod A Y) B) : cur (seq (bi (ident A) f) g) = seq f (cur g) := by
  apply hext
  · intro s; refine hext (fun _ => rfl) ?_; intro p a b; simp [cur,slice,seq,bi,ident,prod,Prod.exists,and_assoc,exists_and_left,f.l]
  · intro s t b; cases b with
    | none => simp [cur,seq,f.t]
    | some b =>
      rcases b with ⟨p,a,b,hb⟩
      simp only [cur,seq,bi,ident,prod,Prod.exists,and_assoc,exists_and_left,exists_eq_left,id_eq]
      constructor
      · rintro ⟨hn,w,hw,hg⟩; exact ⟨w,hw,fun e => hn ((f.t _ _).mp (e ▸ hw)),hg⟩
      · rintro ⟨w,hw,hn,hg⟩; exact ⟨fun e => hn ((f.l _ _).mp (e ▸ hw)), w, hw, hg⟩
end
instance cl : MonoidalClosed.{v} O.{u} where
  closed A := by
    let e (X B : O.{u}) : ((tensorLeft A).obj X ⟶ B) ≃ (X ⟶ O.arr A B) := ceq (ev.{u,v} A) (ev X) (ev B)
    have h : ∀ X' X B f g, e X' B ((tensorLeft A).map f ≫ g) = f ≫ e X B g := fun _ _ _ f g => cnat f g
    exact ⟨_, Adjunction.adjunctionOfEquivRight e h⟩
abbrev pr (A B : S) : H (prod A B) A := ⟨Prod.fst, fun _ t b => b = t.1 ∧ t.2 = B.z, by simp [prod], fun _ ⟨a,b⟩ => by simp [prod,eq_comm]⟩
abbrev cp (A B : S) : H (prod A B) (prod (prod A B) B) := ⟨fun s => (s,s.2), fun _ t b => b.1.1 = t.1 ∧ ((b.1.2 = t.2 ∧ b.2 = B.z) ∨ (b.1.2 = B.z ∧ b.2 = t.2)), fun _ ⟨⟨a,b⟩,c⟩ => by simp [prod,and_assoc], fun _ ⟨a,b⟩ => by simp [prod,eq_comm]⟩
lemma laws (A B X Y : S) (f : H A X) (g : H B Y) :
  seq (bi f (ident B)) (pr X B) = seq (pr A B) f ∧
  seq (bi f (ident B)) (cp X B) = seq (cp A B) (bi (bi f (ident B)) (ident B)) ∧
  seq (cp A B) (bi (cp A B) (ident B)) = seq (cp A B) (cp (prod A B) B) ∧
  seq (cp A B) (pr (prod A B) B) = ident (prod A B) ∧
  seq (cp A B) (bi (pr A B) (ident B)) = ident (prod A B) ∧
  seq (bi (ident A) g) (pr A Y) = pr A B ∧
  seq (bi (ident A) g) (cp A Y) = seq (cp A B) (seq (bi (ident (prod A B)) g) (bi (bi (ident A) g) (ident Y))) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> apply hext <;> intros <;> first | rfl | simp only [seq,bi,pr,cp,ident,prod,Prod.exists,Prod.ext_iff,id_eq]
  all_goals simp [and_or_left,or_and_right,exists_or,and_assoc,exists_and_left,exists_and_right,g.t,g.l] <;> try grind
def G (B : O.{u}) : Comonad.{v} O.{u} where
  toFunctor := tensorRight B
  ε := { app := fun A => pr (ev A) (ev B), naturality := fun _ _ f => (laws _ _ _ _ f (ident (ev B))).1 }
  δ := { app := fun A => cp (ev A) (ev B), naturality := fun _ _ f => (laws _ _ _ _ f (ident (ev B))).2.1 }
  coassoc A := (laws _ _ _ _ (ident (ev A)) (ident (ev B))).2.2.1
  left_counit A := (laws _ _ _ _ (ident (ev A)) (ident (ev B))).2.2.2.1
  right_counit A := (laws _ _ _ _ (ident (ev A)) (ident (ev B))).2.2.2.2.1
def gm {B Y : O.{u}} (f : B ⟶ Y) : G.{u,v} B ⟶ G Y where
  toNatTrans := (tensoringRight O).map f
  app_ε A := (laws _ _ _ _ (ident (ev A)) f).2.2.2.2.2.1
  app_δ A := (laws _ _ _ _ (ident (ev A)) f).2.2.2.2.2.2
abbrev mix (A : S) (on : Prop) : H A (prod A A) := ⟨fun p => (p,p), fun _ t b => b.1 = t ∧ b.2 = t ∧ (t = A.z ∨ on), fun _ ⟨_,_⟩ => by simp [prod], fun _ t => by simp [prod,eq_comm]; tauto⟩
abbrev sw (A : S) : H (prod A A) (prod A A) := ⟨Prod.swap, fun _ a b => b = a.swap, by simp [prod], fun _ ⟨_,_⟩ => by simp [prod,Prod.swap,eq_comm,and_comm]⟩
lemma same (A : S) : seq (mix A True) (pr A A) = seq (mix A False) (pr A A) ∧ seq (mix A True) (seq (sw A) (pr A A)) = seq (mix A False) (seq (sw A) (pr A A)) := by
  constructor <;> apply hext <;> intros <;> first | rfl | simp [seq,mix,pr,sw,prod,Prod.exists,Prod.swap,Prod.ext_iff,and_assoc,exists_and_left,exists_and_right]
lemma bad : ¬ Nonempty (IsLimit (BinaryFan.mk ((G.{u,v} O.atom).ε.app O.atom) ((β_ O.atom O.atom).hom ≫ (G O.atom).ε.app O.atom))) := by
  rintro ⟨h⟩
  let f : O.atom ⟶ O.mul O.atom O.atom := mix (ev.{u,v} O.atom) True
  let g : O.atom ⟶ O.mul O.atom O.atom := mix (ev.{u,v} O.atom) False
  have eq : f = g := BinaryFan.IsLimit.hom_ext h (same (ev O.atom)).1 (same (ev O.atom)).2
  have q := congrArg (fun k : H (ev.{u,v} O.atom) (prod (ev O.atom) (ev O.atom)) => k.r PUnit.unit ⟨true⟩ (⟨true⟩,⟨true⟩)) eq
  simpa [f,g,mix] using q
def e0 (X : O.{u}) : (G.{u,v} X).toFunctor ≅ tensorRight X := Iso.refl _
lemma gmf {X Y : O.{u}} (f : X ⟶ Y) : (gm.{u,v} f).toNatTrans = (e0 X).hom ≫ (tensoringRight O).map f ≫ (e0 Y).inv := by
  let t := (tensoringRight O).map f
  change t = 𝟙 (tensorRight X) ≫ t ≫ 𝟙 (tensorRight Y)
  simp
lemma pj (A B : O.{u}) : OMA.S_mo_438215.counitProjection G.{u,v} e0 A B = (G B).ε.app A := Category.id_comp ((G B).ε.app A)
lemma bad' : ¬ Nonempty (IsLimit (BinaryFan.mk (OMA.S_mo_438215.counitProjection G.{u,v} e0 O.atom O.atom) ((β_ O.atom O.atom).hom ≫ OMA.S_mo_438215.counitProjection G e0 O.atom O.atom))) := by
  rw [pj]; exact bad
section
open CategoryTheory.Category OMA.S_mo_438215
variable {C : Type*} [Category C] {L R K T : C ⥤ C}
def low (a : L ⊣ R) {X Y} (f : X ⟶ R.obj Y) := L.map f ≫ a.counit.app Y
lemma inj (a : L ⊣ R) {X Y} : Function.Injective (@low _ _ L R a X Y) := (a.homEquiv _ _).symm.injective
lemma low_pre (a : L ⊣ R) {X Y Z} (f : X ⟶ Y) (g : Y ⟶ R.obj Z) : low a (f ≫ g) = L.map f ≫ low a g := by simp [low]
lemma low_map (a : L ⊣ R) {X Y} (g : X ⟶ Y) : low a (R.map g) = a.counit.app X ≫ g := by simp [low]
lemma low_conj (a : L ⊣ R) (b : K ⊣ T) (n : K ⟶ L) {X Y} (f : X ⟶ R.obj Y) : low b (f ≫ (conjugateEquiv a b n).app Y) = n.app X ≫ low a f := by
  rw [low_pre]; unfold low; rw [conjugateEquiv_counit, ← assoc, n.naturality, assoc]
variable (G : Comonad C) {R : C ⥤ C} (a : G.toFunctor ⊣ R)
abbrev eta := conjugateEquiv Adjunction.id a G.ε
abbrev mu := conjugateEquiv (a.comp a) a G.δ
lemma lunit {X Y : C} (f : X ⟶ Y) : low a (f ≫ (eta G a).app Y) = G.ε.app X ≫ f := by simpa [low, Adjunction.id] using low_conj Adjunction.id a G.ε f
lemma lmul {X Y : C} (f : X ⟶ R.obj (R.obj Y)) : low a (f ≫ (mu G a).app Y) = G.δ.app X ≫ low a (low a f) := by
  rw [low_conj (a.comp a) a G.δ f]; simp [low, Adjunction.comp_counit_app]
lemma low_id (a : L ⊣ R) (X : C) : low a (𝟙 (R.obj X)) = a.counit.app X := by simp [low]
lemma lone (X : C) : low a ((eta G a).app X) = G.ε.app X := by simpa using lunit G a (𝟙 X)
lemma ltwo (X : C) : low a ((mu G a).app X) = G.δ.app _ ≫ low a (a.counit.app (R.obj X)) := by simpa [low_id] using lmul G a (𝟙 (R.obj (R.obj X)))
abbrev monOf : CategoryTheory.Monad C where
  toFunctor := R
  η := eta G a
  μ := mu G a
  left_unit X := by apply inj a; rw [lmul, lone]; simp [low]
  right_unit X := by apply inj a; rw [lmul, low_map, lunit]; simp [low]
  assoc X := by apply inj a; rw [lmul, lmul, low_map, lmul, ltwo, low_pre]; simp only [← assoc]; exact congrArg (· ≫ _) (G.coassoc _).symm
abbrev homOf {G H : Comonad C} {R T : C ⥤ C} (a : G.toFunctor ⊣ R) (b : H.toFunctor ⊣ T) (n : G ⟶ H) : monOf H b ⟶ monOf G a where
  toNatTrans := conjugateEquiv b a n.toNatTrans
  app_η X := by apply inj a; rw [low_conj b a, lone, lone]; exact n.app_ε _
  app_μ X := by apply inj a; rw [low_conj b a, ltwo, lmul, low_conj b a, low_map, low_pre, low_conj b a]; simp [low, ← assoc]
variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
lemma pack (F : C → Comonad C) (e : ∀ X, (F X).toFunctor ≅ tensorRight X)
    (d : ∀ {X Y : C}, (X ⟶ Y) → (F X ⟶ F Y))
    (hd : ∀ {X Y : C} (f : X ⟶ Y), (d f).toNatTrans = (e X).hom ≫ (tensoringRight C).map f ≫ (e Y).inv) :
    ∃ (M : C → CategoryTheory.Monad C) (i : ∀ X, (M X).toFunctor ≅ ihom X),
      let a := fun X => actionAdjunction X (e X) (i X)
      (∀ X, conjugateEquiv Adjunction.id (a X) (F X).ε = (M X).η ∧ conjugateEquiv ((a X).comp (a X)) (a X) (F X).δ = (M X).μ) ∧
      (∀ X Y (f : X ⟶ Y), ∃ (g : F X ⟶ F Y) (m : M Y ⟶ M X), g.toNatTrans = (e X).hom ≫ (tensoringRight C).map f ≫ (e Y).inv ∧ m.toNatTrans = conjugateEquiv (a Y) (a X) g.toNatTrans) := by
  let a X := actionAdjunction X (e X) (Iso.refl (ihom X))
  exact ⟨fun X => monOf (F X) (a X), fun X => Iso.refl _, fun _ => ⟨rfl,rfl⟩, fun X Y f => ⟨d f, homOf (a X) (a Y) (d f), hd f, rfl⟩⟩
lemma iu : Nonempty (ihom (𝟙_ C) ≅ 𝟭 C) := ⟨conjugateIsoEquiv (ihom.adjunction _) Adjunction.id (leftUnitorNatIso C).symm⟩
end
end Ray
open Ray

theorem OMA.solution : type_of% @OMA.S_mo_438215.main := by
  intro h
  obtain ⟨M,i,hm,hn⟩ := pack G e0 (fun f => gm f) (fun f => gmf f)
  exact bad' (h O G M e0 i ⟨rightUnitorNatIso O⟩ iu hm hn O.atom O.atom)
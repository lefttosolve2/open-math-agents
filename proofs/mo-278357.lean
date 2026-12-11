import OMAStatements.S_mo_278357
import Mathlib

open OMA.S_mo_278357

namespace OMA.P_mo_278357

theorem pActCongr {M : Multicategory} (P : MulPsh M) {L R R' D : List M.Obj} {a : M.Obj}
    (h : R = R') {p : P.obj (L ++ a :: R)} {p' : P.obj (L ++ a :: R')}
    (hp : HEq p p') (g : M.Hom D a) :
    HEq (P.act p g) (P.act p' g) := by
  subst R'
  cases hp
  rfl

theorem pAppCongr {M : Multicategory} {P Q : MulPsh M} (F : MulPshHom P Q)
    {L L' : List M.Obj} (h : L = L') {f : P.obj L} {g : P.obj L'}
    (hf : HEq f g) : HEq (F.app L f) (F.app L' g) := by
  subst L'
  cases hf
  rfl

def pYon {M : Multicategory} (X : M.Obj) (P : MulPsh M) (p : P.obj [X]) :
    MulPshHom (repPsh M X) P where
  app Γ f := (List.append_nil Γ) ▸ P.act (ΓL := []) (ΓR := []) p f
  nat := by
    intro L R D a f g
    apply eq_of_heq
    simp only [repPsh, eqRec_heq_iff]
    refine (P.act_subst_seq (ΔL := []) (ΔR := []) p f g).symm.trans ?_
    apply pActCongr P (List.append_nil R) _ g
    simp only [eqRec_heq_iff, heq_eqRec_iff] <;> exact HEq.rfl

theorem pHomExt {M : Multicategory} {P Q : MulPsh M} {F G : MulPshHom P Q}
    (h : F.app = G.app) : F = G := by
  cases F
  cases G
  cases h
  rfl

def pYonIso (M : Multicategory) (X : M.Obj) (P : MulPsh M) :
    TypeIso (MulPshHom (repPsh M X) P) (P.obj [X]) where
  toFun F := F.app [X] (M.id X)
  invFun := pYon X P
  left_inv F := by
    apply pHomExt
    funext Γ f
    apply eq_of_heq
    simp only [pYon, eqRec_heq_iff]
    refine (heq_of_eq (F.nat (ΓL := []) (ΓR := []) (M.id X) f).symm).trans ?_
    apply pAppCongr F (List.append_nil Γ)
    exact M.subst_id_left f
  right_inv p := by
    change (List.append_nil [X]) ▸ P.act (ΓL := []) (ΓR := []) p (M.id X) = p
    simp [P.act_id]

theorem cPostCongr {M : Multicategory} (Q : CtxCopsh M)
    {L L' R R' DL DR : List M.Obj} {b c : M.Obj} (hL : L = L') (hR : R = R')
    {q : Q.obj L R b} {q' : Q.obj L' R' b} (hq : HEq q q')
    (g : M.Hom (DL ++ b :: DR) c) :
    HEq (Q.post g q) (Q.post g q') := by
  subst L'
  subst R'
  cases hq
  rfl

theorem cPreLCongr {M : Multicategory} (Q : CtxCopsh M)
    {L R R' D L2 L2' : List M.Obj} {a b : M.Obj}
    (hL : L2 = L2') (hR : R = R') {p : Q.obj (L ++ a :: L2) R b}
    {p' : Q.obj (L ++ a :: L2') R' b} (hp : HEq p p') (f : M.Hom D a) :
    HEq (Q.preL p f) (Q.preL p' f) := by
  subst L2'
  subst R'
  cases hp
  rfl

theorem cPreRCongr {M : Multicategory} (Q : CtxCopsh M)
    {L L' R R' R2 D : List M.Obj} {a b : M.Obj}
    (hL : L = L') (hR : R = R') {p : Q.obj L (R ++ a :: R2) b}
    {p' : Q.obj L' (R' ++ a :: R2) b} (hp : HEq p p') (f : M.Hom D a) :
    HEq (Q.preR p f) (Q.preR p' f) := by
  subst L'
  subst R'
  cases hp
  rfl

theorem cAppCongr {M : Multicategory} {Q Q' : CtxCopsh M} (F : CtxCopshHom Q Q')
    {L L' R R' : List M.Obj} {b : M.Obj} (hL : L = L') (hR : R = R')
    {q : Q.obj L R b} {q' : Q.obj L' R' b} (hq : HEq q q') :
    HEq (F.app L R b q) (F.app L' R' b q') := by
  subst L'
  subst R'
  cases hq
  rfl

def cYon {M : Multicategory} (X : M.Obj) (Q : CtxCopsh M) (q : Q.obj [] [] X) :
    CtxCopshHom (repCtxCopsh M X) Q where
  app L R b f := (List.append_nil L) ▸ Q.post (ΓL := []) (ΓR := []) f q
  nat_post := by
    intro DL DR L R b c g f
    apply eq_of_heq
    simp only [eqRec_heq_iff]
    refine (Q.post_post (ΓL := []) (ΓR := []) g f q).symm.trans ?_
    apply cPostCongr Q (List.append_nil L) rfl _ g
    simp only [heq_eqRec_iff] <;> exact HEq.rfl
  nat_preL := by
    intro L1 L2 R D a b g f
    apply eq_of_heq
    simp only [eqRec_heq_iff]
    refine (Q.preL_post (ΓL := []) (ΓR := []) g q f).symm.trans ?_
    apply cPreLCongr Q (List.append_nil L2) rfl _ f
    simp only [eqRec_heq_iff, heq_eqRec_iff] <;> exact HEq.rfl
  nat_preR := by
    intro L R1 R2 D a b g f
    apply eq_of_heq
    simp only [eqRec_heq_iff]
    refine (Q.preR_post (ΓL := []) (ΓR := []) g q f).symm.trans ?_
    apply cPreRCongr Q (List.append_nil L) rfl _ f
    simp only [eqRec_heq_iff, heq_eqRec_iff] <;> exact HEq.rfl

theorem cHomExt {M : Multicategory} {P Q : CtxCopsh M} {F G : CtxCopshHom P Q}
    (h : F.app = G.app) : F = G := by
  cases F
  cases G
  cases h
  rfl

def cYonIso (M : Multicategory) (X : M.Obj) (Q : CtxCopsh M) :
    TypeIso (CtxCopshHom (repCtxCopsh M X) Q) (Q.obj [] [] X) where
  toFun F := F.app [] [] X (M.id X)
  invFun := cYon X Q
  left_inv F := by
    apply cHomExt
    funext L R b f
    apply eq_of_heq
    simp only [cYon, eqRec_heq_iff]
    rw [← F.nat_post (ΓL := []) (ΓR := []) f (M.id X)]
    apply cAppCongr F (List.append_nil L) rfl
    simp only [repCtxCopsh, eqRec_heq_iff]
    change M.Hom (L ++ X :: R) b at f
    exact rec_heq_of_heq (C := fun l : List M.Obj => M.Hom l b)
      (by simp : L ++ ([X] ++ R) = (L ++ []) ++ X :: R)
      (heq_of_eq (M.subst_id_right (ΓL := L) (ΓR := R) f))
  right_inv q := by
    change Q.post (ΔL := []) (ΔR := []) (M.id X) q = q
    exact eq_of_heq (Q.post_id q)

theorem meetRep (x : Diamond) (n : Nat) :
    Diamond.meetList (List.replicate (n+1) x) = x := by
  induction n with
  | zero => cases x <;> rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change Diamond.meet x (Diamond.meetList (List.replicate (n+1) x)) = x
    rw [ih]
    cases x <;> rfl

theorem meetTop (n : Nat) : Diamond.meetList (List.replicate n Diamond.top) = Diamond.top := by
  cases n with
  | zero => rfl
  | succ n => exact meetRep .top n

def naiveIso : NaiveCopshIso (repNaiveCopsh diamondMul .top)
    (naiveCoprodCopsh diamondMul .a .b) where
  isoAt n C := {
    toFun := fun h m l hml => by
      have hh := h.down
      change Diamond.le (Diamond.meetList (List.replicate n .top)) C at hh
      rw [meetTop] at hh
      have hc : C = .top := by cases C <;> first | rfl | cases hh
      subst C
      refine ⟨?_⟩
      change Diamond.le (Diamond.meetList (List.replicate m .a ++ List.replicate l .b)) .top
      generalize Diamond.meetList (List.replicate m .a ++ List.replicate l .b) = x
      cases x <;> rfl
    invFun := fun h => by
      have ha := (h n 0 (Nat.add_zero n)).down
      have hb := (h 0 n (Nat.zero_add n)).down
      change Diamond.le (Diamond.meetList (List.replicate n .a ++ List.replicate 0 .b)) C at ha
      change Diamond.le (Diamond.meetList (List.replicate 0 .a ++ List.replicate n .b)) C at hb
      simp only [List.replicate_zero, List.append_nil, List.nil_append] at ha hb
      refine ⟨?_⟩
      change Diamond.le (Diamond.meetList (List.replicate n .top)) C
      rw [meetTop]
      cases n with
      | zero => exact ha
      | succ n =>
        rw [meetRep] at ha hb
        cases C <;> simp [Diamond.le, Diamond.meet] at ha hb ⊢
    left_inv := fun x => by
      exact @Subsingleton.elim (PLift (Diamond.le (Diamond.meetList (List.replicate n .top)) C)) inferInstance _ _
    right_inv := fun x => by
      funext m l h
      exact @Subsingleton.elim (PLift (Diamond.le (Diamond.meetList (List.replicate m .a ++ List.replicate l .b)) C)) inferInstance _ _ }

theorem diamondFail : ¬ Nonempty (TypeIso (diamondMul.Hom [.top, .c] .bot)
    (diamondMul.Hom [.a, .c] .bot × diamondMul.Hom [.b, .c] .bot)) := by
  rintro ⟨e⟩
  have h := (e.invFun (⟨rfl⟩, ⟨rfl⟩)).down
  cases h

theorem boolAppend (L R : List Bool) : boolMeetList (L ++ R) = (boolMeetList L && boolMeetList R) := by
  induction L with
  | nil => simp [boolMeetList]
  | cons a L ih => simp [boolMeetList, ih, Bool.and_assoc]

def boolFalse (L R : List Bool) (b : Bool) : boolMul.Hom (L ++ false :: R) b :=
  ⟨Or.inl (by simp [boolAppend, boolMeetList])⟩

theorem boolEq (L : List Bool) (b : Bool) (x y : boolMul.Hom L b) : x = y := by
  change PLift (boolMeetList L = false ∨ b = true) at x y
  exact Subsingleton.elim x y

def boolIso : CtxCopshIso (repCtxCopsh boolMul true) (coprodCtxCopsh boolMul false true) where
  toHom := {
    app := fun L R b f => (boolFalse L R b, f)
    nat_post := by intros; exact Prod.ext (boolEq _ _ _ _) (boolEq _ _ _ _)
    nat_preL := by intros; exact Prod.ext (boolEq _ _ _ _) (boolEq _ _ _ _)
    nat_preR := by intros; exact Prod.ext (boolEq _ _ _ _) (boolEq _ _ _ _) }
  invHom := {
    app := fun _ _ _ f => f.2
    nat_post := by intros; exact boolEq _ _ _ _
    nat_preL := by intros; exact boolEq _ _ _ _
    nat_preR := by intros; exact boolEq _ _ _ _ }
  left_inv := by intros; exact boolEq _ _ _ _
  right_inv := by intros; exact Prod.ext (boolEq _ _ _ _) (boolEq _ _ _ _)

theorem diamondNo (S : Diamond) :
    ¬ Nonempty (CtxCopshIso (repCtxCopsh diamondMul S) (coprodCtxCopsh diamondMul .a .b)) := by
  rintro ⟨e⟩
  have h := e.toHom.app [] [] S (diamondMul.id S)
  have ha := h.1.down
  have hb := h.2.down
  change Diamond.le .a S at ha
  change Diamond.le .b S at hb
  have hs : S = .top := by cases S <;> simp [Diamond.le, Diamond.meet] at ha hb ⊢
  subst S
  have hbad := (e.invHom.app [] [.c] .bot (⟨rfl⟩, ⟨rfl⟩)).down
  cases hbad

end OMA.P_mo_278357

open OMA.P_mo_278357

theorem OMA.solution : type_of% @OMA.S_mo_278357.main := by
  refine ⟨fun M X P => ⟨pYonIso M X P⟩, ?_, ⟨⟨naiveIso⟩, diamondFail⟩,
    fun M X Q => ⟨cYonIso M X Q⟩, ?_, ⟨⟨boolIso⟩, diamondNo⟩⟩
  · rintro M A B P ⟨e⟩ Γ
    exact ⟨⟨e.toHom.app Γ, e.invHom.app Γ, e.left_inv Γ, e.right_inv Γ⟩⟩
  · rintro M A B S ⟨e⟩
    have h : ∀ L R D, Nonempty (TypeIso (M.Hom (L ++ S :: R) D)
        (M.Hom (L ++ A :: R) D × M.Hom (L ++ B :: R) D)) :=
      fun L R D => ⟨⟨e.toHom.app L R D, e.invHom.app L R D, e.left_inv L R D, e.right_inv L R D⟩⟩
    exact ⟨h, fun C D => h [] [C] D⟩

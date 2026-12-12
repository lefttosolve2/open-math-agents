import OMAStatements.S_mo_162809
import Mathlib

-- Problem: mo-162809
-- Upstream: https://mathoverflow.net/questions/162809
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_162809
open OMA.S_mo_162809

lemma stronger (W : WaldhausenCat) (C : CylinderData W)
    (h : IsGunnarCylinder W C) : IsWeibelCylinder W C := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · intro f g a ha hb
    obtain ⟨P,x,t,H,ht⟩ := W.pushout_exists a.srcMap (C.j1 f) ha
    obtain ⟨Q,y,s,K,hs⟩ := W.pushout_exists a.dstMap (W.cat.comp (C.j2 f) t) hb
    have L : IsRelCylPushout W C a (W.cat.comp x s) (W.cat.comp t s) y := by
      refine ⟨by rw [← W.cat.assoc, H.1, W.cat.assoc], by rw [K.1,W.cat.assoc],?_⟩
      intro R u w v e d
      obtain ⟨m,mx,mt,mu⟩ := H.2 u w e
      obtain ⟨n,ny,ns,nu⟩ := K.2 v m (by rw [W.cat.assoc,mt,d])
      refine ⟨n,by rw [W.cat.assoc,ns,mx],by rw [W.cat.assoc,ns,mt],ny,?_⟩
      intro l lx lt ly
      exact nu l ly (mu _ (by rw [← W.cat.assoc,lx]) (by rw [← W.cat.assoc,lt]))
    obtain ⟨k,kx,kt,ky,_⟩ := L.2.2 (C.j1 g) (C.TMap a) (C.j2 g) (C.j1_nat a) (C.j2_nat a)
    have hk := W.cof_of_iso (h₄ a _ _ _ k L kx kt ky)
    rw [← kt]
    exact W.cof_comp (W.cof_comp ht hs) hk
  · intro f g a Q x t y k _ _ L e d b
    exact W.cof_of_iso (h₄ a x t y k L e d b)

noncomputable section

structure Pt where
  S : Set ℕ
  z : S

structure Map (X Y : Pt) where
  fn : X.S → Y.S
  base : fn X.z = Y.z

lemma extM {X Y : Pt} {u v : Map X Y} (e : ∀ a, u.fn a = v.fn a) : u = v := by
  cases u
  cases v
  congr
  exact funext e

def mul {X Y Z : Pt} (f : Map X Y) (g : Map Y Z) : Map X Z :=
  ⟨fun x => g.fn (f.fn x), by rw [f.base,g.base]⟩

def D : SmallCat where
  Obj := Pt
  Hom := Map
  id _X := ⟨id,rfl⟩
  comp := mul
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def O : Pt := ⟨{0},⟨0,rfl⟩⟩
def nul (X Y : Pt) : Map X Y := ⟨fun _ => Y.z,rfl⟩

lemma initial {X : Pt} (u : Map O X) : u = nul O X := by
  apply extM
  intro a
  have e : a = O.z := Subtype.ext (show a.val = 0 from a.property)
  rw [e]
  exact u.base

lemma terminal {X : Pt} (u : Map X O) : u = nul X O := by
  apply extM
  intro a
  exact Subtype.ext (show (u.fn a).val = 0 from (u.fn a).property)

lemma pack (A : Type) [Countable A] (a : A) :
    ∃ (X : Pt) (e : A ≃ X.S), e a = X.z := by
  obtain ⟨f,h⟩ := Countable.exists_injective_nat A
  exact ⟨⟨Set.range f,Equiv.ofInjective f h a⟩,Equiv.ofInjective f h,rfl⟩

lemma po {Z X Y : Pt} (f : Map Z X) (g : Map Z Y) :
    ∃ (P : Pt) (i : Map X P) (j : Map Y P), IsPushout D f g i j := by
  let r : X.S ⊕ Y.S → X.S ⊕ Y.S → Prop :=
    fun a b => ∃ z, a = Sum.inl (f.fn z) ∧ b = Sum.inr (g.fn z)
  let q := Quot.mk r
  have eq (z) : q (.inl (f.fn z)) = q (.inr (g.fn z)) := Quot.sound ⟨z,rfl,rfl⟩
  obtain ⟨P,e,he⟩ := pack (Quot r) (q (.inl X.z))
  let i : Map X P := ⟨fun x => e (q (.inl x)),he⟩
  let j : Map Y P := ⟨fun y => e (q (.inr y)),by rw [← g.base,← eq,f.base,he]⟩
  refine ⟨P,i,j,extM (fun z => congrArg e (eq z)),?_⟩
  intro R u v h
  change Pt at R
  change Map X R at u
  change Map Y R at v
  let l : Quot r → R.S := Quot.lift (Sum.elim u.fn v.fn) (by
    rintro _ _ ⟨z,rfl,rfl⟩
    exact congrArg (fun m : Map Z R => m.fn z) h)
  let k : Map P R := ⟨fun p => l (e.symm p),by rw [← he,e.symm_apply_apply]; exact u.base⟩
  refine ⟨k,extM ?_,extM ?_,?_⟩
  · intro x
    change l (e.symm (e (q (.inl x)))) = _
    rw [e.symm_apply_apply]
    rfl
  · intro y
    change l (e.symm (e (q (.inr y)))) = _
    rw [e.symm_apply_apply]
    rfl
  · intro m a b
    apply extM
    intro p
    obtain ⟨t,rfl⟩ := e.surjective p
    change (m : Map P R).fn (e t) = l (e.symm (e t))
    rw [e.symm_apply_apply]
    induction t using Quot.ind with
    | mk s =>
      cases s with
      | inl x => exact congrArg (fun d : Map X R => d.fn x) a
      | inr y => exact congrArg (fun d : Map Y R => d.fn y) b


def W : WaldhausenCat where
  cat := D
  zero := O
  toZero X := nul X O
  fromZero X := nul O X
  toZero_unique := terminal
  fromZero_unique := initial
  Cof _ := True
  Weq _ := True
  cof_of_iso _ := trivial
  cof_comp _ _ := trivial
  cof_fromZero _ := trivial
  weq_of_iso _ := trivial
  weq_comp _ _ := trivial
  pushout_exists f g _ := by
    obtain ⟨P,i,j,h⟩ := po f g
    exact ⟨P,i,j,h,trivial⟩
  gluing := by intros; trivial

def prod (X Y : Pt) := (pack (X.S × Y.S) (X.z,Y.z)).choose
def enc (X Y : Pt) : X.S × Y.S ≃ (prod X Y).S :=
  (pack (X.S × Y.S) (X.z,Y.z)).choose_spec.choose
lemma encZ (X Y : Pt) : enc X Y (X.z,Y.z) = (prod X Y).z :=
  (pack (X.S × Y.S) (X.z,Y.z)).choose_spec.choose_spec
lemma decZ (X Y : Pt) : (enc X Y).symm (prod X Y).z = (X.z,Y.z) :=
  (enc X Y).symm_apply_eq.mpr (encZ X Y).symm

def pm {X Y U V : Pt} (a : Map X U) (b : Map Y V) : Map (prod X Y) (prod U V) :=
  ⟨fun p => enc U V (a.fn ((enc X Y).symm p).1,b.fn ((enc X Y).symm p).2),
    by rw [decZ]; exact (congrArg (enc U V) (Prod.ext a.base b.base)).trans (encZ U V)⟩
def left {X Y : Pt} (f : Map X Y) : Map X (prod X Y) :=
  ⟨fun x => enc X Y (x,f.fn x),by rw [f.base,encZ]⟩
def right (X Y : Pt) : Map Y (prod X Y) :=
  ⟨fun y => enc X Y (X.z,y),encZ X Y⟩
def proj (X Y : Pt) : Map (prod X Y) Y :=
  ⟨fun p => ((enc X Y).symm p).2,by rw [decZ]⟩

def C : CylinderData W where
  T f := prod f.src f.dst
  TMap a := pm a.srcMap a.dstMap
  TMap_id := by
    intro f
    apply extM
    intro p
    exact (enc f.src f.dst).apply_symm_apply p
  TMap_comp := by
    intro f g h a b
    apply extM
    intro p
    simp only [W,D,mul,pm,Equiv.symm_apply_apply]
  j1 f := left f.mor
  j2 f := right f.src f.dst
  p f := proj f.src f.dst
  p_j1 := by
    intro f
    apply extM
    intro p
    simp only [W,D,mul,left,proj,Equiv.symm_apply_apply]
  p_j2 := by
    intro f
    apply extM
    intro p
    simp only [W,D,mul,right,proj,Equiv.symm_apply_apply,id_eq]
  j1_nat := by
    intro f g a
    apply extM
    intro p
    have e := congrArg (fun m : Map f.src g.dst => m.fn p) a.comm
    simp only [W,D,mul,left,pm,Equiv.symm_apply_apply] at e ⊢
    rw [e]
  j2_nat := by
    intro f g a
    apply extM
    intro p
    simp only [W,D,mul,right,pm,Equiv.symm_apply_apply,Map.base]
  p_nat := by
    intro f g a
    apply extM
    intro p
    simp only [W,D,mul,proj,pm,Equiv.symm_apply_apply]
  zero_iso := by
    intro A
    apply extM
    intro p
    obtain ⟨⟨x,y⟩,rfl⟩ := (enc O A).surjective p
    have hx : x = O.z := Subtype.ext (show x.val = 0 from x.property)
    subst x
    change enc O A (O.z, ((enc O A).symm (enc O A (O.z,y))).2) = enc O A (O.z,y)
    rw [Equiv.symm_apply_apply]


def N : Pt := ⟨Set.univ,⟨0,Set.mem_univ _⟩⟩
def F (X Y : Pt) : Arrow D := ⟨X,Y,nul X Y⟩
def sq {X Y U V : Pt} (a : Map X U) (b : Map Y V) :
    ArrowHom D (F X Y) (F U V) := ⟨a,b,extM (fun _ => b.base)⟩

def test : Map (prod N N) N :=
  ⟨fun p => ⟨((enc N N).symm p).1.val * ((enc N N).symm p).2.val,Set.mem_univ _⟩,
    by rw [decZ]; rfl⟩

lemma diff : test ≠ nul (prod N N) N := by
  intro h
  let a : N.S := ⟨1,Set.mem_univ _⟩
  have e := congrArg (fun m : Map (prod N N) N => (m.fn (enc N N (a,a))).val) h
  change ((enc N N).symm (enc N N (a,a))).1.val *
    ((enc N N).symm (enc N N (a,a))).2.val = 0 at e
  rw [Equiv.symm_apply_apply] at e
  exact Nat.one_ne_zero e

lemma axisL (x : N.S) : test.fn (enc N N (x,N.z)) = N.z := by
  apply Subtype.ext
  simp only [test,Equiv.symm_apply_apply]
  exact Nat.mul_zero _
lemma axisR (y : N.S) : test.fn (enc N N (N.z,y)) = N.z := by
  apply Subtype.ext
  simp only [test,Equiv.symm_apply_apply]
  exact Nat.zero_mul _

lemma joint {Z X Y P R : Pt} {f : Map Z X} {g : Map Z Y}
    {i : Map X P} {j : Map Y P} (h : IsPushout D f g i j)
    {u v : Map P R} (a : mul i u = mul i v) (b : mul j u = mul j v) : u = v := by
  obtain ⟨_,_,_,uniq⟩ := h.2 (D.comp i v) (D.comp j v)
    (congrArg (fun m : Map Z P => mul m v) h.1)
  exact (uniq u a b).trans (uniq v rfl rfl).symm

lemma noG : ¬ IsGunnarCylinder W C := by
  intro h
  let a := sq (nul O N) (nul O N)
  obtain ⟨P,i,j,H⟩ := po (nul O N) (nul O N)
  have tiny {X : Pt} (u : Map (prod O O) X) : u = nul _ _ := by
    apply extM
    intro p
    obtain ⟨⟨x,y⟩,rfl⟩ := (enc O O).surjective p
    have hx : x = O.z := Subtype.ext (show x.val = 0 from x.property)
    have hy : y = O.z := Subtype.ext (show y.val = 0 from y.property)
    subst x y
    rw [encZ]
    exact u.base
  have L : IsRelCylPushout W C a i (nul (prod O O) P) j := by
    refine ⟨(initial _).trans (initial _).symm,(initial _).trans (initial _).symm,?_⟩
    intro R u w v _ _
    obtain ⟨m,e,d,k⟩ := H.2 u v ((initial _).trans (initial _).symm)
    exact ⟨m,e,(tiny _).trans (tiny w).symm,d,fun l r _ s => k l r s⟩
  obtain ⟨k,e,d,b,_⟩ := L.2.2 _ _ _ (C.j1_nat a) (C.j2_nat a)
  obtain ⟨l,_,hl⟩ := h.2.2.2 a _ _ _ k L e d b
  apply diff
  have eq : D.comp k test = D.comp k (nul (prod N N) N) := by
    apply joint H
    · change mul (mul i k) test = nul N N
      change mul i k = left (nul N N) at e
      rw [e]
      exact extM axisL
    · change mul (mul j k) test = nul N N
      change mul j k = right N N at b
      rw [b]
      exact extM axisR
  have E := congrArg (fun m : Map P N => mul l m) eq
  change mul (mul l k) test = nul _ _ at E
  change mul l k = (⟨id,rfl⟩ : Map (prod N N) (prod N N)) at hl
  rw [hl] at E
  exact E

def ident (X : Pt) : Map X X := ⟨id,rfl⟩

lemma noW : ¬ IsWaldhausenCylinder W C := by
  intro h
  let a := sq (nul O N) (ident O)
  let b := sq (ident O) (nul O N)
  let c := sq (ident N) (nul O N)
  let d := sq (nul O N) (ident N)
  have s : IsPushout D a.srcMap b.srcMap c.srcMap d.srcMap := by
    refine ⟨rfl,?_⟩
    intro R u v e
    exact ⟨u,rfl,e,fun _ l _ => l⟩
  have t : IsPushout D a.dstMap b.dstMap c.dstMap d.dstMap := by
    refine ⟨rfl,?_⟩
    intro R u v e
    exact ⟨v,e.symm,rfl,fun _ _ l => l⟩
  have H := h.2.2.2.2.2 a b c d trivial trivial s t
  apply diff
  apply joint H
  · exact extM (fun p => axisL ((enc N O).symm p).1)
  · exact extM (fun p => axisR ((enc O N).symm p).2)

end
end OMA.Aux_mo_162809

open OMA.Aux_mo_162809 in
theorem OMA.solution : type_of% @OMA.S_mo_162809.main := by
  refine ⟨stronger,?_,W,C,?_,noG,noW⟩
  · rintro _ _ ⟨a,b,c,d,e,_⟩
    exact ⟨a,b,c,d,e⟩
  · exact ⟨by intros; trivial,by intros; trivial,by intros; trivial,
      by intros; trivial,by intros; trivial⟩

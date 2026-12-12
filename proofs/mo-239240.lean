import OMAStatements.S_mo_239240
import Mathlib

-- Problem: mo-239240
-- Upstream: https://mathoverflow.net/questions/239240
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_239240
open OMA.S_mo_239240
universe u
variable (A C : CochainComplex.{u})

instance grp (n : Nat) : AddCommGroup (C.X n) where
  add := C.add n
  zero := C.zero n
  neg := C.neg n
  add_assoc := C.add_assoc n
  zero_add := C.zero_add n
  add_zero x := (C.add_comm n _ _).trans (C.zero_add n x)
  add_comm := C.add_comm n
  neg_add_cancel := C.neg_add_cancel n
  nsmul := @nsmulRec _ ⟨C.zero n⟩ ⟨C.add n⟩
  zsmul := @zsmulRec _ ⟨C.zero n⟩ ⟨C.add n⟩ ⟨C.neg n⟩ (@nsmulRec _ ⟨C.zero n⟩ ⟨C.add n⟩)
  sub := fun x y => C.add n x (C.neg n y)

def prev : Nat → Type u
  | 0 => PUnit
  | n+1 => C.X n

instance pg : ∀ n, AddCommGroup (prev C n)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | n+1 => grp C n

def back : ∀ n, prev C n →+ C.X n
  | 0 => 0
  | n+1 => { toFun := C.d n, map_zero' := by
               have e : C.d n 0 = C.d n 0 + C.d n 0 :=
                 (congrArg (C.d n) (zero_add (0 : C.X n))).symm.trans (C.d_add n _ _)
               exact (add_left_cancel ((add_zero _).trans e)).symm
             map_add' := C.d_add n }

abbrev T (n : Nat) := A.X n × C.X n × prev C n

def P : CochainComplex.{u} where
  X := T A C
  zero _ := 0
  add _ := (· + ·)
  neg _ := Neg.neg
  add_assoc _ := add_assoc
  zero_add _ := zero_add
  add_comm _ := add_comm
  neg_add_cancel _ := neg_add_cancel
  d n x := (A.d n x.1, 0, x.2.1)
  d_add n _ _ := Prod.ext (A.d_add n _ _) (Prod.ext (zero_add _).symm rfl)
  d_sq n _ := Prod.ext (A.d_sq n _) rfl

def inc : CochainMap A (P A C) where
  toFun _ x := (x, 0, 0)
  map_add _ _ _ := Prod.ext rfl (zero_add _).symm
  comm_d _ _ := rfl

def ret : CochainMap (P A C) A where
  toFun _ x := x.1
  map_add _ _ _ := rfl
  comm_d _ _ := rfl

def proj (f : CochainMap A C) : CochainMap (P A C) C where
  toFun n x := f.toFun n x.1 + x.2.1 + back C n x.2.2
  map_add n x y := by
    change f.toFun n (A.add n x.1 y.1) + (x.2.1 + y.2.1) +
      back C n (x.2.2 + y.2.2) = _
    rw [f.map_add, map_add]
    change f.toFun n x.1 + f.toFun n y.1 + _ + _ = _
    rw [show C.add n = (· + ·) from rfl]
    abel_nf
  comm_d n x := by
    have h : C.d n (back C n x.2.2) = 0 := by
      cases n with
      | zero => exact (back C 1).map_zero
      | succ k => exact C.d_sq k _
    change C.d n (C.add n (C.add n _ _) _) = f.toFun _ (A.d n x.1) + 0 + C.d n x.2.1
    rw [C.d_add, C.d_add, f.comm_d, h]
    simp [show C.add (n+1) = (· + ·) from rfl]

lemma reflHom (f g : CochainMap A C) (h : MapEq f g) : ChainHomotopic f g := by
  refine ⟨fun _ _ => 0, ?_, ?_⟩
  · intro x
    rw [h, C.add_comm, C.neg_add_cancel]
    rfl
  · intro n x
    have hz : C.d n 0 = 0 := (back C (n+1)).map_zero
    rw [hz, h, C.add_comm _ (g.toFun _ _), C.neg_add_cancel]
    exact C.zero_add _ _

lemma hom : ChainHomotopic ((inc A C).comp (ret A C)) (CochainMap.id (P A C)) := by
  refine ⟨fun n x => (0, -(x.2.2 : C.X n), 0), ?_, ?_⟩
  · intro x
    apply Prod.ext
    · exact (add_neg_cancel x.1).symm
    apply Prod.ext
    · exact (zero_add (-x.2.1)).symm
    exact Subsingleton.elim (α := PUnit) _ _
  · intro n x
    apply Prod.ext
    · change A.d n 0 + 0 = x.1 + -x.1
      rw [show A.d n 0 = 0 from (back A (n+1)).map_zero, add_zero, add_neg_cancel]
    apply Prod.ext
    · rfl
    · change -(x.2.2 : C.X n) + 0 = 0 + -x.2.2
      rw [zero_add, add_zero]

lemma quasi : IsQuasiIso (inc A C) := by
  intro n
  constructor
  · intro x _ h
    cases n with
    | zero => exact congrArg Prod.fst h
    | succ n =>
      obtain ⟨y, hy⟩ := h
      exact ⟨y.1, congrArg Prod.fst hy⟩
  · intro y hy
    refine ⟨y.1, congrArg Prod.fst hy, ?_⟩
    have e : y.2.1 = (0 : C.X n) := congrArg (fun z : T A C (n+1) => z.2.2) hy
    cases n with
    | zero =>
      apply Prod.ext
      · exact add_neg_cancel y.1
      apply Prod.ext
      · change 0 + -y.2.1 = (0 : C.X 0)
        rw [e, neg_zero, zero_add]
      exact Subsingleton.elim (α := PUnit) _ _
    | succ n =>
      refine ⟨(0, -(y.2.2 : C.X n), 0), ?_⟩
      apply Prod.ext
      · change A.d n 0 = y.1 + -y.1
        rw [add_neg_cancel]
        exact (back A (n+1)).map_zero
      apply Prod.ext
      · change (0 : C.X (n+1)) = 0 + -y.2.1
        rw [e, neg_zero, zero_add]
      · exact (zero_add (-(y.2.2 : C.X n))).symm

lemma factor (f : CochainMap A C) :
    ∃ (Q : CochainComplex.{u}) (i : CochainMap A Q) (p : CochainMap Q C),
      MapEq (p.comp i) f ∧ IsChainHomotopyEquiv i ∧ IsQuasiIso i ∧ IsDegreewiseSurj p := by
  refine ⟨P A C, inc A C, proj A C f, ?_,
    ⟨ret A C, reflHom A A _ _ (fun _ _ => rfl), hom A C⟩, quasi A C, ?_⟩
  · intro n x
    change f.toFun n x + 0 + back C n 0 = _
    simp
  · intro n y
    refine ⟨(0, -f.toFun n 0 + y, 0), ?_⟩
    change f.toFun n 0 + (-f.toFun n 0 + y) + back C n 0 = y
    simp

variable {A C} {B D : CochainComplex.{u}}

def lift (f : CochainMap A C) (g : CochainMap B C)
    (a : CochainMap D A) (b : CochainMap D B)
    (h : MapEq (f.comp a) (g.comp b)) : CochainMap D (strictPullback f g) where
  toFun n x := ⟨(a.toFun n x, b.toFun n x), h n x⟩
  map_add n x y := Subtype.ext (Prod.ext (a.map_add n x y) (b.map_add n x y))
  comm_d n x := Subtype.ext (Prod.ext (a.comm_d n x) (b.comm_d n x))

lemma corner {U V : CochainComplex.{u}} (f : CochainMap A C) (g : CochainMap B C)
    (i : CochainMap A U) (j : CochainMap B V)
    (p : CochainMap U C) (q : CochainMap V C)
    (hp : MapEq (p.comp i) f) (hq : MapEq (q.comp j) g)
    (a : CochainMap D A) (b : CochainMap D B) (h : MapEq (f.comp a) (g.comp b)) :
    ∃ (E : CochainComplex.{u}) (k : CochainMap D E) (w : CochainMap E (strictPullback p q)),
      IsChainHomotopyEquiv k ∧ IsDegreewiseSurj w ∧
      MapEq ((strictPullbackFst p q).comp (w.comp k)) (i.comp a) ∧
      MapEq ((strictPullbackSnd p q).comp (w.comp k)) (j.comp b) := by
  have e : MapEq (p.comp (i.comp a)) (q.comp (j.comp b)) :=
    fun n x => (hp n (a.toFun n x)).trans ((h n x).trans (hq n (b.toFun n x)).symm)
  obtain ⟨E,k,w,hw,hk,_,hs⟩ := factor _ _ (lift p q (i.comp a) (j.comp b) e)
  exact ⟨E,k,w,hk,hs,fun n x => congrArg (strictPullbackFst p q |>.toFun n) (hw n x),
    fun n x => congrArg (strictPullbackSnd p q |>.toFun n) (hw n x)⟩

lemma idQuasi (M : CochainComplex.{u}) : IsQuasiIso (CochainMap.id M) := by
  intro n
  refine ⟨fun _ _ h => h, ?_⟩
  intro x hx
  refine ⟨x, hx, ?_⟩
  change IsCoboundary M n (M.add n x (M.neg n x))
  rw [M.add_comm, M.neg_add_cancel]
  cases n with
  | zero => rfl
  | succ n => exact ⟨0, (back M (n+1)).map_zero⟩

end OMA.Aux_mo_239240

open OMA.S_mo_239240 OMA.Aux_mo_239240

theorem OMA.solution : type_of% @OMA.S_mo_239240.main := by
  refine ⟨factor, ?_, ?_⟩
  · intro A B C D E f g a b c d h l
    obtain ⟨U,i,p,hp,hi,_,sp⟩ := factor A C f
    obtain ⟨V,j,q,hq,hj,_,sq⟩ := factor B C g
    obtain ⟨R,k,w,hk,sw,wa,wb⟩ := corner f g i j p q hp hq a b h
    obtain ⟨S,m,z,hm,sz,zc,zd⟩ := corner f g i j p q hp hq c d l
    exact ⟨U,V,i,p,j,q,R,S,k,w,m,z,hp,hq,hi,hj,sp,sq,hk,hm,sw,sz,wa,wb,zc,zd⟩
  · intro A B C f g _
    exact ⟨strictPullback f g, strictPullbackFst f g, strictPullbackSnd f g,
      CochainMap.id _, reflHom _ _ _ _ (fun _ x => x.property),
      fun _ _ => rfl, fun _ _ => rfl, idQuasi _⟩

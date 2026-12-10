import OMAStatements.S_mo_380168
import Mathlib

open OMA.S_mo_380168
namespace OMA.P_mo_380168

abbrev group (A : FilteredDGA) : AddCommGroup A.Carrier := by
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  exact { AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg with
          add_comm := A.add_comm }

instance (A : FilteredDGA) : NonUnitalRing A.Carrier := by
  letI := group A
  exact {
    group A with
    mul := A.mul
    mul_assoc := A.mul_assoc
    left_distrib := A.mul_add
    right_distrib := A.add_mul
    zero_mul := fun x => by
      have h : A.mul A.zero x = A.mul A.zero x + A.mul A.zero x := by
        have hx := A.add_mul A.zero A.zero x
        rw [A.zero_add] at hx
        exact hx
      exact (add_right_cancel (show (0 : A.Carrier) + A.mul A.zero x =
        A.mul A.zero x + A.mul A.zero x by simpa only [zero_add] using h)).symm
    mul_zero := fun x => by
      have h : A.mul x A.zero = A.mul x A.zero + A.mul x A.zero := by
        have hx := A.mul_add x A.zero A.zero
        rw [A.zero_add] at hx
        exact hx
      exact (add_right_cancel (show (0 : A.Carrier) + A.mul x A.zero =
        A.mul x A.zero + A.mul x A.zero by simpa only [zero_add] using h)).symm
  }

lemma aadd (A : FilteredDGA) (x y : A.Carrier) : A.add x y = x + y := rfl
lemma aneg (A : FilteredDGA) (x : A.Carrier) : A.neg x = -x := rfl
lemma amul (A : FilteredDGA) (x y : A.Carrier) : A.mul x y = x * y := rfl
lemma azero (A : FilteredDGA) : A.zero = (0 : A.Carrier) := rfl

lemma d0 (A : FilteredDGA) : A.d 0 = 0 := by
  have h : A.d 0 = A.d 0 + A.d 0 := by simpa only [aadd, add_zero, azero] using A.d_add A.zero A.zero
  exact (add_right_cancel (show (0 : A.Carrier) + A.d 0 = A.d 0 + A.d 0 by simpa only [zero_add] using h)).symm

def dhom (A : FilteredDGA) : A.Carrier →+ A.Carrier where
  toFun := A.d
  map_zero' := d0 A
  map_add' := A.d_add

lemma dn (A : FilteredDGA) (x : A.Carrier) : A.d (-x) = - A.d x :=
  map_neg (dhom A) x

lemma da (A : FilteredDGA) (x y : A.Carrier) : A.d (x+y) = A.d x + A.d y := A.d_add x y
lemma dd (A : FilteredDGA) (x : A.Carrier) : A.d (A.d x) = 0 := A.d_d x

lemma dm (A : FilteredDGA) (p : Int) (x y : A.Carrier) (h : A.HasDeg p x) :
    A.d (x*y) = A.d x * y + (if p % 2 = 0 then x else -x) * A.d y := A.d_mul p x y h

lemma fs (A : FilteredDGA) (p q : Int) (x : A.Carrier) (h : A.Filt p x) :
    A.Filt p (A.sgn q x) := by
  unfold FilteredDGA.sgn
  split_ifs
  · exact h
  · exact A.filt_neg _ _ h

lemma ds (A : FilteredDGA) (p q : Int) (x : A.Carrier) (h : A.HasDeg p x) :
    A.HasDeg p (A.sgn q x) := by
  unfold FilteredDGA.sgn
  split_ifs
  · exact h
  · exact A.deg_neg _ _ h

lemma mayEq (A : FilteredDGA) (d1 d2 : Int) (a1 a2 a3 u v : A.Carrier)
    (h1 : A.HasDeg d1 a1) (hu : A.HasDeg (d1+d2-1) u)
    (hdu : A.d u = A.mul a1 a2) (hdv : A.d v = A.mul a2 a3) :
    A.d (A.masseyRep d1 a1 a3 u v) =
      A.add (A.sgn (d1 + 1) (A.mul (A.d a1) v))
            (A.sgn (d1 + d2 - 1) (A.mul u (A.d a3))) := by
  simp only [FilteredDGA.masseyRep, FilteredDGA.sgn, aadd, amul, aneg, da]
  simp only [amul] at hdu hdv
  by_cases h : d1 % 2 = 0
  · have hs : ¬ (d1+1)%2 = 0 := by omega
    by_cases h' : (d1+d2-1)%2 = 0 <;>
      simp [hs,h,h',da,dn,dm A d1 a1 v h1,dm A (d1+d2-1) u a3 hu,hdu,hdv,mul_assoc] <;> abel
  · have hs : (d1+1)%2 = 0 := by omega
    by_cases h' : (d1+d2-1)%2 = 0 <;>
      simp [hs,h,h',da,dn,dm A d1 a1 v h1,dm A (d1+d2-1) u a3 hu,hdu,hdv,mul_assoc] <;> abel

lemma mayF (A : FilteredDGA) (d1 d2 p1 p2 p3 r s : Int) (a1 a2 a3 u v : A.Carrier)
    (he : A.d (A.masseyRep d1 a1 a3 u v) =
      A.add (A.sgn (d1 + 1) (A.mul (A.d a1) v))
            (A.sgn (d1 + d2 - 1) (A.mul u (A.d a3))))
    (h1 : A.InZr r p1 a1) (h2 : A.InZr r p2 a2) (h3 : A.InZr r p3 a3)
    (hu : A.Filt (p1+p2-s) u) (hv : A.Filt (p2+p3-s) v) :
    A.InZr r (p1+p2+p3-s) (A.masseyRep d1 a1 a3 u v) := by
  constructor
  · unfold FilteredDGA.masseyRep
    apply A.filt_add
    · apply fs
      apply A.filt_mono _ _ _ _ (A.filt_mul _ _ _ _ h1.1 hv)
      omega
    · apply A.filt_mono _ _ _ _ (A.filt_mul _ _ _ _ hu h3.1)
      omega
  · rw [he]
    apply A.filt_add
    · apply fs
      apply A.filt_mono _ _ _ _ (A.filt_mul _ _ _ _ h1.2 hv)
      omega
    · apply fs
      apply A.filt_mono _ _ _ _ (A.filt_mul _ _ _ _ hu h3.2)
      omega

lemma transEq (A : FilteredDGA) (p q : Int) (x y z u v : A.Carrier)
    (hx : A.HasDeg p x) (hy : A.HasDeg q y) (hu : A.HasDeg (p+q+1) u)
    (hdu : A.d u = A.mul (A.d x) (A.d y))
    (hdv : A.d v = A.mul (A.d y) (A.d z)) :
    A.d (A.masseyTransgression p q x y z u v) =
    A.masseyRep (p+1) (A.d x) (A.d z) u v := by
  have hm : A.HasDeg (p+q+1) (x * A.d y) := by
    have h := A.deg_mul p (q+1) x (A.d y) hx (A.deg_d q y hy)
    rw [show p+(q+1)=p+q+1 by omega] at h
    exact h
  simp only [FilteredDGA.masseyTransgression, FilteredDGA.masseyRep, FilteredDGA.sub,
    FilteredDGA.sgn, amul, aadd, aneg, da]
  have hp : (p+1+1)%2 = 0 ↔ p%2 = 0 := by omega
  simp only [hp]
  split_ifs with h h'
  all_goals
    simp only [da, dn, dm A p x v hx, dm A (p+q+1) u z hu,
      dm A (p+q+1) (x * A.d y) z hm, dm A p x (A.d y) hx, dd, mul_zero,
      add_zero, amul] at *
    simp_all only [da, dn, if_true, if_false, neg_mul, mul_assoc]
    abel

lemma transF (A : FilteredDGA) (p q p1 p2 p3 r1 r2 r3 s1 s2 : Int)
    (x y z u v : A.Carrier)
    (he : A.d (A.masseyTransgression p q x y z u v) =
      A.masseyRep (p+1) (A.d x) (A.d z) u v)
    (hx : A.InZr r1 p1 x) (hy : A.InZr r2 p2 y) (hz : A.InZr r3 p3 z)
    (hu : A.Filt (p1+p2+r1+r2-s1) u) (hv : A.Filt (p2+p3+r2+r3-s2) v) :
    A.Filt (p1+p2+p3+min (r2+r3-s2) (min (r1+r2-s1) r2))
      (A.masseyTransgression p q x y z u v) ∧
    A.Filt (p1+p2+p3+r1+r2+r3-max s1 s2)
      (A.d (A.masseyTransgression p q x y z u v)) := by
  constructor
  · unfold FilteredDGA.masseyTransgression FilteredDGA.sub
    apply A.filt_add
    · apply fs
      apply A.filt_mono _ _ _ _ (A.filt_mul _ _ _ _ hx.1 hv)
      omega
    · apply fs
      apply A.filt_add
      · apply A.filt_mono _ _ _ _ (A.filt_mul _ _ _ _ hu hz.1)
        omega
      · apply A.filt_neg
        apply A.filt_mono _ _ _ _ (A.filt_mul _ _ _ _ (A.filt_mul _ _ _ _ hx.1 hy.2) hz.1)
        omega
  · rw [he]
    unfold FilteredDGA.masseyRep
    apply A.filt_add
    · apply fs
      apply A.filt_mono _ _ _ _ (A.filt_mul _ _ _ _ hx.2 hv)
      omega
    · apply A.filt_mono _ _ _ _ (A.filt_mul _ _ _ _ hu hz.2)
      omega

abbrev V := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2
def vm (x y : V) : V := (0,0,0,x.2.2.1*y.1,x.2.2.1*y.2.1)
def vd (x : V) : V := (0,x.1,0,0,x.2.2.2.1)
def vf (p : Int) (x : V) : Prop :=
  (0 < p → x.1 = 0) ∧ (2 < p → x.2.1 = 0) ∧ (3 < p → x.2.2.1 = 0) ∧
  (3 < p → x.2.2.2.1 = 0) ∧ (5 < p → x.2.2.2.2 = 0)

def exampleDGA : FilteredDGA where
  Carrier := V
  zero := 0
  add := (·+·)
  neg := Neg.neg
  mul := vm
  d := vd
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := by intros; ext <;> simp [vm]
  mul_add := by intros; ext <;> simp [vm, mul_add]
  add_mul := by intros; ext <;> simp [vm, add_mul]
  d_add := by intros; ext <;> simp [vd]
  d_d := by intros; ext <;> simp [vd]
  HasDeg := fun _ _ => True
  deg_zero := by simp
  deg_add := by simp
  deg_neg := by simp
  deg_mul := by simp
  deg_d := by simp
  d_mul := by
    intro p x y _
    split_ifs <;> ext <;> simp [vm, vd, ZMod.neg_eq_self_mod_two]
  Filt := vf
  filt_mono := by
    intro p q x hp hx
    unfold vf at *
    exact ⟨fun h => hx.1 (by omega), fun h => hx.2.1 (by omega),
      fun h => hx.2.2.1 (by omega), fun h => hx.2.2.2.1 (by omega),
      fun h => hx.2.2.2.2 (by omega)⟩
  filt_zero := by intro; simp [vf]
  filt_add := by
    intro p x y hx hy
    unfold vf at *
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2,
      hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2, h]
  filt_neg := by
    intro p x hx
    unfold vf at *
    refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, h]
  filt_d := by
    intro p x hx
    unfold vf at *
    refine ⟨by simp [vd], ?_, by simp [vd], by simp [vd], ?_⟩
    · intro h; exact hx.1 (by omega)
    · intro h; exact hx.2.2.2.1 (by omega)
  filt_mul := by
    intro p q x y hx hy
    unfold vf at *
    refine ⟨by simp [vm], by simp [vm], by simp [vm], ?_, ?_⟩
    · intro h
      change x.2.2.1*y.1 = 0
      by_cases hp : 3 < p
      · simp [hx.2.2.1 hp]
      · simp [hy.1 (by omega : 0 < q)]
    · intro h
      change x.2.2.1*y.2.1 = 0
      by_cases hp : 3 < p
      · simp [hx.2.2.1 hp]
      · simp [hy.2.1 (by omega : 2 < q)]

lemma concrete : ConcreteNonDegenerateWitness := by
  let x : V := (1,0,0,0,0)
  let u : V := (0,0,1,0,0)
  refine ⟨exampleDGA,x,x,x,u,0,0,?_⟩
  dsimp [exampleDGA, FilteredDGA.InZr, FilteredDGA.masseyRep, FilteredDGA.masseyTransgression,
    FilteredDGA.sub, FilteredDGA.sgn, vf, vm, vd, x,u]
  norm_num [ZMod.neg_eq_self_mod_two] <;> decide +kernel

end OMA.P_mo_380168

open OMA.P_mo_380168

theorem OMA.solution : type_of% @OMA.S_mo_380168.main := by
  refine ⟨?_,?_,?_,?_,concrete⟩
  · intro A d1 d2 d3 a1 a2 a3 u v h1 h2 h3 hu hv hd1 hd2 hd3 hdu hdv
    constructor
    · unfold FilteredDGA.masseyRep
      apply A.deg_add
      · apply ds
        convert A.deg_mul _ _ _ _ h1 hv using 1 <;> omega
      · convert A.deg_mul _ _ _ _ hu h3 using 1 <;> omega
    · rw [mayEq A d1 d2 a1 a2 a3 u v h1 hu hdu hdv, hd1, hd3]
      simp only [FilteredDGA.sgn, azero, aadd, amul, aneg, zero_mul, mul_zero, neg_zero,
        ite_self, add_zero]
  · intro A d1 d2 d3 p1 p2 p3 r s a1 a2 a3 u v h1 h2 h3 hu hv hdu hdv
    have he := mayEq A d1 d2 a1 a2 a3 u v h1 hu hdu hdv
    exact ⟨he, mayF A d1 d2 p1 p2 p3 r s a1 a2 a3 u v he⟩
  · intro A p q t p1 p2 p3 r1 r2 r3 s1 s2 x y z u v hx hy hz hu hv hdu hdv
    have he := transEq A p q x y z u v hx hy hu hdu hdv
    refine ⟨he, transF A p q p1 p2 p3 r1 r2 r3 s1 s2 x y z u v he, ?_⟩
    intro r s hs h1 h2 h3 h4 h5
    have hf := transF A p q p1 p2 p3 r r r s s x y z u v he h1 h2 h3 h4 h5
    constructor
    · convert hf.1 using 1 <;> omega
    · convert hf.2 using 1 <;> omega
  · intro A d a1 a3 u v α β
    simp only [FilteredDGA.sub, FilteredDGA.masseyRep, FilteredDGA.sgn, aadd, amul, aneg,
      mul_add, add_mul]
    split_ifs <;> abel

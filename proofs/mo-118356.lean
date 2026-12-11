import OMAStatements.S_mo_118356
import Mathlib

open OMA.S_mo_118356

namespace OMA.P_mo_118356

def P (c : Nat) (n : Int) : ZMod 11 := pow11 c n
def F (a : Fin 11) : ZMod 11 := a.val

lemma finj : Function.Injective F := by
  intro a b h
  apply Fin.ext
  have h' := congrArg ZMod.val h
  simpa [F, ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using h'

lemma peq {c : Nat} {n m : Int} (h : n % 5 = m % 5) : P c n = P c m := by
  simp only [P, pow11, h]

lemma pmul (c : Nat) (hc : c = 4 ∨ c = 5) (n m : Int) :
    P c (n + m) = P c n * P c m := by
  rw [peq (Int.add_emod n m 5), peq (Int.emod_emod n 5).symm, peq (Int.emod_emod m 5).symm]
  have hn0 : 0 ≤ n % 5 := by omega
  have hn5 : n % 5 < 5 := by omega
  have hm0 : 0 ≤ m % 5 := by omega
  have hm5 : m % 5 < 5 := by omega
  rcases hc with rfl | rfl <;> interval_cases n % 5 <;> interval_cases m % 5 <;> decide

lemma pzero (c : Nat) : P c 0 = 1 := by rfl

lemma mf (c : Nat) (x y : Fin 11 × Int) :
    F (semiMul c x y).1 = F x.1 + P c x.2 * F y.1 := by
  simp [F, P, semiMul, ZMod.natCast_mod]

lemma ms (c : Nat) (x y : Fin 11 × Int) : (semiMul c x y).2 = x.2 + y.2 := rfl

lemma inf (c : Nat) (x : Fin 11 × Int) :
    F (semiInv c x).1 = -(P c (-x.2) * F x.1) := by
  simp [F, P, semiInv, ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt x.1.isLt)] <;>
    rw [show (11 : ZMod 11) = 0 from by decide, zero_sub, mul_neg]

lemma pairEq {x y : Fin 11 × Int} (h : F x.1 = F y.1) (h' : x.2 = y.2) : x = y :=
  Prod.ext (finj h) h'

abbrev G (c : Nat) (hc : c = 4 ∨ c = 5) : Grp where
  Carrier := Fin 11 × Int
  one := (0, 0)
  mul := semiMul c
  inv := semiInv c
  mul_assoc x y z := by
    apply pairEq
    · simp only [mf, ms, pmul c hc]
      ring
    · exact Int.add_assoc _ _ _
  one_mul x := by
    apply pairEq
    · rw [mf]
      simp [pzero, F]
    · exact Int.zero_add _
  mul_one x := by
    apply pairEq
    · rw [mf]
      simp [F]
    · exact Int.add_zero _
  inv_mul x := by
    apply pairEq
    · rw [mf, inf]
      change -(P c (-x.2) * F x.1) + P c (-x.2) * F x.1 = F 0
      simp [F]
    · exact neg_add_cancel _
  mul_inv x := by
    apply pairEq
    · have h := (pmul c hc x.2 (-x.2)).symm
      rw [add_neg_cancel, pzero] at h
      rw [mf, inf]
      rw [mul_neg, ← mul_assoc, h, one_mul, add_neg_cancel]
      rfl
    · exact add_neg_cancel _

abbrev G4 := G 4 (Or.inl rfl)
abbrev G5 := G 5 (Or.inr rfl)

def q (t : Int) (x : Fin 11 × Int) : Fin 11 × Fin 5 :=
  (x.1, ⟨(t*x.2 % 5).toNat, by omega⟩)

lemma qf (t : Int) (x : Fin 11 × Int) : ((q t x).2.val : Int) = t*x.2 % 5 := by
  exact Int.toNat_of_nonneg (by omega)

lemma qm (c : Nat) (t : Int) (hc : (c = 4 ∧ t = 1) ∨ (c = 5 ∧ t = 2))
    (x y : Fin 11 × Int) : q t (semiMul c x y) = h55Mul (q t x) (q t y) := by
  apply Prod.ext
  · apply finj
    change F (semiMul c x y).1 = F (h55Mul (q t x) (q t y)).1
    rw [mf]
    simp only [h55Mul, F, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
    change F x.1 + P c x.2 * F y.1 = F x.1 + P 4 (↑(q t x).2.val) * F y.1
    rw [qf]
    congr 2
    rw [peq (Int.emod_emod (t*x.2) 5)]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · have h : (2 * x.2) % 5 = (2 * (x.2 % 5)) % 5 := by omega
      rw [peq h, peq (Int.emod_emod x.2 5).symm]
      have hlo : 0 ≤ x.2 % 5 := by omega
      have hhi : x.2 % 5 < 5 := by omega
      interval_cases x.2 % 5 <;> decide
  · apply Fin.ext
    have hx := qf t x
    have hy := qf t y
    have hz := qf t (semiMul c x y)
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [semiMul, h55Mul] at hz ⊢ <;> omega

lemma qs (t : Int) (ht : t = 1 ∨ t = 2) : Function.Surjective (q t) := by
  intro ⟨a,b⟩
  rcases ht with rfl | rfl
  · refine ⟨(a,b.val), Prod.ext rfl (Fin.ext ?_)⟩
    have h := qf 1 (a,b.val)
    change ((q 1 (a,b.val)).2.val : Int) = 1*(b.val : Int)%5 at h
    change (q 1 (a,b.val)).2.val = b.val
    omega
  · refine ⟨(a,3*(b.val : Int)), Prod.ext rfl (Fin.ext ?_)⟩
    have h := qf 2 (a,3*(b.val : Int))
    change ((q 2 (a,3*(b.val : Int))).2.val : Int) = 2*(3*(b.val : Int))%5 at h
    change (q 2 (a,3*(b.val : Int))).2.val = b.val
    omega

def H : Grp where
  Carrier := Fin 11 × Fin 5
  one := (0,0)
  mul := h55Mul
  inv := h55Inv
  mul_assoc x y z := by
    obtain ⟨a,rfl⟩ := qs 1 (Or.inl rfl) x
    obtain ⟨b,rfl⟩ := qs 1 (Or.inl rfl) y
    obtain ⟨d,rfl⟩ := qs 1 (Or.inl rfl) z
    simp only [← qm 4 1 (Or.inl ⟨rfl,rfl⟩)]
    exact congrArg (q 1) (G4.mul_assoc a b d)
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul := by decide +kernel
  mul_inv := by decide +kernel

def pi (c : Nat) (hc : c = 4 ∨ c = 5) (t : Int)
    (h : (c = 4 ∧ t = 1) ∨ (c = 5 ∧ t = 2)) : GrpHom (G c hc) H where
  toFun := q t
  map_one := by simp [G, H, q]
  map_mul := qm c t h

lemma central (c : Nat) (hc : c = 4 ∨ c = 5) (t : Int)
    (h : (c = 4 ∧ t = 1) ∨ (c = 5 ∧ t = 2)) :
    IsCentralZExt (G c hc) H (fun k => (0,5*k)) (pi c hc t h) := by
  have ht : t = 1 ∨ t = 2 := h.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  refine ⟨?_, ?_, ?_, qs t ht, ?_⟩
  · intro k l
    apply pairEq
    · change F 0 = F (semiMul c (0,5*k) (0,5*l)).1
      rw [mf]
      simp [F]
    · change 5*(k+l) = 5*k+5*l
      ring
  · intro k l he
    have hh := congrArg Prod.snd he
    change 5*k = 5*l at hh
    omega
  · intro k x
    apply pairEq
    · have hp : P c (5*k) = 1 := (peq (by omega : (5*k)%5 = (0:Int)%5)).trans (pzero c)
      change F (semiMul c (0,5*k) x).1 = F (semiMul c x (0,5*k)).1
      rw [mf,mf]
      simp [F, hp]
    · exact Int.add_comm _ _
  · intro ⟨a,n⟩
    change q t (a,n) = (0,0) ↔ ∃ k : Int, (0,5*k) = (a,n)
    have hq := qf t (a,n)
    constructor
    · intro he
      have ha : a = 0 := congrArg Prod.fst he
      have hn := congrArg (fun x : Fin 11 × Fin 5 => x.2.val) he
      refine ⟨n/5, Prod.ext ha.symm ?_⟩
      rcases ht with rfl | rfl <;> simp [q] at hn <;> omega
    · rintro ⟨k,he⟩
      have ha := congrArg Prod.fst he
      have hn := congrArg Prod.snd he
      apply Prod.ext
      · exact ha.symm
      apply Fin.ext
      rcases ht with rfl | rfl <;> simp [q] <;> omega

lemma second (f : GrpHom G4 G5) (x y : Fin 11 × Int) :
    (f.toFun (semiMul 4 x y)).2 = (f.toFun x).2 + (f.toFun y).2 :=
  congrArg Prod.snd (f.map_mul x y)

lemma zero_second (f : GrpHom G4 G5) (a : Fin 11) : (f.toFun (a,0)).2 = 0 := by
  have h (b : Fin 11) : semiMul 4 (0,1) (b,0) =
      semiMul 4 (⟨(4*b.val)%11, by omega⟩,0) (0,1) := by
    apply Prod.ext
    · apply Fin.ext
      simp [semiMul, pow11]
    · rfl
  have e (b : Fin 11) : (f.toFun (b,0)).2 = (f.toFun (⟨(4*b.val)%11, by omega⟩,0)).2 := by
    have hh := congrArg (fun z => (f.toFun z).2) (h b)
    rw [second, second] at hh
    omega
  have k (b d : Fin 11) : (f.toFun (⟨(b.val+d.val)%11,by omega⟩,0)).2 =
      (f.toFun (b,0)).2 + (f.toFun (d,0)).2 := by
    simpa [semiMul,pow11] using second f (b,0) (d,0)
  have e1 := e 1
  have k1 := k 1 1
  have k2 := k 2 2
  change (f.toFun (1,0)).2 = (f.toFun (4,0)).2 at e1
  change (f.toFun (2,0)).2 = _ at k1
  change (f.toFun (4,0)).2 = _ at k2
  have hz : (f.toFun (1,0)).2 = 0 := by omega
  have hn (n : Nat) : (f.toFun (⟨n%11,by omega⟩,0)).2 = 0 := by
    induction n with
    | zero => exact congrArg Prod.snd f.map_one
    | succ n ih =>
      have hk := k ⟨n%11,by omega⟩ 1
      have he : (n%11 + 1)%11 = (n+1)%11 := by omega
      simp only [Fin.val_one, he, ih, hz, add_zero] at hk
      exact hk
  simpa [Nat.mod_eq_of_lt a.isLt] using hn a.val

lemma second_linear (f : GrpHom G4 G5) (x : Fin 11 × Int) :
    (f.toFun x).2 = x.2 * (f.toFun (0,1)).2 := by
  let g : Int →+ Int :=
    { toFun := fun n => (f.toFun (0,n)).2
      map_zero' := congrArg Prod.snd f.map_one
      map_add' := fun n m => second f (0,n) (0,m) }
  have hg : g x.2 = x.2 * g 1 := by
    simpa only [Int.zsmul_eq_mul, mul_one] using g.map_zsmul x.2 (1 : Int)
  have he : semiMul 4 (x.1,0) (0,x.2) = x := by
    apply Prod.ext
    · apply Fin.ext
      simp [semiMul, Nat.mod_eq_of_lt x.1.isLt]
    · exact Int.zero_add _
  conv_lhs => rw [← he, second, zero_second, zero_add]
  exact hg

lemma notIso : IsEmpty (GrpIso G4 G5) := by
  constructor
  intro i
  let f := i.toHom
  let a : Fin 11 × Int := f.toFun (1,0)
  let b : Fin 11 × Int := f.toFun (0,1)
  have ha : a.2 = 0 := zero_second f 1
  have hb : b.2 = 1 ∨ b.2 = -1 := by
    let x := i.invHom.toFun (0,1)
    have hx : f.toFun x = (0,1) := i.right_inv _
    have hl := second_linear f x
    rw [hx] at hl
    change 1 = x.2 * b.2 at hl
    exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hl.symm).elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have ha' : F a.1 ≠ 0 := by
    intro h
    have he : a = (0,0) := pairEq (by simpa [F] using h) ha
    have he' : f.toFun (1,0) = f.toFun (0,0) := he.trans f.map_one.symm
    have hh := congrArg i.invHom.toFun he'
    change i.invHom.toFun (i.toHom.toFun (1,0)) = i.invHom.toFun (i.toHom.toFun (0,0)) at hh
    have hh' : ((1,0) : Fin 11 × Int) = (0,0) :=
      (i.left_inv (1,0)).symm.trans (hh.trans (i.left_inv (0,0)))
    exact (by decide : (1,0) ≠ ((0,0) : Fin 11 × Int)) hh' 
  have h1 : f.toFun (2,0) = semiMul 5 a a := f.map_mul (1,0) (1,0)
  have h2 : f.toFun (4,0) = semiMul 5 (f.toFun (2,0)) (f.toFun (2,0)) := f.map_mul (2,0) (2,0)
  rw [h1] at h2
  have h3 : semiMul 4 (0,1) (1,0) = semiMul 4 (4,0) (0,1) := rfl
  have h4 : semiMul 5 b a = semiMul 5 (f.toFun (4,0)) b :=
    (f.map_mul (0,1) (1,0)).symm.trans ((congrArg f.toFun h3).trans (f.map_mul (4,0) (0,1)))
  rw [h2] at h4
  have h5 := congrArg (fun x => F x.1) h4
  change F (semiMul 5 b a).1 =
    F (semiMul 5 (semiMul 5 (semiMul 5 a a) (semiMul 5 a a)) b).1 at h5
  simp only [mf, ms, ha, add_zero, pzero, one_mul] at h5
  rcases hb with hb | hb <;> rw [hb] at h5
  · have hp : P 5 1 = 5 := by decide
    rw [hp] at h5
    apply ha'
    linear_combination h5
  · have hp : P 5 (-1) = 9 := by decide
    rw [hp] at h5
    apply ha'
    have hn : (5 : ZMod 11) ≠ 0 := by decide
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hz : (5 : ZMod 11) * F a.1 = 0 := by linear_combination h5
    exact (mul_eq_zero.mp hz).resolve_left hn

end OMA.P_mo_118356

open OMA.P_mo_118356

theorem OMA.solution : type_of% @OMA.S_mo_118356.main := by
  refine ⟨H,G4,G5,⟨rfl,fun _ _ => rfl,fun _ => rfl⟩,
    ⟨rfl,fun _ _ => rfl,fun _ => rfl⟩,⟨rfl,fun _ _ => rfl,fun _ => rfl⟩,
    ⟨(0,1),(1,0),by change h55Mul (0,1) (1,0) ≠ h55Mul (1,0) (0,1); decide⟩,
    ⟨_,_,central 4 (Or.inl rfl) 1 (Or.inl ⟨rfl,rfl⟩)⟩,
    ⟨_,_,central 5 (Or.inr rfl) 2 (Or.inr ⟨rfl,rfl⟩)⟩,notIso,?_⟩
  intro Space p E h X Y hx hy he
  have ⟨i⟩ := h X Y he
  rw [hx,hy] at i
  exact notIso.false i

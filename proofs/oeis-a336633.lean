import OMAStatements.S_oeis_a336633
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Mathlib.Data.List.InsertIdx
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Conjectures.Herscovici
open Finset
noncomputable section

abbrev Slot (n : ℕ) := (Unit ⊕ Fin n) ⊕ (Unit ⊕ (Fin (n+1) ⊕ Fin (n+1)))

def q0 : ℕ → Type
  | 0 => Unit
  | n+1 => q0 n × Slot n

instance historyFintype (n : ℕ) : Fintype (q0 n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (q0 n × Slot n))

def cut {n : ℕ} : Slot n → Fin (n+1)
  | .inl (.inl _) => 0
  | .inl (.inr i) => i.succ
  | .inr (.inl _) => Fin.last n
  | .inr (.inr (.inl i)) => i
  | .inr (.inr (.inr i)) => i

def adds {n : ℕ} (s : Finset (Fin n)) : Slot n → Bool
  | .inl (.inl _) => false
  | .inl (.inr i) => decide (i∉s)
  | .inr (.inl _) => true
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr _)) => true

def q1 {n : ℕ} (s : Finset (Fin n)) (g : Slot n) : Finset (Fin (n+1)) :=
  let shifted := s.map (cut g).succAboveEmb
  if adds s g then insert (cut g) shifted else shifted

def q2 : (n : ℕ) → q0 n → Finset (Fin n)
  | 0,_ => ∅
  | n+1,h => q1 (q2 n h.1) h.2

theorem q3 {n : ℕ} (s : Finset (Fin n)) (g : Slot n) :
    (q1 s g).card=if adds s g then s.card+1 else s.card := by
  have miss : cut g ∉ s.map (cut g).succAboveEmb := by
    rintro h
    obtain ⟨i,_,hi⟩ := mem_map.mp h
    exact (Fin.succAbove_ne _ _) hi
  unfold q1
  by_cases h : adds s g <;> simp [h,miss]

theorem q4 {A : Type*} [AddCommMonoid A] {n : ℕ} (s : Finset (Fin n)) (x y : A) :
    (∑ j : Fin n, if j∈s then x else y)=s.card • x+(n-s.card) • y := by
  classical
  rw [sum_ite]
  have h₁ : univ.filter (fun j => j∈s)=s := by ext; simp
  have h₂ : univ.filter (fun j => j∉s)=sᶜ := by ext; simp
  rw [h₁,h₂,sum_const,sum_const,card_compl,Fintype.card_fin]

theorem q5 {A : Type*} [AddCommMonoid A] {n : ℕ}
    (s : Finset (Fin n)) (f : ℕ → A) :
    (∑ g : Slot n, f (q1 s g).card)=
    (n+2+s.card) • f s.card + (2*n+2-s.card) • f (s.card+1) := by
  classical
  simp only [q3,Fintype.sum_sum_type,adds,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Fintype.card_unique,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq]
  have swap (i : Fin n) : f (if i∉s then s.card+1 else s.card)=
      if i∈s then f s.card else f (s.card+1) := by by_cases h : i∈s <;> simp [h]
  simp_rw [swap]
  rw [q4]
  have h := s.card_le_univ
  rw [Fintype.card_fin] at h
  rw [show 2*n+2-s.card=(n-s.card)+(n+1)+1 by omega,
    show n+2+s.card=(n+1)+1+s.card by omega]
  simp only [add_nsmul,one_nsmul]
  abel

end
end Conjectures.Herscovici

namespace Conjectures.Herscovici
noncomputable section

inductive Mark | plain | up | down deriving DecidableEq
abbrev Tile := ℕ × Mark

def place {n : ℕ} : Slot n → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr i) => i.val+1
  | .inr (.inl _) => n+1
  | .inr (.inr (.inl i)) => i.val
  | .inr (.inr (.inr i)) => i.val

def mark {n : ℕ} : Slot n → Mark
  | .inl _ | .inr (.inl _) => .plain
  | .inr (.inr (.inl _)) => .down
  | .inr (.inr (.inr _)) => .up

theorem q6 {n : ℕ} (s : Slot n) : place s ≤ n+1 := by
  rcases s with ((_|i)|(_|(i|i))) <;> dsimp [place] <;> omega

theorem q7 {n : ℕ} (s t : Slot n) (hp : place s=place t) (hm : mark s=mark t) :
    s=t := by
  rcases s with ((_|i)|(_|(i|i))) <;> rcases t with ((_|j)|(_|(j|j))) <;>
    dsimp only [place] at hp <;> first | rfl | contradiction | omega |
      (simp only [Sum.inl.injEq,Sum.inr.injEq]; apply Fin.ext; omega)

def word : (n : ℕ) → q0 n → List Tile
  | 0,_ => [(1,.plain)]
  | n+1,h => (word n h.1).insertIdx (place h.2) (n+2,mark h.2)

theorem q8 (n : ℕ) (h : q0 n) : (word n h).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((word n h.1).insertIdx _ _).length=n+2
    rw [List.length_insertIdx_of_le_length (by rw [ih]; exact q6 _),ih]

theorem q9 (n : ℕ) (h : q0 n) (a : Tile) (ha : a ∈ word n h) : a.1 ≤ n+1 := by
  induction n with
  | zero =>
    simp only [word,List.mem_singleton] at ha
    simp [ha]
  | succ n ih =>
    obtain he|hh := List.eq_or_mem_of_mem_insertIdx ha
    · rw [he]
    · have h₁ := ih h.1 hh
      omega

def qa (n : ℕ) : List Tile → ℕ × Mark × List Tile
  | [] => (0,.plain,[])
  | a::w => if a.1=n then (0,a.2,w) else
    let r := qa n w
    (r.1+1,r.2.1,a::r.2.2)

theorem qb {n : ℕ} (m : Mark) (w : List Tile) (i : ℕ)
    (hi : i ≤ w.length) (fresh : ∀ a ∈ w, a.1≠n) :
    qa n (w.insertIdx i (n,m))=(i,m,w) := by
  induction w generalizing i with
  | nil => have : i=0 := by simpa using hi
           simp [this,qa]
  | cons a w ih =>
    cases i with
    | zero => simp [qa]
    | succ i =>
      have ha := fresh a (by simp)
      rw [List.insertIdx_succ_cons,qa,if_neg ha,
        ih i (by simpa using hi) (fun b hb => fresh b (by simp [hb]))]

theorem qc (n : ℕ) : Function.Injective (word n) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  | succ n ih =>
    rintro ⟨a,s⟩ ⟨b,t⟩ eq
    have undo (h : q0 n) (g : Slot n) :
        qa (n+2) (word (n+1) (h,g))=(place g,mark g,word n h) := by
      apply qb
      · rw [q8]; exact q6 g
      · intro v hv; have := q9 n h v hv; omega
    have e := congrArg (qa (n+2)) eq
    rw [undo,undo] at e
    obtain ⟨ep,em,ew⟩ := (show _ ∧ _ ∧ _ by simpa only [Prod.mk.injEq] using e)
    exact Prod.ext (ih ew) (q7 _ _ ep em)

def Words (n : ℕ) := {w : List Tile // ∃ h : q0 n, word n h=w}

def qd (n : ℕ) : q0 n ≃ Words n := Equiv.ofBijective
  (fun h => ⟨word n h,h,rfl⟩) ⟨fun _ _ e => qc n (congrArg Subtype.val e),
  by rintro ⟨w,h,rfl⟩; exact ⟨h,rfl⟩⟩

instance wordsFintype (n : ℕ) : Fintype (Words n) := Fintype.ofEquiv _ (qd n)

def qe (n : ℕ) (w : Words n) := q2 n ((qd n).symm w)

end
end Conjectures.Herscovici

namespace Conjectures.Herscovici
open Finset
noncomputable section

def qf {A : Type*} [CommSemiring A] (t x : A) := (1+x)^2*(1+t*x)^2

def qg {A : Type*} [CommSemiring A] (t x : A) (n k : ℕ) :=
  (1+x)^(n+2+k)*(1+t*x)^(2*n+2-k)*t^k

section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (D : Derivation R A A) (t x : A) (ht : D t=0) (hx : D x=qf t x)

include ht hx in
theorem qh (p q k : ℕ) :
    D ((1+x)^(p+1)*(1+t*x)^(q+1)*t^k)=
      ((p+1 : ℕ) : A)*((1+x)^(p+2)*(1+t*x)^(q+3)*t^k)+
      ((q+1 : ℕ) : A)*((1+x)^(p+3)*(1+t*x)^(q+2)*t^(k+1)) := by
  simp only [Derivation.leibniz,Derivation.leibniz_pow,map_add,Derivation.map_one_eq_zero,
    ht,hx,zero_add,smul_zero,add_zero,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,
    mul_zero,qf,Nat.cast_add,Nat.cast_one]
  simp only [pow_succ]
  ring

include ht hx in
theorem qi (n k : ℕ) (hk : k ≤ n) :
    D (qg t x n k)=
      (n+2+k) • qg t x (n+1) k+
      (2*n+2-k) • qg t x (n+1) (k+1) := by
  have h := qh D t x ht hx (n+1+k) (2*n+1-k) k
  rw [show n+1+k+1=n+2+k by omega,
    show 2*n+1-k+1=2*n+2-k by omega,
    show n+1+k+2=(n+1)+2+k by omega,
    show 2*n+1-k+3=2*(n+1)+2-k by omega,
    show n+1+k+3=(n+1)+2+(k+1) by omega,
    show 2*n+1-k+2=2*(n+1)+2-(k+1) by omega] at h
  simpa only [qg,nsmul_eq_mul] using h

def qj (n : ℕ) := ∑ h : q0 n, qg t x n (q2 n h).card

include ht hx in
theorem qk (n : ℕ) : D^[n] (qf t x)=qj t x n := by
  induction n with
  | zero =>
    change qf t x = ∑ _ : Unit, qg t x 0 0
    simp [qf,qg]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change D (∑ h : q0 n, qg t x n (q2 n h).card)=
      ∑ p : q0 n × Slot n, qg t x (n+1) (q1 (q2 n p.1) p.2).card
    rw [map_sum,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro h _
    rw [q5 (q2 n h) (qg t x (n+1))]
    apply qi D t x ht hx
    simpa only [Fintype.card_fin] using (q2 n h).card_le_univ

end

end
end Conjectures.Herscovici

namespace Conjectures.Herscovici
open PowerSeries
noncomputable section

abbrev R := Polynomial ℚ
abbrev S := PowerSeries R

def ql : R := Polynomial.X

def rate : S := qf (C ql) X

def qm : S := invOfUnit rate 1

theorem qn : constantCoeff rate=1 := by simp [rate,qf]

theorem qo : rate*qm=1 := mul_invOfUnit _ _ qn

def primitive : S := mk fun
  | 0 => 0
  | n+1 => Polynomial.C (((n+1 : ℕ) : ℚ)⁻¹)*coeff n qm

theorem qp : constantCoeff primitive=0 := rfl

theorem qq : coeff 1 primitive=1 := by
  rw [primitive,coeff_mk]
  change Polynomial.C (((1 : ℕ) : ℚ)⁻¹)*coeff 0 qm=1
  rw [coeff_zero_eq_constantCoeff_apply]
  simp [qm,constantCoeff_invOfUnit]

theorem qr (n : ℕ) (hn : n≠0) : Polynomial.C ((n : ℚ)⁻¹)*(n : R)=1 := by
  have h : (n : R)=Polynomial.C (n : ℚ) := by simp
  rw [h,← map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),map_one]

theorem qs : derivative R primitive=qm := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative,primitive,coeff_mk]
  change Polynomial.C (((n+1 : ℕ) : ℚ)⁻¹)*coeff n qm*((n:R)+1)=_
  rw [← Nat.cast_add_one,mul_right_comm,qr _ (by omega),one_mul]

def flow : S := primitive.substInvOfIsUnit (qq ▸ isUnit_one)

theorem qt : constantCoeff flow=0 := constantCoeff_substInvOfIsUnit ..
theorem qu : HasSubst flow := HasSubst.substInvOfIsUnit ..

theorem qv : primitive.subst flow=X :=
  subst_substInvOfIsUnit_right _ qp _

theorem qw : flow.subst primitive=X :=
  subst_substInvOfIsUnit_left _ qp _

theorem qx : rate.subst flow=qf (C ql) flow := by
  have one : (1 : S).subst flow=1 := by
    rw [show (1:S)=C (1:R) from (map_one _).symm,subst_C,map_one]
    simp
  simp only [rate,qf,subst_mul qu,subst_add qu,subst_pow qu,
    subst_X qu,subst_C,one]
  rfl

theorem qy : derivative R flow=qf (C ql) flow := by
  have h := congrArg (derivative R) qv
  rw [derivative_subst qu,qs,derivative_X] at h
  have e := congrArg (substAlgHom (R := R) (S := R) qu) qo
  rw [map_mul,map_one] at e
  simp only [coe_substAlgHom] at e
  rw [← qx]
  calc
    _ = (rate.subst flow*qm.subst flow)*(derivative R flow) := by rw [e,one_mul]
    _ = rate.subst flow := by rw [mul_assoc,h,mul_one]

end
end Conjectures.Herscovici

namespace Conjectures.Herscovici
open PowerSeries Finset
noncomputable section

def row (n : ℕ) : R := ∑ w : Words n, ql^(qe n w).card

theorem qz (n : ℕ) : (∑ h : q0 n, ql^(q2 n h).card)=row n := by
  unfold row
  apply Fintype.sum_equiv (qd n)
  intro h
  simp only [qe,Equiv.symm_apply_apply]

theorem qA {A : Type*} [CommRing A] (f : A →+* R) (t x : A)
    (ht : f t=ql) (hx : f x=0) (n : ℕ) :
    f (qj t x n)=row n := by
  simp only [qj,map_sum,qg,map_mul,map_pow,map_add,map_one,ht,hx,mul_zero,
    add_zero,one_pow,one_mul,qz]

def egf : S := mk fun
  | 0 => 0
  | n+1 => Polynomial.C ((((n+1).factorial : ℕ) : ℚ)⁻¹)*row n

theorem qB (n : ℕ) : ((n+1).factorial : R)*coeff (n+1) flow=row n := by
  have e : (derivative R)^[n+1] flow=qj (C ql) flow n := by
    rw [Function.iterate_succ_apply,qy]
    exact @qk R S _ _ MvPowerSeries.instAlgebra (derivative R) (C ql) flow derivative_C qy n
  have h := congrArg (constantCoeff (R := R)) e
  rw [constantCoeff_iterate_derivative,qA _ _ _ (by simp) qt] at h
  exact h

theorem qC : egf=flow := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [egf,coeff_mk,coeff_zero_eq_constantCoeff_apply]
    exact qt.symm
  | succ n =>
    rw [egf,coeff_mk]
    change Polynomial.C ((((n+1).factorial : ℕ) : ℚ)⁻¹)*row n=_
    rw [← qB,← mul_assoc,qr _ (Nat.factorial_ne_zero _),one_mul]

theorem qD : derivative R egf=qf (C ql) egf := qC ▸ qy

theorem qE : primitive.subst egf=X ∧ egf.subst primitive=X := by
  rw [qC]
  exact ⟨qv,qw⟩

def qF : Derivation R (Polynomial R) (Polynomial R) :=
  qf (Polynomial.C ql) Polynomial.X • Polynomial.derivative'

theorem qG (n : ℕ) : Polynomial.eval 0 (qF^[n]
    (qf (Polynomial.C ql) Polynomial.X))=row n := by
  have e := qk qF (Polynomial.C ql) Polynomial.X
    (by simp [qF,Derivation.smul_apply]) (by simp [qF,Derivation.smul_apply]) n
  rw [e]
  exact qA (Polynomial.evalRingHom 0) _ _ (by simp) (by simp) n

end
end Conjectures.Herscovici

namespace Conjectures.Herscovici
open Finset
noncomputable section

def qH (n k : ℕ) := ∑ h : q0 n, if (q2 n h).card=k then 1 else 0

theorem qI (n : ℕ) (f : ℕ → ℕ) :
    (∑ h : q0 (n+1), f (q2 (n+1) h).card)=
    ∑ h : q0 n, ((n+2+(q2 n h).card)*f (q2 n h).card+
      (2*n+2-(q2 n h).card)*f ((q2 n h).card+1)) := by
  change (∑ p : q0 n × Slot n, f (q1 (q2 n p.1) p.2).card)=_
  rw [Fintype.sum_prod_type]
  simp_rw [q5 _ f,nsmul_eq_mul,Nat.cast_id]

theorem qJ (k : ℕ) : qH 0 k=(if k=0 then 1 else 0) := by
  change (∑ _ : Unit, (if (0 : ℕ)=k then 1 else 0))=_
  simp [eq_comm]

theorem qK (n : ℕ) : qH (n+1) 0=(n+2)*qH n 0 := by
  unfold qH
  rw [qI n (fun k => if k=0 then 1 else 0),mul_sum]
  apply sum_congr rfl
  intro h _
  by_cases e : (q2 n h).card=0 <;> simp [e]

theorem qL (n k : ℕ) : qH (n+1) (k+1)=
    (n+3+k)*qH n (k+1)+(2*n+2-k)*qH n k := by
  unfold qH
  rw [qI n (fun j => if j=k+1 then 1 else 0),mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  by_cases e : (q2 n h).card=k+1
  · simp [e]; omega
  · by_cases u : (q2 n h).card=k <;> simp [e,u]

theorem qM (n : ℕ) :
    row n=∑ k ∈ range (n+1), (qH n k : R)*ql^k := by
  rw [← qA (RingHom.id R) ql 0 rfl rfl n]
  simp only [RingHom.id_apply,qj,qg,mul_zero,add_zero,one_pow,one_mul]
  simp only [qH,Nat.cast_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  have hb : (q2 n h).card < n+1 := Nat.lt_succ_of_le (by simpa using (q2 n h).card_le_univ)
  simp [ite_mul,mem_range,hb]

end
end Conjectures.Herscovici

open Conjectures.Herscovici in
theorem OMA.solution : type_of% @OMA.S_oeis_a336633.main := by
  have ht (n k : ℕ) : OMA.S_oeis_a336633.table n k=qH n k := by
    induction n generalizing k with
    | zero => exact (qJ k).symm
    | succ n ih =>
      cases k with
      | zero => rw [OMA.S_oeis_a336633.table,qK,ih]
      | succ k => rw [OMA.S_oeis_a336633.table,qL,ih,ih]
  have hr (n : ℕ) : OMA.S_oeis_a336633.row n=row n := by
    simpa only [OMA.S_oeis_a336633.row,ht,OMA.S_oeis_a336633.t,ql] using (qM n).symm
  have ha : OMA.S_oeis_a336633.A=egf := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp only [OMA.S_oeis_a336633.A,egf,PowerSeries.coeff_mk]
    | succ n => simp only [OMA.S_oeis_a336633.A,egf,PowerSeries.coeff_mk,hr]
  rw [ha]
  exact ⟨qD,qo,qs,qE.1,qE.2,
    fun n => (qG n).trans (hr n).symm⟩

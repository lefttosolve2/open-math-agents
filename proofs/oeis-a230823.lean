import OMAStatements.S_oeis_a230823
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.ChainOfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse


namespace Conjectures.Skew
open Finset
variable {R : Type*} [CommRing R]

def qnum (q : R) : ℕ → R
  | 0 => 0 | k+1 => 1+q*qnum q k

abbrev Endo (R : Type*) [CommRing R] := Module.End R (ℕ → R)

def q9 : Endo R where
  toFun v := fun k => Nat.casesOn k 0 v
  map_add' _ _ := by ext k; cases k <;> simp
  map_smul' _ _ := by ext k; cases k <;> simp

def qw (q : R) : Endo R where
  toFun v := fun k => qnum q (k+1)*v (k+1)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

def q0 (q : R) : Endo R := q9+qw q
def q1 (q : R) : Endo R := q9+q • qw q

@[simp] theorem raise_zero (v : ℕ → R) : q9 v 0=0 := rfl
@[simp] theorem raise_succ (v : ℕ → R) (k : ℕ) : q9 v (k+1)=v k := rfl
@[simp] theorem lower_apply (q : R) (v : ℕ → R) (k : ℕ) :
    qw q v k=qnum q (k+1)*v (k+1) := rfl

theorem qE (q : R) : q0 q * q9=1+q9 * q1 q := by
  ext v h
  cases h <;> simp [q0,q1,Module.End.mul_apply,qnum] <;> ring

theorem ze (q : R) :
    (q1 q)^2 + q • ((q0 q)^2) =
      (q+1) • (q0 q*q1 q)+(q-1) • (1 : Endo R) := by
  ext v h
  cases h with
  | zero => simp [q0,q1,pow_two,Module.End.mul_apply,qnum] ; ring
  | succ h =>
    cases h <;> simp [q0,q1,pow_two,Module.End.mul_apply,qnum] <;> ring

def qc : ℕ → R | 0 => 1 | _+1 => 0

theorem qn (q : R) : qw q qc=0 := by ext h; simp [qc]

def q2 : Endo R →ₗ[R] R where
  toFun M := M qc 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem qO (M : Endo R) : q2 (q9*M)=0 := rfl

theorem qC (q : R) (M : Endo R) :
    q2 (M*q9)=q2 (M*q0 q) := by
  change M (q9 qc) 0=M (q0 q qc) 0
  simp [q0,qn]

theorem qz (q : R) (M : Endo R) : q2 (M*q1 q)=q2 (M*q0 q) := by
  change M (q1 q qc) 0=M (q0 q qc) 0
  simp [q0,q1,qn]

theorem zd (q : R) (m : ℕ) :
    q0 q^m * q9=q9 * q1 q^m+
      ∑ k ∈ range m, q0 q^(m-1-k)*q1 q^k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (q0 q),mul_assoc,qE,mul_add,mul_one,← mul_assoc,ih,add_mul,
      Finset.sum_mul,Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel,Nat.sub_zero,pow_zero,mul_one]
    have hs : (∑ k ∈ range m, q0 q^(m-1-k)*q1 q^k*q1 q) =
        ∑ k ∈ range m, q0 q^(m-(k+1))*q1 q^(k+1) := by
      apply sum_congr rfl; intro k _
      rw [mul_assoc,← pow_succ,show m-1-k=m-(k+1) by omega]
    rw [hs,mul_assoc,← pow_succ]
    abel

def entry (q : R) (j k : ℕ) := q2 (q0 q^(2*j-k)*q1 q^k)

theorem z5 (q : R) (j : ℕ) :
    entry q (j+1) 0=∑ k ∈ range (2*j+1), entry q j k := by
  have h:=congrArg (q2 (R:=R)) (zd q (2*j+1))
  rw [qC q _] at h
  simp only [map_add,map_sum,qO,zero_add,← pow_succ] at h
  simpa [entry,show 2*(j+1)=2*j+1+1 by omega] using h

theorem zf (q : R) (j : ℕ) : entry q (j+1) 1=entry q (j+1) 0 := by
  simp [entry,qz,← pow_succ,show 2*(j+1)-1+1=2*(j+1) by omega]

theorem qr (q : R) (j k : ℕ) (hk : k ≤ 2*j) :
    entry q (j+1) (k+2)+q*entry q (j+1) k=
      (q+1)*entry q (j+1) (k+1)+(q-1)*entry q j k := by
  let S:=q0 q; let B:=q1 q
  let m:=2*j-k
  have h:=congrArg (fun M : Endo R => q2 (S^m*M*B^k)) (ze q)
  change q2 (S^m*(B^2+q • S^2)*B^k)=q2 (S^m*((q+1) • (S*B)+(q-1) • 1)*B^k) at h
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,map_add,map_smul,smul_eq_mul,mul_one] at h
  have e0 : 2*(j+1)-k=m+2 := by dsimp [m];omega
  have e1 : 2*(j+1)-(k+1)=m+1 := by dsimp [m];omega
  have e2 : 2*(j+1)-(k+2)=m := by dsimp [m];omega
  change q2 (S^_ * B^_) + q*q2 (S^_ * B^_) =
    (q+1)*q2 (S^_ * B^_)+(q-1)*q2 (S^_ * B^_)
  rw [e0,e1,e2]
  have middle : S^m*(S*B)*B^k=S^(m+1)*B^(k+1) := by
    rw [pow_succ S m,pow_succ' B k];simp only [mul_assoc]
  have first : S^m*B^2*B^k=S^m*B^(k+2) := by rw [mul_assoc,← pow_add,Nat.add_comm 2 k]
  have second : S^m*S^2*B^k=S^(m+2)*B^k := by rw [← pow_add]
  simpa only [middle,first,second,add_mul] using h

end Conjectures.Skew

namespace Conjectures.Skew
open Finset
variable {R : Type*} [CommRing R]

def layer (q : R) : ℕ → ℕ → R
  | 0, k => if k=0 then 1 else 0
  | j+1,k => ∑ l ∈ range (2*j+1), layer q j l*q^(k-l-1)

theorem qR (q : R) (k l : ℕ) :
    q^(k+2-l-1)+q*q^(k-l-1)=(q+1)*q^(k+1-l-1)+(if l=k then q-1 else 0) := by
  rcases lt_trichotomy l k with h|rfl|h
  · have h1:k+1-l-1=(k-l-1)+1 := by omega
    have h2:k+2-l-1=((k-l-1)+1)+1 := by omega
    rw [h2,h1,pow_succ,pow_succ,if_neg h.ne];ring
  · simp
    <;>ring
  · simp [show k+2-l-1=0 by omega,show k-l-1=0 by omega,
      show k+1-l-1=0 by omega,h.ne'] <;>ring

theorem z4 (q : R) (j k : ℕ) (hk : k ≤ 2*j) :
    layer q (j+1) (k+2)+q*layer q (j+1) k=
      (q+1)*layer q (j+1) (k+1)+(q-1)*layer q j k := by
  have pointwise (l : ℕ) := congrArg (fun z => layer q j l*z) (qR q k l)
  have eq := Finset.sum_congr (s₁:=range (2*j+1)) rfl (fun l _ => pointwise l)
  simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
    if_pos (show k∈range (2*j+1) from mem_range.mpr (by omega))] at eq
  simp only [layer,Finset.mul_sum]
  convert eq using 2 <;> first | rfl | apply sum_congr rfl; intro l _; ring | ring

theorem qY (q : R) (j k : ℕ) (hk : k ≤ 2*j) : layer q j k=entry q j k := by
  induction j generalizing k with
  | zero =>
    obtain rfl : k=0 := by omega
    simp [layer,entry,q2,qc]
  | succ j ih =>
    have base : layer q (j+1) 0=entry q (j+1) 0 := by
      rw [z5]
      simp only [layer,Nat.zero_sub,pow_zero,mul_one]
      apply sum_congr rfl;intro l hl;exact ih _ (by have:=mem_range.mp hl;omega)
    induction k using Nat.strong_induction_on with
    | h k hk' =>
      match k with
      | 0 => exact base
      | 1 =>
        rw [zf,← base]
        simp [layer,show ∀ l : ℕ, 1-l-1=0 by omega]
      | k+2 =>
        have h0:=hk' k (by omega) (by omega)
        have h1:=hk' (k+1) (by omega) (by omega)
        have hp:=ih k (by omega)
        have hw:=z4 q j k (by omega)
        have ha:=qr q j k (by omega)
        rw [h0,h1,hp] at hw
        linear_combination hw-ha

end Conjectures.Skew

namespace Conjectures.Skew
open Finset
abbrev Step := Fin 3

def q6 (start finish : ℕ) : List Step :=
  if start ≤ finish then List.replicate (finish-start) 2 else List.replicate (start-finish) 1

def block (l k : ℕ) (w : List Step) := q6 (l+1) k ++ 0::w

theorem qi (l k : ℕ) : ∀ a∈q6 l k,a != 0 := by
  intro a ha
  unfold q6 at ha
  split at ha <;> have he:=List.eq_of_mem_replicate ha <;> subst a <;> decide

@[simp] theorem z8 (l k : ℕ) : (q6 l k).count 0=0 := by
  unfold q6;split <;> simp [List.count_replicate]
@[simp] theorem za (l k : ℕ) : (q6 l k).count 2=k-l := by
  unfold q6;split <;> simp_all [List.count_replicate] <;> omega
@[simp] theorem z9 (l k : ℕ) : (q6 l k).count 1=l-k := by
  unfold q6;split <;> simp_all [List.count_replicate] <;> omega

theorem qo {l r k : ℕ} {w z : List Step} (h : block l k w=block r k z) :
    l=r ∧ w=z := by
  have pre:=congrArg (List.takeWhile fun s : Step => s != 0) h
  have suf:=congrArg (List.dropWhile fun s : Step => s != 0) h
  have take (i : ℕ) (u : List Step) :
      (block i k u).takeWhile (fun s => s != 0)=q6 (i+1) k := by
    rw [block,List.takeWhile_append_of_pos (qi (i+1) k)]
    simp [List.takeWhile]
  have drop (i : ℕ) (u : List Step) :
      (block i k u).dropWhile (fun s => s != 0)=0::u := by
    rw [block,List.dropWhile_append_of_pos (qi (i+1) k)]
    rfl
  simp only [take] at pre
  simp only [drop,List.cons.injEq,true_and] at suf
  have a:=congrArg (List.count (2:Step)) pre
  have d:=congrArg (List.count (1:Step)) pre
  simp at a d
  exact ⟨by omega,suf⟩

def words : ℕ → ℕ → Finset (List Step)
  | 0,k => if k=0 then {[]} else ∅
  | j+1,k => if k ≤ 2*(j+1) then (range (2*j+1)).biUnion fun l =>
      (words j l).image (block l k) else ∅

theorem qb {j k : ℕ} {v : List Step} : v∈words (j+1) k ↔
    k ≤ 2*(j+1) ∧ ∃ l ≤ 2*j, ∃ w∈words j l, block l k w=v := by
  rw [words];split <;> simp_all [Nat.lt_succ_iff]

theorem qt {j k : ℕ} {v : List Step} (h : v∈words j k) : k ≤ 2*j := by
  cases j with
  | zero => simpa [words,ite_true] using (show k=0 by by_contra he;simpa [words,he] using h)
  | succ j => exact (qb.mp h).1

theorem qh {j k : ℕ} {v : List Step} (h : v∈words j k) :
    v.count 0=j ∧ v.count 0+v.count 2=v.count 1+k := by
  induction j generalizing k v with
  | zero =>
    have : k=0 := by have:=qt h;omega
    subst k;simp [words] at h;subst v;decide
  | succ j ih =>
    obtain ⟨_,l,_,w,hw,rfl⟩:=qb.mp h
    obtain ⟨hc,hh⟩:=ih hw
    simp [block,List.count_cons,hc] <;> omega

theorem qD (v : List Step) : v.length=v.count 0+v.count 1+v.count 2 := by
  induction v with
  | nil => rfl
  | cons a v ih => fin_cases a <;> simp [List.count_cons,ih] <;> omega

theorem qf {j : ℕ} {v : List Step} (hv : v∈words j 0) :
    v.length=2*(j+v.count 2) := by
  have :=qh hv; have :=qD v;omega

theorem qv (j k : ℕ) : (range (2*j+1) : Set ℕ).PairwiseDisjoint
    (fun l => (words j l).image (block l k)) := by
  intro a _ b _ h
  apply disjoint_left.mpr
  intro v ha hb
  obtain ⟨w,_,rfl⟩:=mem_image.mp ha
  obtain ⟨z,_,he⟩:=mem_image.mp hb
  exact h (qo he).1.symm

end Conjectures.Skew

namespace Conjectures.Skew
open Finset

inductive Reach : ℕ → ℕ → List Step → Prop where
  | empty : Reach 0 0 []
  | north {j k w} : Reach j k w → Reach (j+1) (k+1) (0::w)
  | down {j k w} : Reach j (k+1) w → w.head?≠some 2 → Reach j k (1::w)
  | anti {j k w} : Reach j k w → k < 2*j → w.head?≠some 1 → Reach j (k+1) (2::w)

theorem qa {j k w} (h : Reach j k w) : k ≤ 2*j := by
  induction h <;> omega

theorem zg {j k r w} (h : Reach j (k+r) w) (hh : w.head?≠some 2) :
    Reach j k (List.replicate r 1 ++ w) := by
  induction r generalizing k with
  | zero => simpa using h
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append]
    apply Reach.down
    · apply ih (k:=k+1)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    · cases r <;> simp_all [List.replicate_succ]

theorem zh {j k r w} (h : Reach j k w) (hh : w.head?≠some 1) (bound : k+r ≤ 2*j) :
    Reach j (k+r) (List.replicate r 2 ++ w) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append]
    apply Reach.anti (ih (by omega)) (by omega)
    cases r <;> simp_all [List.replicate_succ]

theorem z1 {j l k w} (h : Reach j l w) (hk : k ≤ 2*(j+1)) :
    Reach (j+1) k (block l k w) := by
  have hh:=Reach.north h
  unfold block q6
  split
  · rename_i hl
    have he : l+1+(k-(l+1))=k := by omega
    simpa only [he] using zh (r:=k-(l+1)) hh (by simp) (by omega)
  · rename_i hl
    apply zg (r:=(l+1)-k) _ (by simp)
    simpa only [show k+(l+1-k)=l+1 by omega] using hh

theorem qQ {j k w} (h : w∈words j k) : Reach j k w := by
  induction j generalizing k w with
  | zero =>
    have : k=0 := by have:=qt h;omega
    subst k;simp [words] at h;subst w;exact .empty
  | succ j ih =>
    obtain ⟨hk,l,_,v,hv,rfl⟩:=qb.mp h
    exact z1 (ih hv) hk

theorem z2 (l : ℕ) (w : List Step) : block l (l+1) w=0::w := by simp [block,q6]

theorem z6 {l k : ℕ} {w : List Step} (hh : (block l (k+1) w).head?≠some 2) :
    block l k w=1::block l (k+1) w := by
  have le : k+1 ≤ l+1 := by
    by_contra! h
    obtain ⟨r,hr⟩:=Nat.exists_eq_succ_of_ne_zero (show k+1-(l+1)≠0 by omega)
    simp [block,q6,show l+1 ≤ k+1 by omega,hr,List.replicate_succ] at hh
  have he : l+1-k=(l+1-(k+1))+1 := by omega
  by_cases heq : l+1=k+1
  · simp [block,q6,show ¬l+1 ≤ k by omega,show l+1 ≤ k+1 by omega,heq]
  · simp [block,q6,show ¬l+1 ≤ k by omega,show ¬l+1 ≤ k+1 by omega,he,List.replicate_succ]

theorem z7 {l k : ℕ} {w : List Step} (hh : (block l k w).head?≠some 1) :
    block l (k+1) w=2::block l k w := by
  have le : l+1 ≤ k := by
    by_contra! h
    obtain ⟨r,hr⟩:=Nat.exists_eq_succ_of_ne_zero (show l+1-k≠0 by omega)
    simp [block,q6,show ¬l+1 ≤ k by omega,hr,List.replicate_succ] at hh
  simp [block,q6,le,show l+1 ≤ k+1 by omega,show k+1-(l+1)=(k-(l+1))+1 by omega,
    List.replicate_succ]

theorem qS {j k w} (h : Reach j k w) : w∈words j k := by
  induction h with
  | empty => simp [words]
  | @north j k w h ih =>
    exact qb.mpr ⟨by have:=qa h;omega,k,qa h,w,ih,z2 ..⟩
  | @down j k w h hh ih =>
    cases j with
    | zero => have:=qa h;omega
    | succ j =>
      obtain ⟨hb,l,hl,v,hv,rfl⟩:=qb.mp ih
      exact qb.mpr ⟨by omega,l,hl,v,hv,z6 hh⟩
  | @anti j k w _ hb hh ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨_,l,hl,v,hv,rfl⟩:=qb.mp ih
      exact qb.mpr ⟨by omega,l,hl,v,hv,z7 hh⟩

end Conjectures.Skew

namespace Conjectures.Skew

export OMA.S_oeis_a230823 (dx dy)

def total (f : Step → ℤ) (w : List Step) := (w.map f).sum

@[simp] theorem qF (f : Step → ℤ) (w : List Step) : total f w.reverse=total f w := by
  simp [total]
@[simp] theorem total_cons (f : Step → ℤ) (s : Step) (w : List Step) :
    total f (s::w)=f s+total f w := rfl
@[simp] theorem qk (f : Step → ℤ) (s : Step) (w : List Step) :
    total f (w++[s])=total f w+f s := by simp [total]

def qd (s t : Step) := ¬(s=1 ∧ t=2) ∧ ¬(s=2 ∧ t=1)

def walls (w : List Step) := ∀ i ≤ w.length,
  0 ≤ total dx (w.take i) ∧ 0 ≤ total dy (w.take i)

def q8 (w : List Step) := walls w ∧ w.IsChain qd

theorem z3 (w : List Step) (s : Step) : walls (w++[s]) ↔
    walls w ∧ 0 ≤ total dx w+dx s ∧ 0 ≤ total dy w+dy s := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_,?_⟩
    · simpa only [List.take_append_of_le_length hi] using
        h i (by simp;omega)
    · simpa only [List.take_length,qk] using h _ le_rfl
  · rintro ⟨h,hx,hy⟩ i hi
    by_cases he : i ≤ w.length
    · simpa only [List.take_append_of_le_length he] using h i he
    · have : (w++[s]).length=i := by simp at hi ⊢;omega
      simpa only [List.take_of_length_le this.le,qk] using And.intro hx hy

theorem qe (w : List Step) (s : Step) : q8 (w++[s]) ↔
    q8 w ∧ (0 ≤ total dx w+dx s ∧ 0 ≤ total dy w+dy s) ∧
      ∀ u∈w.getLast?,qd u s := by
  simp [q8,z3,List.isChain_append,and_assoc,and_left_comm,and_comm]

theorem qs {j k w} (h : Reach j k w) :
    total dx w=2*(j:ℤ)-k ∧ total dy w=k := by
  induction h <;> simp_all [total,dx,dy] <;> omega

@[simp] theorem legal_nil : q8 [] := by simp [q8,walls,total]

theorem qT {j k w} (h : Reach j k w) : q8 w.reverse := by
  induction h with
  | empty => simpa
  | @north j k w hw ih =>
    rw [List.reverse_cons,qe]
    have ⟨hx,hy⟩:=qs hw
    have hb:=qa hw
    refine ⟨ih,?_,?_⟩
    · simp [hx,hy,dx,dy];omega
    · intro u _;simp [qd]
  | @down j k w hw hh ih =>
    rw [List.reverse_cons,qe]
    have ⟨hx,hy⟩:=qs hw
    have hb:=qa hw
    refine ⟨ih,?_,?_⟩
    · simp [hx,hy,dx,dy];omega
    · intro u hu
      simp [qd];intro he;subst u
      exact hh (by simpa using hu)
  | @anti j k w hw hk hh ih =>
    rw [List.reverse_cons,qe]
    have ⟨hx,hy⟩:=qs hw
    refine ⟨ih,?_,?_⟩
    · simp [hx,hy,dx,dy];omega
    · intro u hu
      simp [qd];intro he;subst u
      exact hh (by simpa using hu)

theorem qX (w : List Step) (h : q8 w) : ∃ j k, Reach j k w.reverse := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0,0,.empty⟩
  | append_singleton w s ih =>
    obtain ⟨hw,⟨hx,hy⟩,hc⟩:=(qe w s).mp h
    obtain ⟨j,k,hr⟩:=ih hw
    have ⟨ex,ey⟩:=qs hr
    rw [qF] at ex ey
    rw [ex] at hx;rw [ey] at hy
    rw [List.reverse_append];change ∃ j k, Reach j k (s::w.reverse)
    fin_cases s
    · exact ⟨_,_,.north hr⟩
    · have hn : 0 < k := by simp [dy] at hy;omega
      obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
      refine ⟨j,t,.down hr (fun hh => ?_)⟩
      have hlast : (2:Step)∈w.getLast? := by simpa using hh
      exact (hc 2 hlast).2 ⟨rfl,rfl⟩
    · have hn : k < 2*j := by simp [dx] at hx;omega
      refine ⟨j,k+1,.anti hr hn (fun hh => ?_)⟩
      have hlast : (1:Step)∈w.getLast? := by simpa using hh
      exact (hc 1 hlast).1 ⟨rfl,rfl⟩

end Conjectures.Skew

namespace Conjectures.Skew
open Finset

export OMA.S_oeis_a230823 (posX posY IsPath a)

theorem qg {m : ℕ} (w : Fin m → Step) (f : Step → ℤ) (i : ℕ) :
    total f ((List.ofFn w).take i) = ∑ j : Fin m, if j.val < i then f (w j) else 0 := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    by_cases hi : i < m
    · rw [List.take_succ_eq_append_getElem (by simpa using hi),qk,ih,List.getElem_ofFn]
      have split (j : Fin m) : (if j.val < i+1 then f (w j) else 0) =
          (if j.val < i then f (w j) else 0)+(if j=⟨i,hi⟩ then f (w j) else 0) := by
        rcases lt_trichotomy j.val i with hl|he|hg
        · rw [if_pos (by omega),if_pos hl,if_neg (fun hj => hl.ne (congrArg Fin.val hj))]
          simp
        · rw [if_pos (by omega),if_neg (by omega),if_pos (Fin.ext he),zero_add]
        · rw [if_neg (by omega),if_neg (by omega),if_neg (fun hj => hg.ne' (congrArg Fin.val hj))]
          simp
      simp_rw [split];simp [Finset.sum_add_distrib]
    · have hb : (List.ofFn w).length ≤ i+1 := by simp;omega
      rw [List.take_of_length_le hb]
      simp [total,List.map_ofFn,Fin.sum_ofFn,show ∀ j : Fin m,j.val < i+1 from fun j => by omega]

theorem qU {m : ℕ} (w : Fin m → Step) :
    IsPath w ↔ q8 (List.ofFn w) ∧ total dy (List.ofFn w)=0 := by
  have endY : posY w m=total dy (List.ofFn w) := by
    simpa only [posY,List.take_of_length_le (show (List.ofFn w).length ≤ m by simp)] using (qg w dy m).symm
  have walls_iff : walls (List.ofFn w) ↔ ∀ i ≤ m, 0 ≤ posX w i ∧ 0 ≤ posY w i := by
    simp only [walls,List.length_ofFn,qg,posX,posY]
  rw [IsPath,q8,walls_iff,endY,List.isChain_ofFn]
  constructor
  · rintro ⟨hw,he,hn⟩
    exact ⟨⟨hw,fun i hi => hn ⟨i,by omega⟩ ⟨i+1,hi⟩ rfl⟩,he⟩
  · rintro ⟨⟨hw,hn⟩,he⟩
    refine ⟨hw,he,fun i j hj => ?_⟩
    obtain ⟨b,hb⟩:=j
    dsimp at hj;subst b
    exact hn i.val hb

def ql (n j : ℕ) := (words j 0).filter (fun w => w.count 2=n-j)

open Classical in
theorem qZ (n : ℕ) :
    ((univ.filter (fun w : Fin (2*n) → Step => IsPath w)).image
      (fun w => (List.ofFn w).reverse)) = (range (n+1)).biUnion (ql n) := by
  classical
  ext v
  simp only [mem_image,mem_filter,mem_univ,true_and,mem_biUnion,mem_range,Nat.lt_succ_iff,
    ql]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨hl,he⟩:=(qU _).mp hw
    obtain ⟨j,k,hr⟩:=qX _ hl
    have hy:=(qs hr).2
    rw [qF,he] at hy
    have : k=0 := by omega
    subst k
    have hm:=qS hr
    have hlen:=qf hm
    simp only [List.length_reverse,List.length_ofFn] at hlen
    exact ⟨j,by omega,hm,by omega⟩
  · rintro ⟨j,hj,hv,hn⟩
    have len : v.length=2*n := by have:=qf hv;omega
    let w : Fin (2*n) → Step := fun i => v.reverse[i.val]'(by simp [len])
    have he : List.ofFn w=v.reverse := by
      apply List.ext_getElem
      · simp [len]
      · intro i hi hv';simp [w]
    refine ⟨w,(qU _).mpr ?_,by simp [he]⟩
    have hr:=qQ hv
    rw [he]
    exact ⟨qT hr,by simpa using (qs hr).2⟩

theorem qu (n : ℕ) : a n=∑ j∈range (n+1),(ql n j).card := by
  classical
  have h:=congrArg Finset.card (qZ n)
  rw [card_image_of_injective _ (fun x y hxy => List.ofFn_injective
    (List.reverse_injective hxy)),card_biUnion] at h
  · exact h
  · intro i _ j _ hne
    apply disjoint_left.mpr
    intro w hi hj
    exact hne (((qh (mem_filter.mp hi).1).1).symm.trans (qh (mem_filter.mp hj).1).1)

end Conjectures.Skew

namespace Conjectures.Skew
open Finset PowerSeries
open scoped PowerSeries
variable {R : Type*} [CommRing R]

def walk (q : R) (t h : ℕ) := (q0 q^t) qc h

theorem zb (q : R) (t : ℕ) :
    walk q (t+1) 0=qnum q 1*walk q t 1 := by
  rw [walk,pow_succ' (q0 q)]
  simp [Module.End.mul_apply,q0,walk]

theorem qp (q : R) (t h : ℕ) :
    walk q (t+1) (h+1)=walk q t h+qnum q (h+2)*walk q t (h+2) := by
  rw [walk,pow_succ' (q0 q)]
  simp [Module.End.mul_apply,q0,walk]

theorem qI (q : R) {t h : ℕ} (lt : t < h) : walk q t h=0 := by
  induction t generalizing h with
  | zero =>
    obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero lt.ne'
    simp [walk,qc]
  | succ t ih =>
    obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
    rw [qp,ih (by omega),ih (by omega)];simp

theorem zc (q : R) (t : ℕ) : walk q t t=1 := by
  induction t with
  | zero => simp [walk,qc]
  | succ t ih => rw [qp,ih,qI q (by omega)];simp

def q7 (q : R) (r h : ℕ) := walk q (2*r+h) h

theorem qj (q : R) (h : ℕ) : q7 q 0 h=1 := by simp [q7,zc]
theorem qW (q : R) (r : ℕ) :
    q7 q (r+1) 0=qnum q 1*q7 q r 1 := by
  simpa [q7,show 2*(r+1)=2*r+1+1 by omega] using zb q (2*r+1)
theorem qV (q : R) (r h : ℕ) :
    q7 q (r+1) (h+1)=q7 q (r+1) h+qnum q (h+2)*q7 q r (h+2) := by
  simpa [q7,show 2*r+(h+2)=2*(r+1)+h by omega,Nat.add_assoc] using
    qp q (2*(r+1)+h) h

theorem qP (q : R) (r : ℕ) : entry q r 0=q7 q r 0 := by
  simp [entry,q7,walk,q2]

noncomputable section
abbrev q5 := ℚ⟦X⟧
def q4 (n h : ℕ) : q5 :=
  ∑ r∈range (n+1), X^r * q7 (X : q5) r h

theorem qL (h : ℕ) : q4 0 h=1 := by simp [q4,qj]

theorem qN (n : ℕ) : q4 (n+1) 0=1+X*qnum (X:q5) 1*q4 n 1 := by
  rw [q4,sum_range_succ',qj,pow_zero,one_mul]
  rw [add_comm,q4,mul_sum]
  congr 1
  apply sum_congr rfl;intro r _
  rw [qW,pow_succ];ring

theorem qM (n h : ℕ) :
    q4 (n+1) (h+1)=q4 (n+1) h+X*qnum (X:q5) (h+2)*q4 n (h+2) := by
  unfold q4
  rw [sum_range_succ' (fun r => X^r*q7 (X:q5) r (h+1)),
    sum_range_succ' (fun r => X^r*q7 (X:q5) r h)]
  simp only [pow_zero,one_mul,qj,mul_sum]
  have he (r : ℕ) : X^(r+1)*q7 (X:q5) (r+1) (h+1) =
      X^(r+1)*q7 X (r+1) h + X*qnum X (h+2)*(X^r*q7 X r (h+2)) := by
    rw [qV,pow_succ];ring
  simp only [he,sum_add_distrib];abel

end
end Conjectures.Skew

namespace Conjectures.Skew
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

export OMA.S_oeis_a230823 (Wd)

theorem qm (k : ℕ) : (∑ i∈Icc 1 k,(X : q5)^i)=X*qnum X k := by
  have eq : Icc 1 k=(range k).image (fun i => i+1) := by
    ext i;simp only [mem_Icc,mem_image,mem_range]
    constructor
    · rintro ⟨ha,hb⟩;exact ⟨i-1,by omega,by omega⟩
    · rintro ⟨m,hm,rfl⟩;omega
  have geom (n : ℕ) : (∑ i∈range n,(X:q5)^i)=qnum X n := by
    induction n with
    | zero => simp [qnum]
    | succ n ih =>
      rw [sum_range_succ',qnum,← ih,mul_sum]
      simp only [pow_succ',pow_zero];ring
  rw [eq,sum_image (fun _ _ _ _ h => by omega),←geom,mul_sum]
  apply sum_congr rfl;intro i _;rw [pow_succ']

def tailF (d h : ℕ) : q5 := (Wd (d-h) (h+1))⁻¹
def q3 (d h : ℕ) : q5 := ∏ i∈range (h+1),tailF d i

theorem qB (d h : ℕ) : constantCoeff (tailF d h)=1 := by
  unfold tailF
  cases d-h with
  | zero => simp [Wd]
  | succ n => simp [Wd,qm]

theorem qq (d h : ℕ) : constantCoeff (q3 d h)=1 := by
  simp [q3,qB]

theorem qG {d h : ℕ} (hh : h < d) :
    tailF d h=1+X*qnum X (h+1)*tailF d h*tailF d (h+1) := by
  have he : d-h=(d-(h+1))+1 := by omega
  have prod : (1-X*qnum X (h+1)*tailF d (h+1))*tailF d h=1 := by
    unfold tailF;rw [he,Wd,qm]
    exact PowerSeries.mul_inv_cancel _ (by simp)
  linear_combination prod

theorem qK {d : ℕ} (hd : 0 < d) :
    q3 d 0=1+X*qnum X 1*q3 d 1 := by
  simpa [q3,Finset.prod_range_succ,mul_assoc] using qG (h:=0) hd

theorem qJ {d h : ℕ} (hh : h+1 < d) :
    q3 d (h+1)=q3 d h+X*qnum X (h+2)*q3 d (h+2) := by
  have he : ∀ k,q3 d (k+1)=q3 d k*tailF d (k+1) :=
    fun k => Finset.prod_range_succ _ _
  rw [he (h+1),he h]
  linear_combination q3 d h * qG hh

theorem qH {n : ℕ} {u v w : q5} (h : X^(n+1) ∣ u-v) :
    X^(n+2) ∣ X*w*(u-v) := by
  obtain ⟨t,ht⟩:=h
  refine ⟨w*t,?_⟩;rw [ht,pow_succ (X:q5) (n+1)];ring

theorem qy (d n h : ℕ) (bound : n+h ≤ d) :
    (X : q5)^(n+1) ∣ q3 d h-q4 n h := by
  induction n generalizing h with
  | zero =>
    rw [qL];simp only [Nat.zero_add,pow_one,X_dvd_iff,map_sub,qq,map_one,sub_self]
  | succ n ih =>
    induction h with
    | zero =>
      rw [qK (by omega),qN]
      convert qH (w:=qnum (X:q5) 1) (ih 1 (by omega)) using 1 <;> ring
    | succ h hh =>
      rw [qJ (by omega),qM]
      have a:=hh (by omega)
      have b:=qH (w:=qnum (X:q5) (h+2)) (ih (h+2) (by omega))
      convert dvd_add a b using 1 <;> ring

theorem qA (n : ℕ) : coeff n (q4 n 0)=coeff n ((Wd (n+1) 1)⁻¹) := by
  have h:=(X_pow_dvd_iff.mp (qy (n+1) n 0 (by omega))) n (by omega)
  rw [map_sub,sub_eq_zero] at h
  simpa [q3,tailF] using h.symm

end
end Conjectures.Skew

namespace Conjectures.Skew
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

theorem qx {R : Type*} [CommRing R] (q : R) (j k : ℕ) (hk : k ≤ 2*j) :
    ∑ w∈words j k,q^(w.count 2)=layer q j k := by
  induction j generalizing k with
  | zero =>
    have : k=0 := by omega
    subst k;simp [words,layer]
  | succ j ih =>
    rw [words,if_pos hk,sum_biUnion (qv j k),layer]
    apply sum_congr rfl; intro l hl
    rw [sum_image (fun _ _ _ _ e => (qo e).2),
      ← ih l (by have:=mem_range.mp hl;omega),Finset.sum_mul]
    apply sum_congr rfl;intro w _
    simp [block,List.count_cons,show k-(l+1)=k-l-1 by omega,pow_add,mul_comm]

theorem z0 (j r : ℕ) :
    coeff r (layer (X : q5) j 0)=((words j 0).filter (fun w => w.count 2=r)).card := by
  rw [← qx (X:q5) j 0 (by omega),map_sum]
  simp only [coeff_X_pow,eq_comm (a:=r),Finset.sum_boole]

theorem gutkovskiy_fraction (n : ℕ) :
    (a n : ℚ)=coeff n ((Wd (n+1) 1)⁻¹) := by
  rw [← qA,q4,map_sum,qu,Nat.cast_sum]
  apply sum_congr rfl;intro j hj
  have h:=mem_range.mp hj
  rw [← qP,← qY (X:q5) j 0 (by omega),coeff_X_pow_mul',if_pos (by omega),
    z0]
  rfl

end
end Conjectures.Skew

theorem OMA.solution : type_of% @OMA.S_oeis_a230823.main := Conjectures.Skew.gutkovskiy_fraction

import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! Place the columns so that each row has at most three marks. There are at
most seven triples. The total number of pairs plus twice the number of triples
is at most seventeen.
Credit: @Katsurado
-/
namespace ToroidalSmallColumns
open Finset
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

variable {I : Type*} [DecidableEq I]

/-- Starting row coordinates of a column, translated by its chosen offset. -/
def row (R : I → Finset K) (s : Finset I) (v : I → K) (y : K) :=
  s.filter (fun i => y-v i∈R i)
end ToroidalSmallColumns

namespace ToroidalSide35Empty

open Finset ToroidalSmallColumns
variable {K I : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] [DecidableEq I]

/-- Bound on empty rows after processing an ordered list of column sizes. -/
def curve (n e : ℕ) (sizes : List ℕ) : ℕ :=
  sizes.foldl (fun empty size => empty*(n-size)/n) e

theorem curve_mono (n : ℕ) (sizes : List ℕ) {a b : ℕ} (ab : a ≤ b) :
    curve n a sizes ≤ curve n b sizes := by
  induction sizes generalizing a b with
  | nil => exact ab
  | cons s tail ih =>
    exact ih (Nat.div_le_div_right (Nat.mul_le_mul_right (n-s) ab))

/-- The empty rows in an initial set E after applying shifts to columns s. -/
noncomputable def emptyIn (R : I → Finset K) (E : Finset K) (s : Finset I) (v : I → K) : Finset K := by
  classical exact E.filter (fun y => ∀ i ∈ s, y-v i ∉ R i)

theorem one_step (E A : Finset K) :
    ∃ z : K, (E.filter (fun y => y-z∉A)).card ≤ E.card*(Fintype.card K-A.card)/(Fintype.card K) := by
  classical
  let f (z : K) := (E.filter (fun y => y-z∉A)).card
  have visit (y : K) : (∑ z : K, if y-z∉A then 1 else 0) = Fintype.card K-A.card := by
    change (∑ z : K, (fun x : K => if x∉A then (1:ℕ) else 0) ((Equiv.subLeft y) z)) = _
    rw [(Equiv.subLeft y).sum_comp (fun x : K => if x∉A then (1:ℕ) else 0)]
    rw [← Finset.card_filter]
    have off : univ.filter (fun x : K => x∉A) = Aᶜ := by ext; simp
    rw [off,Finset.card_compl]
  have total : (∑ z : K, f z) = E.card*(Fintype.card K-A.card) := by
    simp only [f,card_filter]
    rw [Finset.sum_comm]
    simp_rw [visit]
    simp
  obtain ⟨z,_,hz⟩ := univ.exists_min_image f (univ_nonempty (α:=K))
  refine ⟨z,(Nat.le_div_iff_mul_le Fintype.card_pos).mpr ?_⟩
  calc
    _ = ∑ _w : K, f z := by simp [f,Nat.mul_comm]
    _ ≤ ∑ w : K, f w := sum_le_sum (fun w hw => hz _ hw)
    _ = _ := total

/-- Process the actual column indices in the displayed order. No finiteness
assumption on the index type is needed. -/
theorem ordered (R : I → Finset K) (cols : List I) (nd : cols.Nodup) (E : Finset K) :
    ∃ v : I → K, (emptyIn R E cols.toFinset v).card ≤ curve (Fintype.card K) E.card (cols.map (fun i => (R i).card)) := by
  classical
  induction cols generalizing E with
  | nil => exact ⟨fun _ => 0, by simp [emptyIn,curve]⟩
  | cons i tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨z,hz⟩ := one_step E (R i)
    let E' := E.filter (fun y => y-z∉R i)
    obtain ⟨v,old⟩ := ih rest E'
    let w := Function.update v i z
    have keep (y : K) : (∀ j∈tail.toFinset, y-w j∉R j) ↔ (∀ j∈tail.toFinset, y-v j∉R j) := by
      constructor <;> intro F j hj
      · have ne : j ≠ i := fun h => fresh (h ▸ (List.mem_toFinset.mp hj))
        simpa [w,Function.update_of_ne ne] using F j hj
      · have ne : j ≠ i := fun h => fresh (h ▸ (List.mem_toFinset.mp hj))
        simpa [w,Function.update_of_ne ne] using F j hj
    have eq : emptyIn R E (i::tail).toFinset w = emptyIn R E' tail.toFinset v := by
      ext y
      simp only [emptyIn,E',mem_filter,List.toFinset_cons,Finset.forall_mem_insert,keep,
        show w i=z by simp [w],and_assoc]
    refine ⟨w,?_⟩
    rw [eq]
    exact old.trans (curve_mono (Fintype.card K) _ hz)
end ToroidalSide35Empty

namespace ToroidalProfilePacking
open Finset ToroidalSmallColumns

private theorem sum_list {I : Type*} (s : Finset I) (f : I → ℕ) :
    (s.toList.map f).sum = ∑ i∈s, f i :=
  (Multiset.sum_map_toList s.val f).trans (Finset.sum_map_val s f)

/-- The nonempty columns account for every mark exactly once. -/
theorem columns {n : ℕ} (A : Fin n → Finset (Fin n)) (total : (∑ i, (A i).card) = n)
    (paired : ∀ i, (A i).Nonempty → 2 ≤ (A i).card) :
    let s := univ.filter (fun i => (A i).Nonempty)
    let cols := s.toList.map (fun i => (A i).card)
    cols.sum = n ∧ ∀ k∈cols, 2 ≤ k := by
  classical
  let s := univ.filter (fun i => (A i).Nonempty)
  let cols := s.toList.map (fun i => (A i).card)
  have sum : cols.sum=n := by
    rw [show cols.sum = ∑ i ∈ s, (A i).card from sum_list _ _]
    simp only [s,sum_filter]
    convert total using 1
    apply sum_congr rfl
    intro i _
    by_cases nonempty : (A i).Nonempty
    · simp [nonempty]
    · simp [not_nonempty_iff_eq_empty.mp nonempty]
  have two : ∀ k∈cols, 2 ≤ k := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact paired i (mem_filter.mp (Finset.mem_toList.mp hi)).2
  exact ⟨sum,two⟩
end ToroidalProfilePacking

namespace ToroidalSide40Reshift
open Finset ToroidalSmallColumns
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

/-- Rows in a given set hit by a single rotated column. -/
def hits (E A : Finset K) (t : K) : ℕ := (E.filter (fun y => y-t∈A)).card

theorem sum_hits (E A : Finset K) : (∑ t : K, hits E A t)=E.card*A.card := by
  classical
  have visits (y : K) : (∑ t : K, if y-t∈A then (1:ℕ) else 0)=A.card := by
    change (∑ t : K, (fun x : K => if x∈A then (1:ℕ) else 0) ((Equiv.subLeft y) t))=_
    rw [(Equiv.subLeft y).sum_comp (fun x : K => if x∈A then (1:ℕ) else 0),←Finset.card_filter]
    simp
  simp only [hits,card_filter]
  rw [sum_comm]
  simp_rw [visits]
  simp

/-- The set of rows of a specified load. -/
def level (load : K → ℕ) (k : ℕ) := univ.filter (fun y => load y=k)

def added (load : K → ℕ) (A : Finset K) (t y : K) :=
  load y + if y-t∈A then 1 else 0

/-- Empty rows separate into those still empty and those hit. -/
theorem zero_transition (load : K → ℕ) (A : Finset K) (t : K) :
    (level (added load A t) 0).card + hits (level load 0) A t = (level load 0).card := by
  classical
  simp only [hits,level,card_filter,sum_filter]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : y-t∈A <;> by_cases h : load y=0 <;> simp [added,hy,h]

/-- Each row of old size k+1 either stays or rises, while each hit on a
size-k row contributes a new row of size k+1. -/
theorem succ_transition (load : K → ℕ) (A : Finset K) (t : K) (k : ℕ) :
    (level (added load A t) (k+1)).card + hits (level load (k+1)) A t =
      (level load (k+1)).card + hits (level load k) A t := by
  classical
  simp only [hits,level,card_filter,sum_filter]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : y-t∈A
  · simp [added,hy,Nat.add_comm]
  · simp [added,hy]
end ToroidalSide40Reshift

namespace ToroidalSide40Incidence
open Finset ToroidalSmallColumns ToroidalSide40Reshift
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

def load (A : K → Finset K) (v : K → K) (y : K) := (row A univ v y).card

/-- Sum the number of hit rows over a selected set of old loads. -/
theorem hits_levels (r : K → ℕ) (I : Finset ℕ) (A : Finset K) (t : K) :
    (∑ k∈I, hits (level r k) A t)=hits (univ.filter (fun y => r y∈I)) A t := by
  classical
  let Q := univ.filter (fun y : K => y-t∈A)
  have by_level (k : ℕ) : hits (level r k) A t=(Q.filter (fun y => r y=k)).card := by
    apply congrArg Finset.card
    ext y
    simp [Q,level,and_comm]
  have by_set : hits (univ.filter (fun y => r y∈I)) A t=(Q.filter (fun y => r y∈I)).card := by
    apply congrArg Finset.card
    ext y
    simp [Q,and_comm]
  simp_rw [by_level]
  rw [by_set,sum_card_fiberwise_eq_card_filter]

theorem hits_total (r : K → ℕ) (I : Finset ℕ) (A : Finset K) (t : K)
    (cover : ∀ y, r y∈I) : (∑ k∈I, hits (level r k) A t)=A.card := by
  rw [hits_levels,filter_true_of_mem (fun y _ => cover y)]
  change (univ.filter (fun y => y-t∈A)).card=A.card
  have eq : univ.filter (fun y => y-t∈A)=A.map (Equiv.addRight t).toEmbedding := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_map,Equiv.toEmbedding_apply]
      change y-t∈A ↔ ∃x∈A,x+t=y
      constructor
      · intro h; exact ⟨y-t,h,sub_add_cancel y t⟩
      · rintro ⟨x,h,rfl⟩; simpa using h
  simp [eq]
end ToroidalSide40Incidence

namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]

/-- All possible differences of a point of P and a point of Q. -/
def diff (P Q : Finset K) := (P ×ˢ Q).image (fun p => p.1-p.2)

private theorem mem_diff {P Q : Finset K} {d : K} : d∈diff P Q ↔ ∃ a∈P, ∃ b∈Q, a-b=d := by
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp hp).1,b,(mem_product.mp hp).2,eq⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈P ×ˢ Q)

private theorem card_swap (P Q : Finset K) : (diff Q P).card = (diff P Q).card := by
  have inc (A B : Finset K) : (diff A B).card ≤ (diff B A).card := by
    apply card_le_card_of_injOn (fun d : K => -d) _ (fun a _ b _ e => neg_injective e)
    intro d hd
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_diff.mp hd
    exact mem_diff.mpr ⟨b,hb,a,ha,by abel⟩
  exact le_antisymm (inc Q P) (inc P Q)

private def agree (P : Finset K) (d : K) := P.filter (fun x => x-d∈P)

private theorem many {P Q : Finset K} {s t u : ℕ} (hp : P.card=s)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d : K} (hd : d∈diff Q Q) : u ≤ (agree P d).card := by
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_diff.mp hd
  let T (q : K) := P.map (Equiv.subRight q).toEmbedding
  have restricted (q : K) (hq : q∈Q) : T q ⊆ diff P Q := by
    intro p hu
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    exact mem_diff.mpr ⟨x,hx,q,hq,rfl⟩
  have cap := (card_le_card (union_subset (restricted b hb) (restricted c hc))).trans small
  have count := card_inter_add_card_union (T b) (T c)
  have trans (q : K) : (T q).card=s := by simp [T,hp]
  rw [trans,trans] at count
  have inject : ((T b)∩(T c)).card ≤ (agree P (b-c)).card := by
    apply card_le_card_of_injOn (fun x : K => x+b) _ (fun a _ z _ e => add_right_cancel e)
    intro x hx
    obtain ⟨u,hu,eu⟩ := mem_map.mp (mem_inter.mp hx).1
    obtain ⟨z,hz,ez⟩ := mem_map.mp (mem_inter.mp hx).2
    change u-b=x at eu
    change z-c=x at ez
    have h1 : x+b=u := by rw [←eu]; abel
    have h2 : x+b-(b-c)=z := by rw [←ez]; abel
    change x+b∈agree P (b-c)
    exact mem_filter.mpr ⟨by rwa [h1],by rwa [h2]⟩
  omega

private theorem closes {P Q : Finset K} {s t u : ℕ} (hp : P.card=s) (hs : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d e : K} (hd : d∈diff Q Q) (he : e∈diff Q Q) :
    d-e∈diff P P := by
  have h1 := many hp bound small hd
  have h2 := many hp bound small he
  have cap := card_le_card (union_subset (filter_subset _ _ : agree P d ⊆ P) (filter_subset _ _ : agree P e ⊆ P))
  change ((agree P d)∪(agree P e)).card ≤ P.card at cap
  have count := card_inter_add_card_union (agree P d) (agree P e)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((agree P d)∩(agree P e)).card by omega)
  have a := (mem_filter.mp (mem_inter.mp hx).1).2
  have b := (mem_filter.mp (mem_inter.mp hx).2).2
  exact mem_diff.mpr ⟨x-e,b,x-d,a,by abel⟩

/-- If each self-difference has more than half of the available representations,
the self-difference set forms a subgroup with the stated energy bound. -/
theorem difference_subgroup_budget [Fintype K] {P Q : Finset K} {s t u : ℕ}
    (hp : P.card=s) (hq : Q.card=s) (hs : 0 < s) (majority : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) :
    ∃ H : AddSubgroup K, (H : Set K)=(diff P P : Set K) ∧ s ≤ Nat.card H ∧ Nat.card H*u ≤ s*s := by
  classical
  have rev : (diff Q P).card ≤ t := (card_swap P Q).le.trans small
  have zero (A : Finset K) (sz : A.card=s) : (0:K) ∈ diff A A := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    exact mem_diff.mpr ⟨a,ha,a,ha,sub_self _⟩
  have same : diff P P = diff Q Q := by
    apply Subset.antisymm
    · intro d hd
      simpa only [sub_zero] using closes hq majority bound rev hd (zero P hp)
    · intro d hd
      simpa only [sub_zero] using closes hp majority bound small hd (zero Q hq)
  let D := diff P P
  have sub {x y : K} (hx : x∈D) (hy : y∈D) : x-y∈D :=
    closes hp majority bound small (same ▸ hx) (same ▸ hy)
  let H : AddSubgroup K := {
    carrier := (D : Set K)
    zero_mem' := zero P hp
    neg_mem' := fun {x} hx => by
      change -x∈D; simpa only [zero_sub] using sub (zero P hp) hx
    add_mem' := fun {x y} hx hy => by
      change x+y∈D
      have h := sub hx (sub (zero P hp) hy)
      simpa only [zero_sub,sub_neg_eq_add] using h }
  have sizeH : Nat.card H=D.card := by
    change Nat.card (↥(D : Set K))=D.card
    simp
  have lower : s ≤ D.card := by
    obtain ⟨p,pr⟩ := card_pos.mp (show 0 < P.card by omega)
    rw [←hp]
    apply card_le_card_of_injOn (fun x : K => x-p) _ (fun a _ b _ e => sub_left_inj.mp e)
    exact fun a ha => mem_diff.mpr ⟨a,ha,p,pr,rfl⟩
  have energy (d : K) : (agree P d).card ≤ ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
    apply card_le_card_of_injOn (fun x : K => (x,x-d)) _ (fun a _ b _ e => congrArg Prod.fst e)
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,by dsimp; abel⟩
  have total : D.card*u ≤ s*s := calc
    _ = ∑ _d∈D, u := by simp
    _ ≤ ∑ d∈D, ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
      apply sum_le_sum
      intro d hd
      exact (many hp bound small (same ▸ hd)).trans (energy d)
    _ ≤ (P×ˢP).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _
    _ = _ := by simp [hp]
  exact ⟨H,rfl,by simpa only [sizeH] using lower,by simpa only [sizeH] using total⟩

end ToroidalSide35Difference

namespace ToroidalThreeHorizontal
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
end ToroidalThreeHorizontal

namespace ToroidalSquareColumnStart
open Finset ToroidalSide35Difference ToroidalThreeHorizontal
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [IsAddCyclic G]

private theorem diag (A : Finset G) (pos : A.Nonempty) : (0:G)∈diff A A := by
  obtain ⟨a,ha⟩ := pos
  exact mem_image.mpr ⟨(a,a),mem_product.mpr ⟨ha,ha⟩,sub_self _⟩

private theorem min_diff (A : Finset G) (pos : A.Nonempty) : A.card≤(diff A A).card := by
  obtain ⟨b,hb⟩:=pos
  apply card_le_card_of_injOn (fun a => a-b) _ (fun _ _ _ _ e => (Equiv.subRight b).injective e)
  intro a ha
  exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

/-- In a cyclic group of square order, all m-point sets with at most m+1
self-differences have the same difference set, the kernel of multiplication by m. -/
private theorem small (m : ℕ) (hm : 3 ≤ m) (order : Fintype.card G=m*m)
    (A : Finset G) (sz : A.card=m) (low : (diff A A).card ≤ m+1) :
    (diff A A : Set G) = ((nsmulAddMonoidHom m : G→+G).ker : Set G) := by
  obtain ⟨H,eq,lb,ub⟩ := difference_subgroup_budget (u:=m-1) sz sz (by omega) (by omega) (by omega) low
  have upper : Nat.card H ≤ m+1 := by
    by_contra! bad
    have est := (Nat.mul_le_mul_right (m-1) (by omega : m+2 ≤ Nat.card H)).trans ub
    have add:=Nat.sub_add_cancel (show 1 ≤ m by omega)
    nlinarith only [est,congrArg (fun a : ℕ => a*m) add,add,hm]
  have dvd := H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α:=G),order] at dvd
  have hc : Nat.card H=m := by
    by_contra ne
    have hh : Nat.card H=m+1 := by omega
    rw [hh] at dvd
    have decomp : m*m=(m-1)*(m+1)+1 := by
      have hh:=Nat.sub_add_cancel (show 1 ≤ m by omega)
      nlinarith only [hh,congrArg (fun a : ℕ => a*m) hh]
    rw [decomp] at dvd
    have d : m+1∣(m-1)*(m+1) := dvd_mul_left _ _
    have one := (Nat.dvd_add_right d).mp dvd
    have := Nat.le_of_dvd (by decide : 0<1) one
    omega
  let T := (nsmulAddMonoidHom m : G→+G).ker
  have tc : Nat.card T=m := by
    rw [show Nat.card T = (Nat.card G).gcd m from IsAddCyclic.card_nsmulAddMonoidHom_ker G m,
      Nat.card_eq_fintype_card,order]
    simp
  have sub : H ≤ T := by
    intro z hz
    change m • z=0
    have vanish := card_nsmul_eq_zero' (x := (⟨z,hz⟩ : H))
    rw [hc] at vanish
    exact congrArg ((↑) : H→G) vanish
  have same : H=T := AddSubgroup.eq_of_le_of_card_ge sub (by omega)
  rw [←eq,same]

/-- Two m-point shapes that meet after every relative shift use disjoint
nonzero self-differences, since their m² pair differences cover the group. -/
private theorem excluded {m : ℕ} (order : Fintype.card G=m*m)
    (A B : Finset G) (a : A.card=m) (b : B.card=m)
    (full : ¬∃z,Disjoint A (shift B z)) :
    Disjoint ((diff A A).erase 0) ((diff B B).erase 0) := by
  classical
  have cover : diff A B=univ := by
    apply eq_univ_of_forall
    intro z
    by_contra out
    apply full
    refine ⟨z,disjoint_left.mpr ?_⟩
    intro x hx hit
    obtain ⟨y,hy,e⟩:=mem_map.mp hit
    change y+z=x at e
    apply out
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,by change x-y=z; rw [←e];abel⟩
  have inj : Set.InjOn (fun p : G×G => p.1-p.2) (↑(A×ˢB) : Set (G×G)) := by
    apply card_image_iff.mp
    change (diff A B).card=(A×ˢB).card
    simp [cover,order,a,b]
  apply disjoint_left.mpr
  intro d da db
  have ha:=mem_erase.mp da
  have hb:=mem_erase.mp db
  obtain ⟨⟨x,y⟩,xy,ex⟩ := mem_image.mp ha.2
  obtain ⟨⟨u,v⟩,uv,eu⟩ := mem_image.mp hb.2
  change x-y=d at ex
  change u-v=d at eu
  have same : (x,u)=(y,v) := @inj (x,u) (mem_product.mpr ⟨(mem_product.mp xy).1,(mem_product.mp uv).1⟩)
    (y,v) (mem_product.mpr ⟨(mem_product.mp xy).2,(mem_product.mp uv).2⟩)
    (by change x-u=y-v; calc
       x-u = (x-y)-(u-v)+(y-v) := by abel
       _ = y-v := by rw [ex,eu];abel)
  have e : x=y := congrArg Prod.fst same
  exact ha.1 (by rw [←ex,e,sub_self])

/-- Among m shapes of size m in a cyclic group of order m², some two have
disjoint translates whenever m ≥ 3. -/
theorem two {I : Type*} [DecidableEq I] (m : ℕ) (hm : 3 ≤ m) (order : Fintype.card G=m*m)
    (A : I→Finset G) (C : Finset I) (width : C.card=m) (cards : ∀i∈C,(A i).card=m) :
    ∃i∈C,∃j∈C,i≠j ∧ ∃z : G,Disjoint (A i) (shift (A j) z) := by
  classical
  by_contra no
  let D := fun i => (diff (A i) (A i)).erase 0
  have ds : (C:Set I).PairwiseDisjoint D := by
    intro i hi j hj ne
    exact excluded order _ _ (cards i hi) (cards j hj) (fun x => no ⟨i,hi,j,hj,ne,x⟩)
  have nz (i) (hi:i∈C) : (0:G)∈diff (A i) (A i) :=
    diag _ (card_pos.mp (by rw [cards i hi];omega))
  have minSize (i) (hi:i∈C) : m-1≤(D i).card := by
    have l := min_diff (A i) (card_pos.mp (by rw [cards i hi];omega))
    rw [cards i hi] at l
    simp only [D,card_erase_of_mem (nz i hi)]
    omega
  have bound : (∑i∈C,(D i).card) < m*m := by
    rw [←card_biUnion ds,←order,←card_univ]
    apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    refine ⟨subset_univ _,?_⟩
    intro e
    have present : (0:G)∈C.biUnion D := e ▸ mem_univ _
    obtain ⟨i,_,h⟩ := mem_biUnion.mp present
    exact (mem_erase.mp h).1 rfl
  by_cases existsSmall : ∃j∈C,(diff (A j) (A j)).card ≤ m+1
  · obtain ⟨j,jmem,sj⟩:=existsSmall
    have big (i) (hi:i∈C.erase j) : m+1≤(D i).card := by
      obtain ⟨ne,imem⟩:=mem_erase.mp hi
      have tooLarge : ¬(diff (A i) (A i)).card ≤ m+1 := by
        intro si
        have eq : diff (A i) (A i)=diff (A j) (A j) := by
          exact coe_injective ((small m hm order _ (cards i imem) si).trans (small m hm order _ (cards j jmem) sj).symm)
        have self : Disjoint (D j) (D j) := by
          have h : Disjoint (D i) (D j) := ds imem jmem ne
          simpa only [D,eq] using h
        have ez : D j=∅ := disjoint_self.mp self
        have mm:=minSize j jmem
        rw [ez,card_empty] at mm
        omega
      simp only [D,card_erase_of_mem (nz i imem)]
      omega
    have est := sum_le_sum big
    simp only [sum_const,card_erase_of_mem jmem,width,smul_eq_mul] at est
    have split := sum_erase_add C (fun i=>(D i).card) jmem
    have mj:=minSize j jmem
    have add:=Nat.sub_add_cancel (show 1 ≤ m by omega)
    nlinarith only [hm,add,congrArg (fun a : ℕ => a*m) add,est,split,bound,mj]
  · have big (i) (hi:i∈C) : m+1≤(D i).card := by
      have more : ¬(diff (A i) (A i)).card ≤ m+1 := fun t=>existsSmall ⟨i,hi,t⟩
      simp only [D,card_erase_of_mem (nz i hi)]
      omega
    have est:=sum_le_sum big
    simp only [sum_const,width,smul_eq_mul] at est
    nlinarith

theorem seven (A : Fin 49 → Finset (Fin 49)) (C : Finset (Fin 49)) (width : C.card=7)
    (cards : ∀ i∈C,(A i).card=7) :
    ∃i∈C,∃j∈C,i≠j ∧ ∃z : Fin 49,Disjoint (A i) ((A j).map (Equiv.addRight z).toEmbedding) := by
  letI : IsAddCyclic (Fin 49) := inferInstanceAs (IsAddCyclic (ZMod 49))
  exact two 7 (by decide) (by simp) A C width cards

end ToroidalSquareColumnStart

namespace ToroidalSide49Vertical

/-- Initial columns and the largest allowed size in the remaining descending list. -/
def recipes : List (List ℕ × ℕ) := [
  ([2], 47),
  ([3], 46),
  ([4], 12),
  ([13], 36),
  ([14], 35),
  ([12], 37),
  ([15], 34),
  ([16], 33),
  ([17], 32),
  ([18], 31),
  ([19], 30),
  ([20], 29),
  ([21], 28),
  ([9], 10),
  ([22], 27),
  ([23], 26),
  ([24], 25),
  ([25], 24),
  ([11], 9),
  ([26], 23),
  ([27], 22),
  ([5], 9),
  ([28], 21),
  ([29], 20),
  ([10], 9),
  ([30], 19),
  ([31], 18),
  ([33], 16),
  ([32], 17),
  ([34], 15),
  ([35], 14),
  ([6], 8),
  ([37], 12),
  ([36], 13),
  ([39], 10),
  ([38], 11),
  ([41], 8),
  ([40], 9),
  ([43], 6),
  ([42], 7),
  ([45], 4),
  ([44], 5),
  ([49], 0),
  ([11,11], 11),
  ([10,11], 9),
  ([10,10], 8),
  ([5,7], 11),
  ([5,8], 11),
  ([6,6], 11),
  ([8,11], 11),
  ([9,10], 11),
  ([46], 3),
  ([47], 2)]

end ToroidalSide49Vertical

namespace ToroidalSide49Vertical
private def Works (c : List ℕ) :=
  ∃p : List ℕ, ∃b : ℕ, (p,b)∈recipes ∧ ∃tail : List ℕ,
    (p++tail).Perm c ∧ tail.Pairwise (·≥·) ∧ ∀a∈tail,2 ≤ a ∧ a ≤ b

private theorem startWith (c p t : List ℕ) (b : ℕ) (rule : (p,b)∈recipes)
    (perm : (p++t).Perm c) (allow : ∀a∈t,2 ≤ a ∧ a ≤ b) : Works c := by
  let v := t.mergeSort (fun a b=>decide (a ≥ b))
  have vp : v.Perm t := List.mergeSort_perm _ _
  exact ⟨p,b,rule,v,(vp.append_left p).trans perm,List.pairwise_mergeSort' (·≥·) t,
    fun a ha=>allow _ (vp.mem_iff.mp ha)⟩

private theorem le_mass {a : ℕ} {s : List ℕ} (ha : a∈s) : a ≤ s.sum := by
  have eq := (List.perm_cons_erase ha).sum_eq
  simp only [List.sum_cons] at eq
  omega

/-- Sorted lists with entries between lo and eleven and a given total.
The final entry is forced by the remaining mass. -/
private def bounded : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,n => if n=0 then [[]] else []
  | l+1,lo,n => if n=0 then [[]] else
    ((List.range (min 11 n+1)).filter (fun a=>decide (lo ≤ a))).flatMap fun a =>
      (bounded l a (n-a)).map (a::·)

private theorem bounded_mem (s : List ℕ) (l lo : ℕ) (len : s.length ≤ l)
    (sorted : s.Pairwise (·≤·)) (parts : ∀a∈s,lo ≤ a ∧ a ≤ 11) (pos : 0 < lo) :
    s∈bounded l lo s.sum := by
  induction l generalizing s lo with
  | zero => have es : s=[] := List.length_eq_zero_iff.mp (by omega); subst s; simp [bounded]
  | succ l ih =>
    cases s with
    | nil => simp [bounded]
    | cons a s =>
      obtain ⟨low,high⟩:=parts _ (List.mem_cons_self ..)
      obtain ⟨first,rest⟩:=List.pairwise_cons.mp sorted
      have total : 0 < a+s.sum := by omega
      rw [bounded]
      split
      · rename_i zero
        simp only [List.sum_cons] at zero
        omega
      · simp only [List.mem_flatMap,List.mem_map,List.sum_cons]
        refine ⟨a,?_,s,?_,rfl⟩
        · simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
          exact ⟨by omega,low⟩
        · rw [Nat.add_sub_cancel_left]
          exact ih s a (by simpa using len) rest
            (fun x hx=>⟨first x hx,(parts x (List.mem_cons_of_mem _ hx)).2⟩) (by omega)

private def accepts (c : List ℕ) (q : List ℕ × ℕ) :=
  let tail := q.1.foldl List.erase c
  decide ((q.1++tail).Perm c) && tail.all (fun a=>decide (2 ≤ a ∧ a ≤ q.2))
private def tableOK (c : List ℕ) := decide (c=List.replicate 7 7) || recipes.any (accepts c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : (bounded 12 4 49).all tableOK=true := by decide +kernel

private theorem singletonRule (a : Fin 50) (wide : a.val=2 ∨ a.val=3 ∨
    (12 ≤ a.val ∧ a.val≠48)) : ([a.val],49-a.val)∈recipes := by
  revert wide
  fin_cases a <;> decide

/-- Pick one of 53 verified initial column orders and sort the remaining
columns by decreasing size. Seven columns of size seven use a geometric start. -/
theorem select (c : List ℕ) (mass : c.sum=49) (two : ∀a∈c,2 ≤ a)
    (ne : ¬ c.Perm (List.replicate 7 7)) :
    ∃p : List ℕ, ∃b : ℕ, (p,b)∈recipes ∧ ∃tail : List ℕ,
      (p++tail).Perm c ∧ tail.Pairwise (·≥·) ∧ (∀a∈tail,2 ≤ a ∧ a ≤ b) := by
  by_cases broad : ∃a∈c,a=2 ∨ a=3 ∨ 12 ≤ a
  · obtain ⟨a,ha,h⟩:=broad
    have perm:=(List.perm_cons_erase ha).symm
    have eq := perm.sum_eq.trans mass
    simp only [List.sum_cons] at eq
    have not48 : a≠48 := by
      intro ha48
      have one : (c.erase a).sum=1 := by omega
      cases ht:c.erase a with
      | nil => simp [ht] at one
      | cons k ks =>
        have hk : k∈c.erase a := ht ▸ List.mem_cons_self ..
        have low:=two _ (List.mem_of_mem_erase hk)
        rw [ht,List.sum_cons] at one
        omega
    apply startWith c [a] (c.erase a) (49-a) (singletonRule ⟨a,by omega⟩ (by rcases h with h|h|h; exact .inl h;exact .inr (.inl h);exact .inr (.inr ⟨h,not48⟩))) perm
    intro x hx
    have:=le_mass hx
    exact ⟨two _ (List.mem_of_mem_erase hx),by omega⟩
  · let s:=c.mergeSort (fun a b=>decide (a ≤ b))
    have perm : s.Perm c:=List.mergeSort_perm _ _
    have sort : s.Pairwise (·≤·):=List.pairwise_mergeSort' (·≤·) c
    have sm:=perm.sum_eq.trans mass
    have parts (a) (ha:a∈s) : 4 ≤ a ∧ a ≤ 11 := by
      have hc:=perm.mem_iff.mp ha
      have low:=two a hc
      have no : ¬(a=2∨a=3∨12 ≤ a) := fun h=>broad ⟨a,hc,h⟩
      omega
    have count (t : List ℕ) (h : ∀a∈t,4 ≤ a) : 4*t.length ≤ t.sum := by
      induction t with
      | nil => simp
      | cons a t ih =>
        have head:=h a (List.mem_cons_self ..)
        have tail:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
        simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
        omega
    have l:=count s (fun a ha=>(parts _ ha).1)
    have member:=bounded_mem s 12 4 (by omega) sort parts (by decide)
    rw [sm] at member
    have good:=List.all_eq_true.mp checked s member
    rcases Bool.or_eq_true_iff.mp good with x|x
    · have e : s=List.replicate 7 7 := of_decide_eq_true x
      exact (ne (e ▸ perm.symm)).elim
    · obtain ⟨⟨p,b⟩,rule,ok⟩:=List.any_eq_true.mp x
      obtain ⟨hp,hl⟩:=Bool.and_eq_true_iff.mp ok
      exact startWith _ p _ b rule ((of_decide_eq_true hp).trans perm)
        (fun a ha=>of_decide_eq_true (List.all_eq_true.mp hl a ha))
end ToroidalSide49Vertical

namespace ToroidalSide49Histogram
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (49*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

/-- The eight horizontal templates accept exactly these cap-three histograms. -/
def terminal (u : State) : Bool :=
  decide (u.getD 3 0 ≤ 7 ∧ u.getD 2 0+2*u.getD 3 0 ≤ 17)

def Wins : List ℕ→State→Prop
  | [],u => terminal u=true
  | a::rest,u => ∃w : List ℤ, ∀h : State, h.length=4 → h.sum=a →
      (∀j<4,h.getD j 0 ≤ u.getD j 0) → score 3 a u h w ≤ 0 →
        h.getD 3 0=0 ∧ Wins rest (next 3 u h)

theorem tab_at (d : ℕ) (f : ℕ → ℕ) {k : ℕ} (h : k < d+1) :
    (tab d f).getD k 0=f k := by
  rw [List.getD_eq_getElem _ _ (by simpa [tab] using h)]
  simp [tab]

theorem tab_total (d : ℕ) (f : ℕ → ℕ) : (tab d f).sum=∑ k∈range (d+1), f k := by
  have eq : (List.range (d+1)).toFinset=range (d+1) := by ext k; simp
  simpa only [tab,eq] using (List.sum_toFinset f (List.nodup_range (n:=d+1))).symm

end ToroidalSide49Histogram

namespace ToroidalSide49Histogram
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 49

def hist (d : ℕ) (r : K → ℕ) := tab d (fun j => (level r j).card)
def hitvec (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) := tab d (fun j => hits (level r j) A z)

theorem hist_at (d : ℕ) (r : K → ℕ) {k : ℕ} (klt : k < d+1) :
    (hist d r).getD k 0=(level r k).card := tab_at d _ klt

theorem hit_at (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) {k : ℕ} (klt : k < d+1) :
    (hitvec d r A z).getD k 0=hits (level r k) A z := tab_at d _ klt

/-- Some offset attains a nonpositive value of every centered linear score. -/
theorem choose_offset (d : ℕ) (r : K → ℕ) (A : Finset K) (w : List ℤ) :
    ∃ z : K, score d A.card (hist d r) (hitvec d r A z) w ≤ 0 := by
  classical
  have centered : (∑ z : K, score d A.card (hist d r) (hitvec d r A z) w)=0 := by
    unfold score
    rw [sum_comm]
    apply sum_eq_zero
    intro k hk
    have klt := mem_range.mp hk
    simp_rw [hist_at d r klt,hit_at d r A _ klt]
    have m : (∑ z : K, (hits (level r k) A z : ℤ)) =
        ((level r k).card : ℤ)*A.card := by exact_mod_cast sum_hits (level r k) A
    rw [←mul_sum,sum_sub_distrib,←mul_sum,m]
    simp [K,mul_comm]
  by_contra! pos
  have strict := sum_pos (s:=(univ : Finset K)) (fun z _ => pos z) univ_nonempty
  rw [centered] at strict
  exact lt_irrefl _ strict

theorem physical_hits (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K)
    (cap : ∀ y, r y ≤ d) : (hitvec d r A z).length=d+1 ∧ (hitvec d r A z).sum=A.card ∧
        ∀ j < d+1, (hitvec d r A z).getD j 0≤(hist d r).getD j 0 := by
  refine ⟨by simp [hitvec,tab],?_,?_⟩
  · rw [hitvec,tab_total]
    exact hits_total r (range (d+1)) A z (fun y => mem_range.mpr (Nat.lt_succ_of_le (cap y)))
  · intro j hj
    rw [hit_at d r A z hj,hist_at d r hj]
    exact card_filter_le _ _

theorem zero_after (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) :
    (level (added r A z) 0).card = (hist d r).getD 0 0-(hitvec d r A z).getD 0 0 := by
  rw [hist_at d r (Nat.zero_lt_succ _),hit_at d r A z (Nat.zero_lt_succ _)]
  have t := zero_transition r A z
  omega

theorem hist_after (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) :
    hist d (added r A z)=next d (hist d r) (hitvec d r A z) := by
  unfold hist next tab
  apply List.map_congr_left
  intro k hk
  have lt := List.mem_range.mp hk
  change (level (added r A z) k).card=(hist d r).getD k 0-(hitvec d r A z).getD k 0+
    (if k=0 then 0 else (hitvec d r A z).getD (k-1) 0)
  cases k with
  | zero => simpa using zero_after d r A z
  | succ j =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    rw [hist_at d r lt,hit_at d r A z lt,hit_at d r A z (show j < d+1 by omega)]
    have ht := succ_transition r A z j
    have hb : hits (level r (j+1)) A z ≤ (level r (j+1)).card := card_filter_le _ _
    omega

theorem cap_after (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) (cap : ∀y,r y ≤ d)
    (noTop : (hitvec d r A z).getD d 0=0) : ∀y, added r A z y ≤ d := by
  rw [hit_at d r A z (Nat.lt_succ_self d)] at noTop
  have vac : (level r d).filter (fun y => y-z∈A)=∅ := card_eq_zero.mp noTop
  intro y
  have hy := cap y
  by_cases hit : y-z∈A
  · have ne : r y≠d := by
      intro eq
      have mem : y∈(level r d).filter (fun x => x-z∈A) := mem_filter.mpr ⟨by simp [level,eq],hit⟩
      simp [vac] at mem
    simp [added,hit]
    omega
  · simpa [added,hit] using hy

end ToroidalSide49Histogram

namespace ToroidalSide49Histogram
open Finset ToroidalSmallColumns ToroidalSide35Empty ToroidalSide40Reshift ToroidalSide40Incidence

/-- Add the rows contributed by the remaining physical columns to a starting load. -/
def finish (R : K → Finset K) (r : K → ℕ) (cols : List K) (v : K → K) (y : K) : ℕ :=
  r y + (row R cols.toFinset v y).card

theorem finish_cons (R : K → Finset K) (r : K → ℕ) (i : K) (z : K) (tail : List K)
    (fresh : i∉tail) (v : K → K) :
    finish R r (i::tail) (Function.update v i z) = finish R (added r (R i) z) tail v := by
  funext y
  have ne : i∉tail.toFinset := by simpa using fresh
  have unchanged : row R tail.toFinset (Function.update v i z) y = row R tail.toFinset v y := by
    apply filter_congr
    intro j hj
    have ji : j≠i := fun e => ne (e ▸ hj)
    simp [Function.update_of_ne ji]
  unfold finish
  rw [List.toFinset_cons]
  change r y + ((insert i tail.toFinset).filter (fun j => y-(Function.update v i z) j∈R j)).card = _
  rw [filter_insert]
  by_cases hit : y-z∈R i
  · simp only [Function.update_self,hit,if_true]
    change r y + (insert i (row R tail.toFinset (Function.update v i z) y)).card = _
    have off : i∉row R tail.toFinset v y := fun hi => ne (mem_filter.mp hi).1
    rw [unchanged,card_insert_of_notMem off]
    simp [added,hit,Nat.add_assoc,Nat.add_comm]
  · simp only [Function.update_self,hit,if_false]
    change r y + (row R tail.toFinset (Function.update v i z) y).card = _
    rw [unchanged]
    simp [added,hit]

def Reached (r : K→ℕ) : Prop := (∀y,r y ≤ 3) ∧ terminal (hist 3 r)=true

theorem follow (R : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (r : K→ℕ) (cap : ∀y,r y ≤ 3)
    (win : Wins (cols.map (fun i=>(R i).card)) (hist 3 r)) :
    ∃v : K→K, Reached (finish R r cols v) := by
  induction cols generalizing r with
  | nil =>
    have final : finish R r [] (fun _=>0)=r := by funext y; simp [finish,row]
    refine ⟨fun _=>0,?_⟩
    rw [final]
    exact ⟨cap,win⟩
  | cons i tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨w,step⟩ := win
    obtain ⟨z,hz⟩ := choose_offset 3 r (R i) w
    obtain ⟨len,total,box⟩ := physical_hits 3 r (R i) z cap
    obtain ⟨noTop,cont⟩ := step _ len total box hz
    rw [←hist_after 3 r (R i) z] at cont
    obtain ⟨v,h⟩ := ih rest _ (cap_after 3 r (R i) z cap noTop) cont
    exact ⟨Function.update v i z,by rw [finish_cons R r i z tail fresh v]; exact h⟩

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 49 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [49,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 3 (fun _=>0)=[49,0,0,0] := hist_initial 3
  rw [←initial] at win
  obtain ⟨v,good⟩ := follow A cols nd _ (fun _=>Nat.zero_le _) win
  have same : finish A (fun _ => 0) cols v = load A v := by
    funext y
    have eq : row A cols.toFinset v y=row A univ v y := by
      ext i
      simp only [row,mem_filter,mem_univ,true_and,List.mem_toFinset]
      exact ⟨And.right,fun h=>⟨cover i ⟨y-v i,h⟩,h⟩⟩
    simp [finish,eq,load]
  exact ⟨v,same ▸ good⟩

theorem play_order (A : K→Finset K) (support : Finset K)
    (cover : ∀i,(A i).Nonempty → i∈support) (sizes : List ℕ)
    (order : sizes.Perm (support.toList.map (fun i=>(A i).card)))
    (win : Wins sizes [49,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=>vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=>perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide49Histogram

namespace ToroidalSide49Histogram
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence

private theorem pair_start (B D : Finset K) (z : K) (bs : B.card=7) (ds : D.card=7)
    (apart : Disjoint B (D.map (Equiv.addRight z).toEmbedding)) :
    let r := added (added (fun _=>0) B 0) D z
    (∀y,r y ≤ 3) ∧ hist 3 r=[35,14,0,0] := by
  let E := D.map (Equiv.addRight z).toEmbedding
  let U := B∪E
  have sz : U.card=14 := by
    change (B∪E).card=14
    rw [card_union_of_disjoint apart]
    simp [E,bs,ds]
  have eqE (y : K) : y-z∈D ↔ y∈E := by
    constructor
    · intro h
      exact mem_map.mpr ⟨y-z,h,by simp⟩
    · intro h
      obtain ⟨x,hx,eq⟩ := mem_map.mp h
      change x+z=y at eq
      simpa [←eq] using hx
  let q : K→ℕ := fun y=>if y∈U then 1 else 0
  have same : added (added (fun _=>0) B 0) D z=q := by
    funext y
    by_cases hb : y∈B
    · have he : y∉E := fun h=>disjoint_left.mp apart hb h
      simp [added,eqE,q,U,hb,he]
    · by_cases he : y∈E <;> simp [added,eqE,q,U,hb,he]
  dsimp only
  rw [same]
  have z0 : level q 0=Uᶜ := by ext y; by_cases h : y∈U <;> simp [level,q,h]
  have z1 : level q 1=U := by ext y; by_cases h : y∈U <;> simp [level,q,h]
  have z2 : level q 2=∅ := by ext y; by_cases h : y∈U <;> simp [level,q,h]
  have z3 : level q 3=∅ := by ext y; by_cases h : y∈U <;> simp [level,q,h]
  constructor
  · intro y; by_cases h : y∈U <;> simp [q,h]
  · change [(level q 0).card,(level q 1).card,(level q 2).card,(level q 3).card]=_
    rw [z0,z1,z2,z3,card_compl,sz]
    decide

theorem play_sevens (A : K→Finset K) (C : Finset K) (width : C.card=7)
    (cover : ∀i,(A i).Nonempty→i∈C) (cards : ∀i∈C,(A i).card=7)
    (win : Wins [7,7,7,7,7] [35,14,0,0]) : ∃v : K→K, Reached (load A v) := by
  classical
  obtain ⟨i,hi,j,hj,ij,z,apart⟩ := ToroidalSquareColumnStart.seven A C width cards
  let F := (C.erase i).erase j
  let tail := F.toList
  have ji : j≠i := Ne.symm ij
  have jmem : j∈C.erase i := mem_erase.mpr ⟨ji,hj⟩
  have fc : F.card=5 := by
    dsimp [F]
    rw [card_erase_of_mem jmem,card_erase_of_mem hi,width]
  have nJ : j∉tail := by simp [tail,F]
  have nI : i∉tail := by simp [tail,F]
  have fresh : i∉j::tail := by simp [ij,nI]
  let r := added (added (fun _=>0) (A i) 0) (A j) z
  obtain ⟨cap,bins⟩ := pair_start (A i) (A j) z (cards i hi) (cards j hj) apart
  have sizes : tail.map (fun i=>(A i).card)=List.replicate 5 7 := by
    calc
      _ = tail.map (fun _=>7) := by
        apply List.map_congr_left
        intro k hk
        exact cards k (mem_of_mem_erase (mem_of_mem_erase (mem_toList.mp hk)))
      _ = _ := by simp [tail,fc]
  have ready : Wins (tail.map (fun i=>(A i).card)) (hist 3 r) := by
    rw [sizes,show hist 3 r=[35,14,0,0] from bins]
    exact win
  obtain ⟨v,good⟩ := follow A tail F.nodup_toList r cap ready
  let full := Function.update (Function.update v j z) i 0
  have joined : Reached (finish A (fun _=>0) (i::j::tail) full) := by
    dsimp [full]
    rw [finish_cons A (fun _=>0) i 0 (j::tail) fresh,finish_cons A _ j z tail nJ]
    exact good
  have all (k : K) (h : (A k).Nonempty) : k∈i::j::tail := by
    by_cases ki : k=i
    · simp [ki]
    by_cases kj : k=j
    · simp [kj]
    have hk : k∈F := mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,cover k h⟩⟩
    simp [tail,hk]
  have finishEq : finish A (fun _=>0) (i::j::tail) full=load A full := by
    funext y
    have e : row A (i::j::tail).toFinset full y=row A univ full y := by
      ext k
      simp only [row,mem_filter,mem_univ,true_and,List.mem_toFinset]
      exact ⟨And.right,fun h=>⟨all k ⟨_,h⟩,h⟩⟩
    simp only [finish,Nat.zero_add,load,e]
  exact ⟨full,finishEq ▸ joined⟩

end ToroidalSide49Histogram

namespace ToroidalSide49Histogram

def weight : ℕ → List ℤ
  | 0 => [0,1,1,1]
  | 1 => [0,1,2,3]
  | 2 => [0,0,0,1]
  | 3 => [0,1,2,4]
  | 4 => [0,0,1,2]
  | 5 => [0,1,1,7]
  | 6 => [0,1,3,3]
  | 7 => [0,1,1,5]
  | 8 => [0,1,1,12]
  | 9 => [0,1,1,4]
  | 10 => [0,1,2,5]
  | 11 => [0,1,2,7]
  | 12 => [0,0,1,1]
  | 13 => [0,1,1,3]
  | 14 => [0,1,3,7]
  | 15 => [0,1,1,2]
  | 16 => [0,1,2,12]
  | 17 => [0,2,3,12]
  | 18 => [0,2,3,3]
  | 19 => [0,1,3,5]
  | 20 => [0,2,2,12]
  | 21 => [0,2,2,20]
  | 22 => [0,2,3,20]
  | 23 => [0,1,3,4]
  | 24 => [0,1,3,12]
  | 25 => [0,3,3,48]
  | _ => []

def caps : ℕ→ℕ
  | 0 => 0x41041000000000000000000000000000000000000000041041041000000000000000000000000000000000000041041041041000000000000000000000000000000000041041041041041000000000000000000000000000000041041041041041041000000000000000000000000000041041041041041041041000000000000000000000000041041041041041041041041000000000000000000000041041041041041041041041041
  | 2 => 0x30c30000000000000000000000000000000000000000030c30c30000000000000000000000000000000000000030c30c30c30000000000000000000000000000000000030c30c30c30c30000000000000000000000000000000030c30c30c30c30c30000000000000000000000000000030c30c30c30c30c30c30000000000000000000000000030c30c30c30c30c30c30c30000000000000000000000030c30c30c30c30c30c30c30c3
  | 3 => 0x104000000000000000000000000000000000000000000104104000000000000000000000000000000000000000104104104000000000000000000000000000000000000104104104104000000000000000000000000000000000104104104104104000000000000000000000000000004104104104104104104000000000000000000000000004104104104104104104104000000000000000000000000104104104104104104104104
  | 4 => 0x4145000000000000000000000000000000000000000004145145000000000000000000000000000000000000005145145145000000000000000000000000000000000145145145145145000000000000000000000000000000145145145145145145000000000000000000000000000145145145145145145145000000000000000000000000145145145145145145145145
  | 5 => 0x5000000000000000000000000000000000000000000005146000000000000000000000000000000000000000005146186000000000000000000000000000000000000005146186186000000000000000000000000000000000006186186186186000000000000000000000000000000146186186186186186000000000000000000000000000146186186186186186186000000000000000000000000186186186186186186186186
  | 6 => 0x1860000000000000000000000000000000000000000001861c70000000000000000000000000000000000000001861c71c70000000000000000000000000000000000061861c71c71c70000000000000000000000000000000061c71c71c71c71c70000000000000000000000000000071c71c71c71c71c71c70000000000000000000000000071c71c71c71c71c71c71c7
  | 7 => 0x50000000000000000000000000000000000000000000051880000000000000000000000000000000000000000051c82080000000000000000000000000000000000001c71c82082080000000000000000000000000000000001c8208208208208000000000000000000000000000004208208208208208208000000000000000000000000000208208208208208208208
  | 8 => 0x5000000000000000000000000000000000000000000188249000000000000000000000000000000000000006208249249000000000000000000000000000000000008208249249249000000000000000000000000000000209249249249249249000000000000000000000000000249249249249249249249
  | 9 => 0x624a00000000000000000000000000000000000000018924a28a00000000000000000000000000000000000524924a28a28a00000000000000000000000000000000928a28a28a28a28a00000000000000000000000000000a28a28a28a28a28a28a
  | 10 => 0x410a00000000000000000000000000000000000000010420a28b00000000000000000000000000000000000014828a2cb2cb00000000000000000000000000000000428a2cb2cb2cb2cb0000000000000000000000000000032cb2cb2cb2cb2cb2cb
  | 11 => 0x400000000000000000000000000000000000000000618828a0000000000000000000000000000000000000061ca2cc30c00000000000000000000000000000000010a28c30c30c30c00000000000000000000000000000000c30c30c30c30c30c
  | 12 => 0x18618800000000000000000000000000000000000000018630c34d00000000000000000000000000000000000524a34d34d34d00000000000000000000000000000020834d34d34d34d34d
  | 13 => 0x1861c70000000000000000000000000000000000000001c720b34d0000000000000000000000000000000000041ca38e38e38e00000000000000000000000000000000930c38e38e38e38e
  | 14 => 0x1870000000000000000000000000000000000000000071c830c00000000000000000000000000000000000018724f3cf3cf00000000000000000000000000000000024b30f3cf3cf3cf
  | 15 => 0x70000000000000000000000000000000000000000001c824b0000000000000000000000000000000000000071cf3cf3cf00000000000000000000000000000000000a30f410410410
  | 16 => 0x60000000000000000000000000000000000000000001872080000000000000000000000000000000000000051c838e38e00000000000000000000000000000000000030e451451451
  | 17 => 0x500000000000000000000000000000000000000000014624900000000000000000000000000000000000000014724d34d0000000000000000000000000000000000001cb492492492
  | 18 => 0x618600000000000000000000000000000000000000000620a30c00000000000000000000000000000000000000a3134d34d3
  | 19 => 0x1c70000000000000000000000000000000000000000061ca30c0000000000000000000000000000000000000083134d3514
  | 20 => 0x1c70000000000000000000000000000000000000000051ca2cb000000000000000000000000000000000000000292492555
  | 21 => 0x18700000000000000000000000000000000000000000018728a00000000000000000000000000000000000000024f451596
  | 22 => 0x600000000000000000000000000000000000000000000728a00000000000000000000000000000000000000000a4105d7
  | 23 => 0x62090000000000000000000000000000000000000000073cf618
  | 24 => 0x618800000000000000000000000000000000000000000438e5d9
  | 25 => 0x1c800000000000000000000000000000000000000000020d59a
  | 26 => 0x14700000000000000000000000000000000000000000020c55b
  | 27 => 0x10700000000000000000000000000000000000000000010c51c
  | 28 => 0x700000000000000000000000000000000000000000000a4dd
  | 29 => 0x600000000000000000000000000000000000000000000a49e
  | 30 => 0x500000000000000000000000000000000000000000000531f
  | 31 => 0x2a0
  | 32 => 0x261
  | 33 => 0x222
  | 34 => 0x1e3
  | 35 => 0x24
  | 36 => 0x25
  | 37 => 0x26
  | 38 => 0xa
  | 39 => 0xa
  | 40 => 0xb
  | 41 => 0x7
  | 42 => 0x6
  | 43 => 0x9
  | 44 => 0xa
  | 45 => 0xd
  | 46 => 0x2f
  | 47 => 0x30
  | _ => 0

def actions : ℕ→ℕ→ℕ
  | 2,a => match a with
    | 2 => 0x4210000000000000000000000000000000000108421000000000000000000000000000000004210842100000000000000000000000000000108421084210000000000000000000000000004210842108421000000000000000000000000108421084210842100000000000000000000004210842108421084210000000000000000000000000000000000000000
    | _ => 0
  | 3,a => match a with
    | 3 => 0xc10000000000000000000000000000000000008421000000000000000000000000000000000210842100000000000000000000000000000008421084210000000000000000000000000000210842108421000000000000000000000000f0842108421084210000000000000000000003c210842108421084210000000000000000000000000000000000000000
    | _ => 0
  | 4,a => match a with
    | 2 => 0x421000000000000000000000000000000000010842100000000000000000000000000000000421084210000000000000000000000000000210842108421000000000000000000000000008421084210842100000000000000000000000210842108421084210000000000000000000000000000000000000000
    | 4 => 0x42000000000000000000000000000000000002084200000000000000000000000000000002484108420000000000000000000000000001a31084210842000000000000000000000000068c42108421084200000000000000000000001a31084210842108420000000000000000000000000000000000000000
    | _ => 0
  | 5,a => match a with
    | 3 => 0x10000000000000000000000000000000000000421000000000000000000000000000000000010842100000000000000000000000000000000421084210000000000000000000000000000010842108421000000000000000000000000078421084210842100000000000000000000001e10842108421084210000000000000000000000000000000000000000
    | 5 => 0x2000000000000000000000000000000000000084200000000000000000000000000000000004108420000000000000000000000000000093908210842000000000000000000000000002522108421084200000000000000000000000094884210842108420000000000000000000000000000000000000000
    | _ => 0
  | 6,a => match a with
    | 2 => 0x21000000000000000000000000000000000000842100000000000000000000000000000000021084210000000000000000000000000000010842108421000000000000000000000000000421084210842100000000000000000000000010842108421084210000000000000000000000000000000000000000
    | 3 => 0x210000000000000000000000000000000000008421000000000000000000000000000000000210842100000000000000000000000000000f0842108421000000000000000000000000000421084210842100000000000000000000000010842108421084210000000000000000000000000000000000000000
    | 4 => 0x1220000000000000000000000000000000000018842000000000000000000000000000000000631084200000000000000000000000000000d18842108420000000000000000000000000034621084210842000000000000000000000000d1884210842108420000000000000000000000000000000000000000
    | 6 => 0x42000000000000000000000000000000000001084200000000000000000000000000000000082108420000000000000000000000000000e72104210842000000000000000000000000939c4210842108420000000000000000000000000000000000000000
    | _ => 0
  | 7,a => match a with
    | 3 => 0x10000000000000000000000000000000000000421000000000000000000000000000000000010842100000000000000000000000000000008421084210000000000000000000000000000210842108421000000000000000000000000f0842108421084210000000000000000000000000000000000000000
    | 4 => 0x30000000000000000000000000000000000000c42000000000000000000000000000000000031084200000000000000000000000000000068c42108420000000000000000000000000000631084210842000000000000000000000000018c4210842108420000000000000000000000000000000000000000
    | 5 => 0x4200000000000000000000000000000000000108420000000000000000000000000000004a48210842000000000000000000000000000129108421084200000000000000000000000004a44210842108420000000000000000000000000000000000000000
    | 7 => 0x200000000000000000000000000000000000008420000000000000000000000000000000000210842000000000000000000000000000014a104210842000000000000000000000000039ca420842108420000000000000000000000000000000000000000
    | _ => 0
  | 8,a => match a with
    | 2 => 0x100000000000000000000000000000000000084210000000000000000000000000000000042108421000000000000000000000000000001084210842100000000000000000000000000842108421084210000000000000000000000000000000000000000
    | 3 => 0x100000000000000000000000000000000000084210000000000000000000000000000000042108421000000000000000000000000000001084210842100000000000000000000000000842108421084210000000000000000000000000000000000000000
    | 4 => 0x30000000000000000000000000000000000018c4200000000000000000000000000000000c631084200000000000000000000000000000318c4210842000000000000000000000000068c6310842108420000000000000000000000000000000000000000
    | 5 => 0x388420000000000000000000000000000000252210842000000000000000000000000000009608421084200000000000000000000000008a48210842108420000000000000000000000000000000000000000
    | 6 => 0x8420000000000000000000000000000000022210842000000000000000000000000000007390421084200000000000000000000000004a4e210842108420000000000000000000000000000000000000000
    | 8 => 0x42000000000000000000000000000000000001084200000000000000000000000000000000042108420000000000000000000000000014a520842108420000000000000000000000000000000000000000
    | _ => 0
  | 9,a => match a with
    | 3 => 0x4210000000000000000000000000000000002108421000000000000000000000000000001084210842100000000000000000000000000042108421084210000000000000000000000000000000000000000
    | 4 => 0x84200000000000000000000000000000000062108420000000000000000000000000000031884210842000000000000000000000000000c6210842108420000000000000000000000000000000000000000
    | 5 => 0x28820000000000000000000000000000000014c20842000000000000000000000000000000510821084200000000000000000000000000452420842108420000000000000000000000000000000000000000
    | 6 => 0x4200000000000000000000000000000000005108420000000000000000000000000000003b0421084200000000000000000000000000252410842108420000000000000000000000000000000000000000
    | 7 => 0x4200000000000000000000000000000000005108420000000000000000000000000000002ac4210842000000000000000000000000001ce720842108420000000000000000000000000000000000000000
    | 9 => 0x2000000000000000000000000000000000000084200000000000000000000000000000000002108420000000000000000000000000000a528842108420000000000000000000000000000000000000000
    | _ => 0
  | 10,a => match a with
    | 2 => 0x4210000000000000000000000000000000002108421000000000000000000000000000000084210842100000000000000000000000000042108421084210000000000000000000000000000000000000000
    | 3 => 0x4210000000000000000000000000000000002108421000000000000000000000000000000084210842100000000000000000000000000042108421084210000000000000000000000000000000000000000
    | 4 => 0x2000000000000000000000000000000000001084200000000000000000000000000000018c421084200000000000000000000000000006310842108420000000000000000000000000000000000000000
    | 5 => 0x70000000000000000000000000000000000021042000000000000000000000000000000028841084200000000000000000000000000022a21042108420000000000000000000000000000000000000000
    | 6 => 0x2000000000000000000000000000000000006104200000000000000000000000000000002c841084200000000000000000000000000012921042108420000000000000000000000000000000000000000
    | 7 => 0x20000000000000000000000000000000000028842000000000000000000000000000000014a2108420000000000000000000000000000e720842108420000000000000000000000000000000000000000
    | 8 => 0x20000000000000000000000000000000000000842000000000000000000000000000000000a2108420000000000000000000000000000a528842108420000000000000000000000000000000000000000
    | 10 => 0x20000000000000000000000000000000000010842000000000000000000000000000000b2042108420000000000000000000000000000000000000000
    | _ => 0
  | 11,a => match a with
    | 3 => 0x10000000000000000000000000000000000108421000000000000000000000000000000004210842100000000000000000000000000002108421084210000000000000000000000000000000000000000
    | 4 => 0x31884200000000000000000000000000000000c621084200000000000000000000000000000318842108420000000000000000000000000000000000000000
    | 5 => 0x920842000000000000000000000000000000024821084200000000000000000000000000000318842108420000000000000000000000000000000000000000
    | 6 => 0x1082000000000000000000000000000000001642084200000000000000000000000000000a49082108420000000000000000000000000000000000000000
    | 7 => 0x3042000000000000000000000000000000000042084200000000000000000000000000001139082108420000000000000000000000000000000000000000
    | 8 => 0x420000000000000000000000000000000000c1084200000000000000000000000000000529042108420000000000000000000000000000000000000000
    | 9 => 0x42000000000000000000000000000000000151084200000000000000000000000000000529442108420000000000000000000000000000000000000000
    | 11 => 0x84200000000000000000000000000000002102108420000000000000000000000000000000000000000
    | _ => 0
  | 12,a => match a with
    | 2 => 0x8421000000000000000000000000000000000210842100000000000000000000000000000108421084210000000000000000000000000000000000000000
    | 3 => 0x8421000000000000000000000000000000000210842100000000000000000000000000000108421084210000000000000000000000000000000000000000
    | 4 => 0x18c42000000000000000000000000000000000631884200000000000000000000000000000318c62108420000000000000000000000000900000000000000
    | 5 => 0x99082000000000000000000000000000000000631884200000000000000000000000000000018c62108420000000000000000000000000000000000000000
    | 6 => 0x14000000000000000000000000000000000002104200000000000000000000000000000051084108420000000000000000000000000904200000000000
    | 7 => 0x2000000000000000000000000000000000002104200000000000000000000000000000059c84108420000000000000000000000000000200000000000
    | 8 => 0x2084200000000000000000000000000000059484108420000000000000000000000000000000000000000
    | 9 => 0x6084200000000000000000000000000000001482108420000000000000000000000000000000000000000
    | 10 => 0xa884200000000000000000000000000000000102108420000000000000000000000000000000000000000
    | 12 => 0x4200000000000000000000000000000000108108420000000000000000000000000000000000000000
    | _ => 0
  | 13,a => match a with
    | 3 => 0x8421000000000000000000000000000000000210842100000000000000000000000000000108421084210000000000000000000000000000000000000000
    | 4 => 0x8421000000000000000000000000000000000210842100000000000000000000000000000008421084210000000000000000000000000000000000000000
    | 5 => 0x18c62000000000000000000000000000000000631884200000000000000000000000000000018c63108420000000000000000000000000000000000000000
    | 6 => 0x820000000000000000000000000000000014a2104200000000000000000000000000000052484108420000000000000000000000000000000000000000
    | 7 => 0x7108200000000000000000000000000000002d84208420000000000000000000000000048210000000000
    | 8 => 0x104200000000000000000000000000000002ca4208420000000000000000000000000004200000000000
    | 9 => 0x1042000000000000000000000000000000058a4108420000000000000000000000000000000000000000
    | 10 => 0x304200000000000000000000000000000000104108420000000000000000000000000000000000000000
    | 11 => 0x4200000000000000000000000000000000108108420000000000000000000000000000000000000000
    | 13 => 0x108408420000000000000000000000000000000000000000
    | _ => 0
  | 14,a => match a with
    | 2 => 0x21000000000000000000000000000000000010842100000000000000000000000000000008421084210000000000000000000000000000000000000000
    | 3 => 0x21000000000000000000000000000000000010842100000000000000000000000000000008421084210000000000000000000000000000000000000000
    | 4 => 0x21000000000000000000000000000000000010842100000000000000000000000000000008421084210000000000000000000000000000000000000000
    | 5 => 0x620000000000000000000000000000000000318c4200000000000000000000000000000018c63108420000000000000000000000000000000000000000
    | 6 => 0x50000000000000000000000000000000000a5104200000000000000000000000000000002884208420000000000000000000000000000200000000000
    | 7 => 0x388200000000000000000000000000000000164210420000000000000000000000000002410800000000
    | 8 => 0x8200000000000000000000000000000000164210420000000000000000000000000000210000000000
    | 9 => 0x4200000000000000000000000000000000005208420000000000000000000000000000000000000000
    | 10 => 0x4200000000000000000000000000000000010208420000000000000000000000000000000000000000
    | 11 => 0x18200000000000000000000000000000000008208420000000000000000000000000000000000000000
    | 12 => 0x8408420000000000000000000000000000000000000000
    | 14 => 0x8464420000000000000000000000000000000000000000
    | _ => 0
  | 15,a => match a with
    | 3 => 0x1000000000000000000000000000000000000842100000000000000000000000000000000421084210000000000000000000000000000000000000000
    | 4 => 0x1000000000000000000000000000000000000842100000000000000000000000000000000421084210000000000000000000000000000000000000000
    | 5 => 0x30000000000000000000000000000000000018c6200000000000000000000000000000000c63188420000000000000000000000000000000000000000
    | 6 => 0x7000000000000000000000000000000000005288200000000000000000000000000000002944208420000000000000000000000000000010000000000
    | 7 => 0x2c8200000000000000000000000000000000004208420000000000000000000000000000000000000000
    | 8 => 0x1620000000000000000000000000000000000b210420000000000000000000000000000010800000000
    | 9 => 0x20000000000000000000000000000000000b210420000000000000000000000000000010000000000
    | 10 => 0x200000000000000000000000000000000005808420000000000000000000000000000000000000000
    | 11 => 0x10408420000000000000000000000000000000000000000
    | 12 => 0x8410420000000000000000000000000000000000000000
    | 13 => 0x8420420000000000000000000000000000000000000000
    | _ => 0
  | 16,a => match a with
    | 2 => 0x1000000000000000000000000000000000000842100000000000000000000000000000000421084210000000000000000000000000000000000000000
    | 3 => 0x1000000000000000000000000000000000000842100000000000000000000000000000000421084210000000000000000000000000000000000000000
    | 4 => 0x1000000000000000000000000000000000000842100000000000000000000000000000000421084210000000000000000000000000000000000000000
    | 5 => 0x30000000000000000000000000000000000018c4200000000000000000000000000000000063188420000000000000000000000000000000000000000
    | 6 => 0x28e20000000000000000000000000000000014a210420000000000000000000000000000000800000000
    | 7 => 0xa20000000000000000000000000000000000b210420000000000000000000000000000000000000000
    | 8 => 0x710820000000000000000000000000000003040000000
    | 9 => 0x590420000000000000000000000000000000800000000
    | 10 => 0x290420000000000000000000000000000000800000000
    | 11 => 0x820420000000000000000000000000000000000000000
    | 12 => 0x420420000000000000000000000000000000000000000
    | 13 => 0x420420000000000000000000000000000000000000000
    | _ => 0
  | 17,a => match a with
    | 3 => 0x1000000000000000000000000000000000000842100000000000000000000000000000000021084210000000000000000000000000000000000000000
    | 4 => 0x1000000000000000000000000000000000000842100000000000000000000000000000000021084210000000000000000000000000000000000000000
    | 5 => 0xc6200000000000000000000000000000000003188420000000000000000000000000000000000000000
    | 6 => 0x1470000000000000000000000000000000000a510420000000000000000000000000000000840000000
    | 7 => 0x16500000000000000000000000000000000000510420000000000000000000000000000000000000000
    | 8 => 0x16500000000000000000000000000000000000590420000000000000000000000000000000040000000
    | 9 => 0x2c820000000000000000000000000000000040000000
    | 10 => 0x14820000000000000000000000000000000040000000
    | 11 => 0x40820000000000000000000000000000000000000000
    | 12 => 0x21020000000000000000000000000000000000000000
    | _ => 0
  | 18,a => match a with
    | 2 => 0x42100000000000000000000000000000000001084210000000000000000000000000000000000000000
    | 3 => 0x42100000000000000000000000000000000001084210000000000000000000000000000000000000000
    | 4 => 0x42100000000000000000000000000000000001084210000000000000000000000000000000000000000
    | 5 => 0xc6200000000000000000000000000000000003188420000000000000000000000000000000000000000
    | 6 => 0x18c620000000000000000000000000000000042100000
    | 7 => 0x51c820000000000000000000000000000000040000000
    | 8 => 0x2c820000000000000000000000000000000042000000
    | 9 => 0x39620000000000000000000000000000000182000000
    | 10 => 0xa20000000000000000000000000000000002000000
    | 11 => 0x1020000000000000000000000000000000000000000
    | _ => 0
  | 19,a => match a with
    | 3 => 0x2100000000000000000000000000000000001084210000000000000000000000000000000000000000
    | 4 => 0x2100000000000000000000000000000000001084210000000000000000000000000000000000000000
    | 5 => 0x630000000000000000000000000000000000318c420000000000000000000000000000000000000000
    | 6 => 0x630000000000000000000000000000000000018c420000000000000000000000000000000002000000
    | 7 => 0x28e20000000000000000000000000000000182100000
    | 8 => 0x2ca20000000000000000000000000000000002100000
    | 9 => 0x2ca20000000000000000000000000000000002000000
    | 10 => 0x165000000000000000000000000000000000c100000
    | 11 => 0x3080000000000000000000000000000000002000000
    | _ => 0
  | 20,a => match a with
    | 2 => 0x100000000000000000000000000000000000004210000000000000000000000000000000000000000
    | 3 => 0x2100000000000000000000000000000000001084210000000000000000000000000000000000000000
    | 4 => 0x2100000000000000000000000000000000001084210000000000000000000000000000000000000000
    | 5 => 0x2100000000000000000000000000000000000084210000000000000000000000000000000000000000
    | 6 => 0x2e30000000000000000000000000000000000018c620000000000000000000000000000000000100000
    | 7 => 0x4ce70000000000000000000000000000000002108000
    | 8 => 0x38e50000000000000000000000000000000002108000
    | 9 => 0x38a50000000000000000000000000000000002100000
    | 10 => 0x1c50000000000000000000000000000000000108000
    | 11 => 0x100000
    | 12 => 0x100000
    | _ => 0
  | 21,a => match a with
    | 3 => 0x2100000000000000000000000000000000000084210000000000000000000000000000000000000000
    | 4 => 0x2100000000000000000000000000000000000084210000000000000000000000000000000000000000
    | 5 => 0x2100000000000000000000000000000000000084210000000000000000000000000000000000000000
    | 6 => 0x30000000000000000000000000000000000000c620000000000000000000000000000000000000000
    | 7 => 0x147000000000000000000000000000000000c108000
    | 8 => 0x147000000000000000000000000000000000c108000
    | 9 => 0x1650000000000000000000000000000000000108000
    | 10 => 0x108000
    | 11 => 0x608000
    | 12 => 0x108000
    | 13 => 0x100000
    | _ => 0
  | 22,a => match a with
    | 2 => 0x10000000000000000000000000000000000000000
    | 3 => 0x100000000000000000000000000000000000004210000000000000000000000000000000000000000
    | 4 => 0x100000000000000000000000000000000000004210000000000000000000000000000000000000000
    | 5 => 0x100000000000000000000000000000000000004210000000000000000000000000000000000000000
    | 6 => 0xc630000000000000000000000000000000000000000
    | 7 => 0x1270000000000000000000000000000000000108000
    | 8 => 0x2670000000000000000000000000000000000608400
    | 9 => 0x1c50000000000000000000000000000000000108000
    | 10 => 0x8000
    | 11 => 0x30400
    | 12 => 0x8400
    | 13 => 0x8000
    | _ => 0
  | 23,a => match a with
    | 3 => 0x4210000000000000000000000000000000000000000
    | 4 => 0x4210000000000000000000000000000000000000000
    | 5 => 0x4210000000000000000000000000000000000000000
    | 6 => 0x630000000000000000000000000000000000100000
    | 7 => 0x630000000000000000000000000000000000008000
    | 8 => 0x70000000000000000000000000000000000008000
    | 9 => 0x8400
    | 10 => 0x8000
    | 11 => 0x8000
    | 12 => 0x30400
    | 13 => 0x8400
    | 14 => 0x8000
    | _ => 0
  | 24,a => match a with
    | 3 => 0x4210000000000000000000000000000000000000000
    | 4 => 0x4210000000000000000000000000000000000000000
    | 5 => 0x4210000000000000000000000000000000000000000
    | 6 => 0x30000000000000000000000000000000000008400
    | 7 => 0x30000000000000000000000000000000000008000
    | 8 => 0x31800
    | 9 => 0x30400
    | 10 => 0x30400
    | 11 => 0x30400
    | 12 => 0x31800
    | 13 => 0x30400
    | _ => 0
  | 25,a => match a with
    | 3 => 0x210000000000000000000000000000000000000000
    | 4 => 0x210000000000000000000000000000000000000000
    | 5 => 0x210000000000000000000000000000000000000000
    | 6 => 0x210000000000000000000000000000000000000000
    | 7 => 0x30000000000000000000000000000000000008400
    | 9 => 0x1800
    | 10 => 0x400
    | 11 => 0x400
    | 12 => 0x400
    | _ => 0
  | 26,a => match a with
    | 3 => 0x210000000000000000000000000000000000000000
    | 4 => 0x210000000000000000000000000000000000000000
    | 5 => 0x10000000000000000000000000000000000000000
    | 6 => 0x10000000000000000000000000000000000000000
    | 7 => 0x30400
    | 8 => 0x400
    | 9 => 0x1820
    | 10 => 0x1800
    | 11 => 0x1800
    | _ => 0
  | 27,a => match a with
    | 3 => 0x210000000000000000000000000000000000000000
    | 4 => 0x10000000000000000000000000000000000000000
    | 5 => 0x10000000000000000000000000000000000000000
    | 6 => 0x10000000000000000000000000000000000000000
    | 7 => 0x400
    | 8 => 0x400
    | 9 => 0x1800
    | 10 => 0x1820
    | 11 => 0x1800
    | _ => 0
  | 28,a => match a with
    | 3 => 0x10000000000000000000000000000000000000000
    | 4 => 0x10000000000000000000000000000000000000000
    | 5 => 0x10000000000000000000000000000000000000000
    | 6 => 0x10000000000000000000000000000000000000400
    | 7 => 0x1800
    | 8 => 0x400
    | 9 => 0x400
    | 10 => 0xc0
    | 11 => 0x20
    | _ => 0
  | 29,a => match a with
    | 3 => 0x10000000000000000000000000000000000000000
    | 4 => 0x10000000000000000000000000000000000000000
    | 5 => 0x10000000000000000000000000000000000000000
    | 6 => 0x400
    | 7 => 0x400
    | 8 => 0x1820
    | 9 => 0x400
    | 10 => 0xc0
    | 11 => 0xc0
    | 12 => 0x20
    | 13 => 0x20
    | _ => 0
  | 30,a => match a with
    | 3 => 0x10000000000000000000000000000000000000000
    | 4 => 0x10000000000000000000000000000000000000000
    | 6 => 0x20
    | 9 => 0x20
    | 10 => 0x20
    | 11 => 0xc0
    | _ => 0
  | 31,a => match a with
    | 7 => 0x20
    | 8 => 0x20
    | 9 => 0x20
    | _ => 0
  | 32,a => match a with
    | 7 => 0x20
    | 8 => 0xc0
    | _ => 0
  | 33,a => match a with
    | 7 => 0xc0
    | _ => 0
  | _,_ => 0

def plans : List (List (ℕ × ℕ) × ℕ) := [
  ([(2,0)], 47),
  ([(3,0)], 46),
  ([(4,0)], 12),
  ([(13,0)], 36),
  ([(14,0)], 35),
  ([(12,0)], 37),
  ([(15,0)], 34),
  ([(16,0)], 33),
  ([(17,0)], 32),
  ([(18,0)], 31),
  ([(19,0)], 30),
  ([(20,0)], 29),
  ([(21,0)], 28),
  ([(9,0)], 10),
  ([(22,0)], 27),
  ([(23,0)], 26),
  ([(24,0)], 25),
  ([(25,0)], 24),
  ([(11,0)], 9),
  ([(26,0)], 23),
  ([(27,0)], 22),
  ([(5,0)], 9),
  ([(28,0)], 21),
  ([(29,0)], 20),
  ([(10,0)], 9),
  ([(30,0)], 19),
  ([(31,0)], 18),
  ([(33,0)], 16),
  ([(32,0)], 17),
  ([(34,0)], 15),
  ([(35,0)], 14),
  ([(6,0)], 8),
  ([(37,0)], 12),
  ([(36,0)], 13),
  ([(39,0)], 10),
  ([(38,0)], 11),
  ([(41,0)], 8),
  ([(40,0)], 9),
  ([(43,0)], 6),
  ([(42,0)], 7),
  ([(45,0)], 4),
  ([(44,0)], 5),
  ([(49,0)], 0),
  ([(11,0),(11,0)], 11),
  ([(10,0),(11,0)], 9),
  ([(10,0),(10,0)], 8),
  ([(5,0),(7,0)], 11),
  ([(5,0),(8,0)], 11),
  ([(6,0),(6,0)], 11),
  ([(8,0),(11,0)], 11),
  ([(9,0),(10,0)], 11),
  ([(46,0)], 3),
  ([(47,0)], 2)]

end ToroidalSide49Histogram

namespace ToroidalSide49Histogram
/-- The weighted total for one histogram, shared over all hits of that histogram. -/
private def total (d : ℕ) (weights : List ℤ) (u : State) : ℤ :=
  ((List.range (d+1)).map (fun j => weights.getD j 0 * (u.getD j 0 : ℤ))).sum

private theorem total_eq (d : ℕ) (w : List ℤ) (u : State) :
    total d w u = ∑ j∈Finset.range (d+1), w.getD j 0 * (u.getD j 0 : ℤ) := by
  have eq : (List.range (d+1)).toFinset=Finset.range (d+1) := by ext k; simp
  simpa only [total,eq] using
    (List.sum_toFinset (fun j=> w.getD j 0 * (u.getD j 0 : ℤ)) (List.nodup_range (n:=d+1))).symm

private theorem score_eq (d a : ℕ) (u h : State) (w : List ℤ) :
    score d a u h w = 49 * total d w h - (a:ℤ) * total d w u := by
  rw [total_eq,total_eq,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  unfold score
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem cap_sum (u h : State) (len : h.length=u.length)
    (cap : ∀ i < u.length,h.getD i 0 ≤ u.getD i 0) : h.sum ≤ u.sum := by
  induction u generalizing h with
  | nil => cases h <;> simp_all
  | cons x xs ih =>
    cases h with
    | nil => simp at len
    | cons k ks =>
      have first : k ≤ x := cap 0 (by simp)
      have tail := ih ks (by simpa using len)
        (fun i hi=>cap (i+1) (by simpa using hi))
      simpa only [List.sum_cons] using Nat.add_le_add first tail

/-- A vector is enumerated only if its remaining entries can still have the required sum. -/
private def hitsOK : State → ℕ → (State → Bool) → Bool
  | [],a,p => if a=0 then p [] else true
  | x::xs,a,p =>
    let lo := a-xs.sum
    (List.range (min x a+1-lo)).all (fun i =>
      hitsOK xs (a-(lo+i)) (fun t=>p ((lo+i)::t)))

private theorem hitsOK_sound (u h : State) (p : State → Bool)
    (len : h.length=u.length) (cap : ∀ i < u.length,h.getD i 0 ≤ u.getD i 0)
    (ok : hitsOK u h.sum p=true) : p h=true := by
  induction u generalizing h p with
  | nil =>
    cases h with
    | nil => simpa [hitsOK] using ok
    | cons k ks => simp at len
  | cons x xs ih =>
    cases h with
    | nil => simp at len
    | cons k ks =>
      have first : k ≤ x := cap 0 (by simp)
      have tailCap (i : ℕ) (hi : i < xs.length) : ks.getD i 0 ≤ xs.getD i 0 :=
        cap (i+1) (by simpa using hi)
      have len' : ks.length=xs.length := by simpa using len
      have tailSum := cap_sum xs ks len' tailCap
      let lo := (k+ks.sum)-xs.sum
      have small : lo ≤ k := by dsimp [lo]; omega
      change ((List.range (min x (k+ks.sum)+1-lo)).all _)=true at ok
      have hidx : k-lo ∈ List.range (min x (k+ks.sum)+1-lo) :=
        List.mem_range.mpr (by omega)
      have good := List.all_eq_true.mp ok (k-lo) hidx
      have idx : lo+(k-lo)=k := by omega
      change hitsOK xs (k+ks.sum-(lo+(k-lo))) (fun t=>p ((lo+(k-lo))::t))=true at good
      rw [idx,show k+ks.sum-k=ks.sum by omega] at good
      exact ih ks _ len' tailCap good

private def stateCode (u : State) := u.getD 2 0+32*u.getD 3 0

private def decode (r i : ℕ) : State :=
  let p := i%32
  let t := i/32
  let s := 49-r-2*p-3*t
  [49-(s+p+t),s,p,t]

private def limit (r i : ℕ) := (Nat.shiftRight (caps r) (6*i))%64
private def action (r a i : ℕ) := (Nat.shiftRight (actions r a) (5*i))%32

def found (r bound : ℕ) (u : State) :=
  let i := stateCode u
  decide (i<256) && (decide (u=decode r i) && decide (bound+1 ≤ limit r i))

private def move (a : ℕ) (w : List ℤ) (u : State) (after : State→Bool) : Bool :=
  let bound := (a:ℤ)*total 3 w u
  hitsOK u a (fun h=>decide (bound < 49*total 3 w h) ||
    (decide (h.getD 3 0=0) && after (next 3 u h)))

private theorem move_sound (a : ℕ) (w : List ℤ) (u : State) (after : State→Bool)
    (lenU : u.length=4) (ok : move a w u after=true)
    (h : State) (len : h.length=4) (mass : h.sum=a)
    (cap : ∀j<4,h.getD j 0 ≤ u.getD j 0) (scoreOK : score 3 a u h w ≤ 0) :
    h.getD 3 0=0 ∧ after (next 3 u h)=true := by
  have bounded (i : ℕ) (inside : i < u.length) : h.getD i 0 ≤ u.getD i 0 := cap i (by omega)
  unfold move at ok
  rw [←mass] at ok
  have result := hitsOK_sound u h _ (len.trans lenU.symm) bounded ok
  rcases Bool.or_eq_true_iff.mp result with pos|yes
  · have p := of_decide_eq_true pos
    change (h.sum:ℤ)*total 3 w u < 49*total 3 w h at p
    rw [mass] at p
    rw [score_eq] at scoreOK
    omega
  · obtain ⟨top,good⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨of_decide_eq_true top,good⟩

private def feasible (rest a : ℕ) : Prop :=
  rest=0 ∨ 2 ≤ rest ∧ (3 ≤ a ∨ (a=2 ∧ rest%2=0))

instance (rest a : ℕ) : Decidable (feasible rest a) := by unfold feasible; infer_instance

private theorem feasible_of (tail : List ℕ) (a : ℕ) (ha : 2 ≤ a)
    (bound : ∀k∈tail,2 ≤ k ∧ k ≤ a) : feasible tail.sum a := by
  cases tail with
  | nil => exact Or.inl rfl
  | cons x xs =>
    right
    have hx := bound x (by simp)
    have low : 2≤(x::xs).sum := by simp only [List.sum_cons]; omega
    refine ⟨low,?_⟩
    by_cases large : 3 ≤ a
    · exact Or.inl large
    · have eq : a=2 := by omega
      have only (k : ℕ) (hk : k∈x::xs) : k=2 := by have := bound k hk; omega
      have count (l : List ℕ) (all : ∀k∈l,k=2) : l.sum=2*l.length := by
        induction l with
        | nil => simp
        | cons k tail ih =>
          have kk := all k (by simp)
          have tt := ih (fun z hz=>all z (by simp [hz]))
          simp only [List.sum_cons,List.length_cons,Nat.mul_succ,kk,tt]
          omega
      exact Or.inr ⟨eq,by rw [count _ only]; omega⟩

private def valid (r i : ℕ) : Bool :=
  let size := limit r i
  let u := decode r i
  if size=0 then true else
  if r=0 then terminal u else
    (List.range (min r (size-1)+1)).all (fun a=>
      if 2 ≤ a ∧ feasible (r-a) a then
        move a (weight (action r a i)) u (found (r-a) (min (r-a) a))
      else true)

def checkBlock (r j : ℕ) :=
  (List.range 32).all (fun k=>valid r (32*j+k))

theorem wins_of_blocks (checks : ∀r ≤ 49, ∀j<8,checkBlock r j=true)
    (xs : List ℕ) (r b : ℕ) (u : State) (mass : xs.sum=r) (small : r ≤ 49)
    (sort : xs.Pairwise (·≥·)) (parts : ∀x∈xs,2 ≤ x ∧ x ≤ b)
    (accept : found r b u=true) : Wins xs u := by
  induction xs generalizing r b u with
  | nil =>
    have r0 : r=0 := by simpa using mass.symm
    subst r
    obtain ⟨inside,other⟩ := Bool.and_eq_true_iff.mp accept
    obtain ⟨same,enough⟩ := Bool.and_eq_true_iff.mp other
    let i := stateCode u
    have idx : i<256 := of_decide_eq_true inside
    have pos : 0 < limit 0 i := by have hb := of_decide_eq_true enough; change b+1 ≤ limit 0 i at hb; omega
    have blk := checks 0 (by decide) (i/32) (by omega)
    have valid0 := List.all_eq_true.mp blk (i%32) (List.mem_range.mpr (by omega))
    rw [show 32*(i/32)+i%32=i by omega] at valid0
    have unrolled : terminal (decode 0 i)=true := by simpa [valid,ne_of_gt pos] using valid0
    change terminal u=true
    rw [show u=decode 0 i from of_decide_eq_true same]
    exact unrolled
  | cons a xs ih =>
    have amass : a+xs.sum=r := mass
    have aa := parts a (by simp)
    obtain ⟨below,ordered⟩ := List.pairwise_cons.mp sort
    have tail (x : ℕ) (hx : x∈xs) : 2 ≤ x ∧ x ≤ a :=
      ⟨(parts x (by simp [hx])).1,below x hx⟩
    have remainder : r-a=xs.sum := by omega
    have possible : 2 ≤ a ∧ feasible (r-a) a := ⟨aa.1,remainder ▸ feasible_of xs a aa.1 tail⟩
    obtain ⟨inside,other⟩ := Bool.and_eq_true_iff.mp accept
    obtain ⟨same,enough⟩ := Bool.and_eq_true_iff.mp other
    let i := stateCode u
    have idx : i<256 := of_decide_eq_true inside
    have room : b+1 ≤ limit r i := of_decide_eq_true enough
    have ne : limit r i≠0 := by omega
    have nz : r≠0 := by omega
    have blk := checks r small (i/32) (by omega)
    have v := List.all_eq_true.mp blk (i%32) (List.mem_range.mpr (by omega))
    rw [show 32*(i/32)+i%32=i by omega] at v
    simp only [valid,if_neg ne,if_neg nz] at v
    have exactMove := List.all_eq_true.mp v a (List.mem_range.mpr (by omega))
    rw [if_pos possible] at exactMove
    have eq : u=decode r i := of_decide_eq_true same
    rw [←eq] at exactMove
    refine ⟨weight (action r a i),?_⟩
    intro h len hm bound sc
    have lenU : u.length=4 := by rw [eq]; rfl
    obtain ⟨ht,ok⟩ := move_sound _ _ _ _ lenU exactMove h len hm bound sc
    refine ⟨ht,ih (r-a) (min (r-a) a) _ remainder.symm (by omega) ordered ?_ ok⟩
    intro x hx
    have sm : x ≤ xs.sum := List.le_sum_of_mem hx
    exact ⟨(tail x hx).1,le_min (by omega) (tail x hx).2⟩

private def execute (r b : ℕ) : List (ℕ×ℕ)→State→Bool
  | [],u => found r (min r b) u
  | (a,w)::xs,u => move a (weight w) u (execute r b xs)

private theorem execute_sound (checks : ∀r ≤ 49, ∀j<8,checkBlock r j=true)
    (pr : List (ℕ×ℕ)) (tail : List ℕ) (u : State) (len : u.length=4)
    (r b : ℕ) (mass : tail.sum=r) (small : r ≤ 49) (sort : tail.Pairwise (·≥·))
    (parts : ∀x∈tail,2 ≤ x ∧ x ≤ b) (ok : execute r b pr u=true) :
    Wins (pr.map Prod.fst++tail) u := by
  induction pr generalizing u with
  | nil =>
    apply wins_of_blocks checks tail r (min r b) u mass small sort _ ok
    intro x hx
    have sm : x ≤ tail.sum := List.le_sum_of_mem hx
    exact ⟨(parts x hx).1,le_min (by omega) (parts x hx).2⟩
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    refine ⟨weight w,?_⟩
    intro h hl hm hb sc
    obtain ⟨top,after⟩ := move_sound _ _ _ _ len ok h hl hm hb sc
    exact ⟨top,ih _ (by simp [next,tab]) after⟩

theorem of_recipe (checks : ∀r ≤ 49, ∀j<8,checkBlock r j=true) (p : List ℕ) (b : ℕ)
    (member : (p,b)∈ToroidalSide49Vertical.recipes) (tail : List ℕ)
    (mass : p.sum+tail.sum=49) (sort : tail.Pairwise (·≥·))
    (parts : ∀x∈tail,2 ≤ x ∧ x ≤ b) : Wins (p++tail) [49,0,0,0] := by
  have eq : plans.map (fun choice=>(choice.1.map Prod.fst,choice.2))=ToroidalSide49Vertical.recipes := by decide
  rw [←eq,List.mem_map] at member
  obtain ⟨⟨moves,top⟩,used,same⟩ := member
  have ok : plans.all (fun choice=>execute (49-(choice.1.map Prod.fst).sum) choice.2 choice.1 [49,0,0,0])=true := by decide +kernel
  cases same
  exact execute_sound checks moves tail _ rfl _ _ (by omega) (by omega) sort parts (List.all_eq_true.mp ok _ used)

theorem end_sevens (checks : ∀r ≤ 49, ∀j<8,checkBlock r j=true) :
    Wins [7,7,7,7,7] [35,14,0,0] := by
  apply wins_of_blocks checks _ 35 7 _ (by decide) (by decide) (by decide) _ (by decide)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide
end ToroidalSide49Histogram

namespace ToroidalSide49Histogram
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row0 (j : ℕ) (h : j<8) : checkBlock 0 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row1 (j : ℕ) (h : j<8) : checkBlock 1 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row2 (j : ℕ) (h : j<8) : checkBlock 2 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row3 (j : ℕ) (h : j<8) : checkBlock 3 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row4 (j : ℕ) (h : j<8) : checkBlock 4 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row5 (j : ℕ) (h : j<8) : checkBlock 5 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row6 (j : ℕ) (h : j<8) : checkBlock 6 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row7 (j : ℕ) (h : j<8) : checkBlock 7 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row8 (j : ℕ) (h : j<8) : checkBlock 8 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row9 (j : ℕ) (h : j<8) : checkBlock 9 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row10 (j : ℕ) (h : j<8) : checkBlock 10 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row11 (j : ℕ) (h : j<8) : checkBlock 11 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row12 (j : ℕ) (h : j<8) : checkBlock 12 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row13 (j : ℕ) (h : j<8) : checkBlock 13 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row14 (j : ℕ) (h : j<8) : checkBlock 14 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row15 (j : ℕ) (h : j<8) : checkBlock 15 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row16 (j : ℕ) (h : j<8) : checkBlock 16 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row17 (j : ℕ) (h : j<8) : checkBlock 17 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row18 (j : ℕ) (h : j<8) : checkBlock 18 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row19 (j : ℕ) (h : j<8) : checkBlock 19 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row20 (j : ℕ) (h : j<8) : checkBlock 20 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row21 (j : ℕ) (h : j<8) : checkBlock 21 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row22 (j : ℕ) (h : j<8) : checkBlock 22 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row23 (j : ℕ) (h : j<8) : checkBlock 23 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row24 (j : ℕ) (h : j<8) : checkBlock 24 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row25 (j : ℕ) (h : j<8) : checkBlock 25 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row26 (j : ℕ) (h : j<8) : checkBlock 26 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row27 (j : ℕ) (h : j<8) : checkBlock 27 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row28 (j : ℕ) (h : j<8) : checkBlock 28 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row29 (j : ℕ) (h : j<8) : checkBlock 29 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row30 (j : ℕ) (h : j<8) : checkBlock 30 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row31 (j : ℕ) (h : j<8) : checkBlock 31 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row32 (j : ℕ) (h : j<8) : checkBlock 32 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row33 (j : ℕ) (h : j<8) : checkBlock 33 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row34 (j : ℕ) (h : j<8) : checkBlock 34 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row35 (j : ℕ) (h : j<8) : checkBlock 35 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row36 (j : ℕ) (h : j<8) : checkBlock 36 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row37 (j : ℕ) (h : j<8) : checkBlock 37 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row38 (j : ℕ) (h : j<8) : checkBlock 38 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row39 (j : ℕ) (h : j<8) : checkBlock 39 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row40 (j : ℕ) (h : j<8) : checkBlock 40 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row41 (j : ℕ) (h : j<8) : checkBlock 41 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row42 (j : ℕ) (h : j<8) : checkBlock 42 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row43 (j : ℕ) (h : j<8) : checkBlock 43 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row44 (j : ℕ) (h : j<8) : checkBlock 44 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row45 (j : ℕ) (h : j<8) : checkBlock 45 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row46 (j : ℕ) (h : j<8) : checkBlock 46 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row47 (j : ℕ) (h : j<8) : checkBlock 47 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row48 (j : ℕ) (h : j<8) : checkBlock 48 j=true := by
  interval_cases j <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem row49 (j : ℕ) (h : j<8) : checkBlock 49 j=true := by
  interval_cases j <;> decide +kernel
theorem verified (r : ℕ) (h : r ≤ 49) : ∀j<8,checkBlock r j=true := by
  interval_cases r
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49

end ToroidalSide49Histogram

namespace ToroidalSide49Histogram
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence
theorem body_count (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) (k : ℕ) (hk : 2 ≤ k) :
    r.count k=(level t k).card := by
  classical
  let S := univ.filter (fun y => 2 ≤ t y)
  have eq : S.filter (fun y => t y=k) = level t k := by
    ext y
    simp only [S,level,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h ▸ hk,h⟩⟩
  rw [←eq,←show ((S.toList.toFinset.filter (fun y => t y=k)).card)=(S.filter (fun y => t y=k)).card by simp,
    S.nodup_toList.card_eq_countP,order.count_eq]
  change (S.toList.map t).count k=_
  simp [List.count,List.countP_map,Function.comp_def,Bool.beq_eq_decide_eq]


theorem shape49 (A : K→Finset K) (mass : (∑i,(A i).card)=49)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ r.count 3 ≤ 7 ∧ r.count 2+2*r.count 3 ≤ 17 := by
  let C := univ.filter (fun i=>(A i).Nonempty)
  let sizes := C.toList.map (fun i=>(A i).card)
  have cover (i : K) (h : (A i).Nonempty) : i∈C := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨sum,parts⟩ := ToroidalProfilePacking.columns A mass two
  have result : ∃v : K→K, Reached (load A v) := by
    by_cases seven : sizes.Perm (List.replicate 7 7)
    · have num : C.card=7 := by simpa [sizes] using seven.length_eq
      apply play_sevens A C num cover _ (end_sevens verified)
      intro i hi
      have mem : (A i).card∈sizes := List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩
      simpa using seven.mem_iff.mp mem
    · obtain ⟨p,b,mem,tail,perm,sort,room⟩ := ToroidalSide49Vertical.select sizes sum parts seven
      have sz : p.sum+tail.sum=49 := by simpa using perm.sum_eq.trans sum
      exact play_order A C cover (p++tail) perm (of_recipe verified p b mem tail sz sort room)
  obtain ⟨v,cap,ok⟩ := result
  let f := load A v
  let r := (univ.filter (fun y=>2 ≤ f y)).toList.map f
  have cnt (k : ℕ) (lo : 2 ≤ k) (hi : k<4) : r.count k=(hist 3 f).getD k 0 :=
    (body_count f r (List.Perm.refl _) k lo).trans (hist_at 3 f hi).symm
  have bds := of_decide_eq_true ok
  refine ⟨v,r,List.Perm.refl _,?_,?_,?_⟩
  · intro k hk
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
    have lo := (mem_filter.mp (mem_toList.mp hy)).2
    have hi := cap y
    change 2 ≤ f y at lo
    change f y ≤ 3 at hi
    omega
  · rw [cnt 3 (by decide) (by decide)]
    exact bds.1
  · rw [cnt 3 (by decide) (by decide),cnt 2 (by decide) (by decide)]
    exact bds.2

end ToroidalSide49Histogram

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A mass two
  dsimp only
  intro _
  exact ToroidalSide49Histogram.shape49 A mass two

import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

/-! Side-48 row placement. Credit: @Katsurado -/

namespace ToroidalSmallColumns
open Finset
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

variable {I : Type*} [DecidableEq I]

/-- Starting row coordinates of a column, translated by its chosen offset. -/
def row (R : I → Finset K) (s : Finset I) (v : I → K) (y : K) :=
  s.filter (fun i => y-v i∈R i)
end ToroidalSmallColumns

namespace ToroidalThreeHorizontal
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
end ToroidalThreeHorizontal

namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]

/-- All possible differences of a point of P and a point of Q. -/
def diff (P Q : Finset K) := (P ×ˢ Q).image (fun p => p.1-p.2)
end ToroidalSide35Difference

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

namespace ToroidalSharedRows
open Finset ToroidalSide35Difference

/-- All common labels give the same forbidden offset, zero. -/
theorem overlap_saving {n : ℕ} [NeZero n] (A B : Finset (Fin n)) :
    (diff A B).card + (A ∩ B).card ≤ A.card*B.card+1 := by
  classical
  let P := A ×ˢ B
  let D := (A ∩ B).image (fun x => (x,x))
  have ds : D ⊆ P := by
    rintro p hp
    obtain ⟨x,h,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (mem_inter.mp h)
  have cd : D.card = (A∩B).card := card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
  let T := (P \ D).image (fun p => p.1-p.2)
  have inc : diff A B ⊆ insert 0 T := by
    intro x hx
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
    by_cases ab : a=b
    · subst b; simp
    · apply mem_insert_of_mem
      apply mem_image_of_mem _ (a:=(a,b))
      apply mem_sdiff.mpr
      refine ⟨h,?_⟩
      rintro hh
      obtain ⟨z,_,e⟩ := mem_image.mp hh
      exact ab ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))
  have hi := (card_le_card inc).trans (card_insert_le _ _)
  have left : T.card ≤ (P \ D).card := card_image_le
  have card := card_sdiff_add_card_eq_card ds
  have cp : P.card=A.card*B.card := card_product _ _
  omega
end ToroidalSharedRows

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

namespace ToroidalSide48Histogram
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (48*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

/-- An accepted move can finish by bounding vacancies, even when the next
column hits the highest recorded level. Otherwise every load stays at most d. -/
def Wins (d : ℕ) (terminal : State → Prop) : List ℕ → State → Prop
  | [], u => u.getD 0 0 ≤ 13 ∨ terminal u
  | a :: rest, u =>
    curve 48 (u.getD 0 0) (a::rest) ≤ 13 ∨
      ∃ w : List ℤ, ∀ h : State, h.length=d+1 → h.sum=a →
        (∀ j < d+1, h.getD j 0 ≤ u.getD j 0) → score d a u h w ≤ 0 →
          curve 48 (u.getD 0 0-h.getD 0 0) rest ≤ 13 ∨
          (h.getD d 0=0 ∧ Wins d terminal rest (next d u h))

theorem tab_at (d : ℕ) (f : ℕ → ℕ) {k : ℕ} (h : k < d+1) :
    (tab d f).getD k 0=f k := by
  rw [List.getD_eq_getElem _ _ (by simpa [tab] using h)]
  simp [tab]

theorem tab_total (d : ℕ) (f : ℕ → ℕ) : (tab d f).sum=∑ k∈range (d+1), f k := by
  have eq : (List.range (d+1)).toFinset=range (d+1) := by ext k; simp
  simpa only [tab,eq] using (List.sum_toFinset f (List.nodup_range (n:=d+1))).symm

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 48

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

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram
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

private theorem quick (R : K → Finset K) (r : K → ℕ) (cols : List K) (nd : cols.Nodup)
    (bound : curve 48 (level r 0).card (cols.map (fun i => (R i).card)) ≤ 13) :
    ∃v : K → K, (level (finish R r cols v) 0).card ≤ 13 := by
  obtain ⟨v,le⟩ := ordered R cols nd (level r 0)
  have eq : level (finish R r cols v) 0=emptyIn R (level r 0) cols.toFinset v := by
    ext y
    simp [level,finish,row,emptyIn,Finset.filter_eq_empty_iff]
  exact ⟨v,eq ▸ le.trans (by simpa [K] using bound)⟩

def Reached (d : ℕ) (terminal : State → Prop) (r : K → ℕ) : Prop :=
  (level r 0).card ≤ 13 ∨ (∀ y, r y ≤ d) ∧ terminal (hist d r)

/-- Any accepted numerical strategy can be played on the actual columns.
Unprocessed columns can be completed by the vacancy estimate at any depth. -/
theorem follow (R : K → Finset K) (d : ℕ) (terminal : State → Prop) (cols : List K)
    (nd : cols.Nodup) (r : K → ℕ) (cap : ∀y,r y ≤ d)
    (win : Wins d terminal (cols.map (fun i => (R i).card)) (hist d r)) :
    ∃v : K → K, Reached d terminal (finish R r cols v) := by
  induction cols generalizing r with
  | nil =>
    change (hist d r).getD 0 0 ≤ 13 ∨ terminal (hist d r) at win
    rw [hist_at d r (Nat.zero_lt_succ _)] at win
    have final : finish R r [] (fun _ => 0)=r := by funext y; simp [finish,row]
    refine ⟨fun _ => 0,?_⟩
    rw [final]
    exact win.imp_right (fun h => ⟨cap,h⟩)
  | cons i tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    change curve 48 _ _ ≤ 13 ∨ _ at win
    rcases win with immediate | ⟨w,step⟩
    · rw [hist_at d r (Nat.zero_lt_succ _)] at immediate
      obtain ⟨v,h⟩ := quick R r (i::tail) nd immediate
      exact ⟨v,Or.inl h⟩
    · obtain ⟨z,hz⟩ := choose_offset d r (R i) w
      obtain ⟨len,total,box⟩ := physical_hits d r (R i) z cap
      have remaining : ∃v : K → K, Reached d terminal (finish R (added r (R i) z) tail v) := by
        rcases step _ len total box hz with easy | ⟨noTop,cont⟩
        · rw [←zero_after d r (R i) z] at easy
          obtain ⟨v,h⟩ := quick R _ tail rest easy
          exact ⟨v,Or.inl h⟩
        · rw [←hist_after d r (R i) z] at cont
          exact ih rest _ (cap_after d r (R i) z cap noTop) cont
      obtain ⟨v,h⟩ := remaining
      exact ⟨Function.update v i z, by rw [finish_cons R r i z tail fresh v]; exact h⟩

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 48 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

/-- A certified strategy for an ordering of every nonempty column supplies
actual rotations and either at most thirteen vacancies or its requested final histogram. -/
theorem play (A : K → Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀ i, (A i).Nonempty → i∈cols) (d : ℕ) (terminal : State → Prop)
    (win : Wins d terminal (cols.map (fun i => (A i).card)) (48::List.replicate d 0)) :
    ∃v : K → K, Reached d terminal (load A v) := by
  rw [←hist_initial] at win
  obtain ⟨v,good⟩ := follow A d terminal cols nd _ (fun _ => Nat.zero_le _) win
  have eq : finish A (fun _ => 0) cols v = load A v := by
    funext y
    have same : row A cols.toFinset v y=row A univ v y := by
      ext i
      simp only [row,mem_filter,mem_univ,true_and,List.mem_toFinset]
      exact ⟨And.right, fun h => ⟨cover i ⟨y-v i,h⟩,h⟩⟩
    simp [finish,same,load]
  exact ⟨v,eq ▸ good⟩

theorem play_order (A : K → Finset K) (support : Finset K)
    (cover : ∀i,(A i).Nonempty → i∈support) (sizes : List ℕ)
    (order : sizes.Perm (support.toList.map (fun i => (A i).card))) (d : ℕ)
    (terminal : State → Prop) (win : Wins d terminal sizes (48::List.replicate d 0)) :
    ∃v : K → K, Reached d terminal (load A v) := by
  let size := fun i => (A i).card
  have lift : Relation.Comp (fun vals ids => vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h => perm.mem_iff.mpr (mem_toList.mpr (cover i h))) d terminal (ord ▸ win)

end ToroidalSide48Histogram

namespace ToroidalSide48Profiles

/-- Size of the forbidden difference set when both shapes come from w columns. -/
def bill (w a b : ℕ) := a*b-(a+b-w-1)

def shared (w : ℕ) (prior : List ℕ) : List ℕ → Bool
  | [] => true
  | k::ks => decide ((prior.map (bill w k)).sum<48) && shared w (k::prior) ks

end ToroidalSide48Profiles

namespace ToroidalSide48Hist
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide48Profiles
abbrev K := Fin 48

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
end ToroidalSide48Hist

namespace ToroidalSide48Horizontal
open Finset ToroidalSide35Difference ToroidalThreeHorizontal ToroidalSide48Profiles
abbrev K := Fin 48
variable {I : Type*} [DecidableEq I]
def Placed (R : I → Finset K) (s : Finset I) := ∃ h : I → K,
  ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem difference_cost (A B C : Finset K) (ac : A⊆C) (bc : B⊆C) {w : ℕ} (width : C.card ≤ w) :
    (diff B A).card ≤ bill w A.card B.card := by
  have basic : (diff B A).card ≤ B.card*A.card := by
    simpa only [diff,card_product] using card_image_le (s:=B×ˢA) (f:=fun z => z.1-z.2)
  have lim := (card_le_card (union_subset bc ac)).trans width
  have eq := card_union_add_card_inter B A
  have saving := ToroidalSharedRows.overlap_saving B A
  rw [Nat.mul_comm B.card] at saving basic
  unfold bill
  omega

/-- Forbidden shifts for one extra row after placing an indexed set of rows. -/
def blocked (R : I → Finset K) (h : I → K) (s : Finset I) (X : Finset K) :=
  s.biUnion (fun j => shift (diff (R j) X) (h j))

theorem blocked_bound (R : I → Finset K) (h : I → K) (s : Finset I) (X C : Finset K)
    {w : ℕ} (width : C.card ≤ w) (xc : X⊆C) (inside : ∀ j∈s,R j⊆C) :
    (blocked R h s X).card ≤ ∑ j∈s,bill w X.card (R j).card := by
  apply (card_biUnion_le (s:=s) (t:=fun j => shift (diff (R j) X) (h j))).trans
  apply sum_le_sum
  intro j hj
  simpa only [shift,card_map] using difference_cost X (R j) C xc (inside j hj) width

theorem disjoint_of_free (R : I → Finset K) (h : I → K) (s : Finset I) (X : Finset K)
    (z : K) (free : z∉blocked R h s X) (j : I) (hj : j∈s) : Disjoint (shift X z) (shift (R j) (h j)) := by
  apply disjoint_left.mpr
  intro y ay by'
  obtain ⟨a,ha,ae⟩ := mem_map.mp ay
  obtain ⟨b,hb,be⟩ := mem_map.mp by'
  change a+z=y at ae
  change b+h j=y at be
  apply free
  refine mem_biUnion.mpr ⟨j,hj,mem_map.mpr ⟨b-a,?_,?_⟩⟩
  · exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,rfl⟩
  · change b-a+h j=z
    calc b-a+h j = b+h j-a := by abel
         _ = z := by rw [be,←ae]; abel

theorem run (R : I → Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w)
    (todo prev : List I) (nd : (prev++todo).Nodup)
    (inside : ∀ i∈prev++todo,R i⊆C)
    (budget : shared w (prev.map (fun i => (R i).card)) (todo.map (fun i => (R i).card))=true)
    (initial : Placed R prev.toFinset) : Placed R (prev++todo).toFinset := by
  classical
  induction todo generalizing prev with
  | nil => simpa using initial
  | cons i rest ih =>
    let s := prev.toFinset
    have perm : (prev++i::rest).Perm ((i::prev)++rest) := List.perm_middle
    have next := perm.nodup_iff.mp nd
    have fresh : i∉s := by
      intro hi
      exact (List.nodup_cons.mp next).1 (List.mem_append_left _ (List.mem_toFinset.mp hi))
    have old (j) (hj:j∈s) := inside j (List.mem_append_left _ (List.mem_toFinset.mp hj))
    have xc := inside i (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨h,prevOk⟩ := initial
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp budget
    have amount := of_decide_eq_true step
    have estimate := blocked_bound R h s (R i) C width xc old
    have nodup := (List.nodup_append.mp nd).1
    rw [List.sum_toFinset _ nodup] at estimate
    simp only [List.map_map,Function.comp_def] at amount
    obtain ⟨z,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show (blocked R h s (R i)).card < (univ : Finset K).card by
        rw [card_univ,Fintype.card_fin]; exact estimate.trans_lt amount)
    let v := Function.update h i z
    have atOld (j) (hj:j∈s) : v j=h j := Function.update_of_ne (fun (e:j=i) => fresh (e ▸ hj)) _ _
    have atI : v i=z := by simp [v]
    have built : Placed R (i::prev).toFinset := by
      rw [List.toFinset_cons]
      refine ⟨v,fun a ha b hb ne => ?_⟩
      rcases mem_insert.mp ha with id|ao
      · subst a
        have bo := (mem_insert.mp hb).resolve_left ne.symm
        simpa only [atI,atOld _ bo] using disjoint_of_free R h s (R i) z free b bo
      rcases mem_insert.mp hb with id|bo
      · subst b
        simpa only [atOld _ ao,atI] using (disjoint_of_free R h s (R i) z free a ao).symm
      · simpa only [atOld _ ao,atOld _ bo] using prevOk a ao b bo ne
    have result := ih (i::prev) next (fun j hj => inside j (perm.mem_iff.mpr hj)) tail built
    simpa only [List.toFinset_eq_of_perm _ _ perm] using result

theorem from_shared (R : I → Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w) (ids : List I)
    (nd : ids.Nodup) (inside : ∀ i∈ids,R i⊆C)
    (budget : shared w [] (ids.map (fun i => (R i).card))=true) : Placed R ids.toFinset := by
  simpa using run R C w width ids [] (by simpa using nd) (by simpa using inside) budget
    ⟨fun _ => 0,by simp⟩
end ToroidalSide48Horizontal

namespace ToroidalSide48Counts

/-- The bound on the number of empty rows after the listed column sizes. -/
def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s => e*(48-s)/48) 48

/-- The only four paired partitions requiring a bound of fifteen in the ordered calculation. -/
def exceptional : List (List ℕ) := [[8,8,8,8,8,8],[8,8,8,12,12],[8,10,10,10,10],[12,12,12,12]]

/-- The 403 sorted paired partitions with ordered vacancy bound at least
fourteen, grouped by number of columns and size of the first column. -/
def fourteenLists : ℕ → ℕ → List (List ℕ)
  | 3, 16 => [[16,16,16]]
  | 4, 5 => [[5,12,15,16],[5,14,14,15]]
  | 4, 6 => [[6,10,12,20],[6,10,15,17],[6,10,16,16],[6,12,12,18],[6,12,13,17],[6,12,14,16],[6,12,15,15],[6,13,13,16],[6,14,14,14]]
  | 4, 7 => [[7,10,15,16],[7,12,12,17],[7,12,13,16],[7,12,14,15],[7,13,14,14]]
  | 4, 8 => [[8,8,12,20],[8,8,14,18],[8,8,16,16],[8,10,10,20],[8,10,12,18],[8,10,14,16],[8,10,15,15],[8,11,14,15],[8,12,12,16],[8,12,13,15],[8,12,14,14],[8,13,13,14]]
  | 4, 9 => [[9,10,12,17],[9,10,13,16],[9,11,12,16],[9,11,14,14],[9,12,12,15],[9,12,13,14],[9,13,13,13]]
  | 4, 10 => [[10,10,10,18],[10,10,11,17],[10,10,12,16],[10,10,13,15],[10,10,14,14],[10,11,11,16],[10,11,12,15],[10,12,12,14],[10,12,13,13]]
  | 4, 11 => [[11,11,11,15],[11,11,12,14],[11,12,12,13]]
  | 4, 12 => [[12,12,12,12]]
  | 5, 2 => [[2,6,12,12,16],[2,7,12,12,15],[2,8,8,12,18],[2,8,10,12,16],[2,8,12,12,14],[2,8,12,13,13],[2,9,12,12,13],[2,10,10,10,16],[2,10,10,11,15],[2,10,10,12,14],[2,10,12,12,12]]
  | 5, 3 => [[3,5,12,12,16],[3,6,10,12,17],[3,6,12,12,15],[3,8,10,12,15],[3,8,12,12,13],[3,9,12,12,12],[3,10,10,10,15],[3,10,10,12,13],[3,10,11,12,12]]
  | 5, 4 => [[4,8,12,12,12],[4,10,10,12,12],[4,11,11,11,11]]
  | 5, 5 => [[5,5,10,12,16],[5,5,10,14,14],[5,5,12,12,14],[5,5,12,13,13],[5,6,10,10,17],[5,6,10,12,15],[5,6,12,12,13],[5,7,7,14,15],[5,7,8,12,16],[5,7,8,14,14],[5,7,10,10,16],[5,7,10,12,14],[5,7,12,12,12],[5,8,8,12,15],[5,8,8,13,14],[5,8,10,10,15],[5,8,10,12,13],[5,8,11,12,12],[5,9,9,12,13],[5,9,10,12,12],[5,10,10,10,13],[5,10,10,11,12],[5,10,11,11,11]]
  | 5, 6 => [[6,6,6,10,20],[6,6,6,12,18],[6,6,6,13,17],[6,6,6,14,16],[6,6,6,15,15],[6,6,7,12,17],[6,6,7,13,16],[6,6,8,8,20],[6,6,8,10,18],[6,6,8,12,16],[6,6,8,13,15],[6,6,8,14,14],[6,6,9,10,17],[6,6,9,11,16],[6,6,9,12,15],[6,6,9,13,14],[6,6,10,10,16],[6,6,10,11,15],[6,6,10,12,14],[6,6,10,13,13],[6,6,11,11,14],[6,6,11,12,13],[6,6,12,12,12],[6,7,7,12,16],[6,7,7,14,14],[6,7,8,12,15],[6,7,8,13,14],[6,7,10,10,15],[6,7,10,12,13],[6,7,11,12,12],[6,8,8,8,18],[6,8,8,10,16],[6,8,8,11,15],[6,8,8,12,14],[6,8,8,13,13],[6,8,9,10,15],[6,8,9,11,14],[6,8,9,12,13],[6,8,10,10,14],[6,8,10,11,13],[6,8,10,12,12],[6,8,11,11,12],[6,9,9,12,12],[6,9,10,10,13],[6,9,10,11,12],[6,9,11,11,11],[6,10,10,10,12],[6,10,10,11,11]]
  | 5, 7 => [[7,7,7,10,17],[7,7,7,11,16],[7,7,7,12,15],[7,7,7,13,14],[7,7,8,10,16],[7,7,8,11,15],[7,7,8,12,14],[7,7,8,13,13],[7,7,9,10,15],[7,7,10,10,14],[7,7,10,12,12],[7,7,11,11,12],[7,8,8,10,15],[7,8,8,11,14],[7,8,8,12,13],[7,8,9,12,12],[7,8,10,10,13],[7,8,10,11,12],[7,8,11,11,11],[7,9,10,10,12],[7,9,10,11,11],[7,10,10,10,11]]
  | 5, 8 => [[8,8,8,8,16],[8,8,8,9,15],[8,8,8,10,14],[8,8,8,11,13],[8,8,8,12,12],[8,8,9,9,14],[8,8,9,10,13],[8,8,9,11,12],[8,8,10,10,12],[8,8,10,11,11],[8,9,9,9,13],[8,9,9,10,12],[8,9,9,11,11],[8,9,10,10,11],[8,10,10,10,10]]
  | 5, 9 => [[9,9,9,9,12],[9,9,9,10,11],[9,9,10,10,10]]
  | 6, 2 => [[2,2,8,12,12,12],[2,2,10,10,12,12],[2,5,5,12,12,12],[2,5,7,10,12,12],[2,5,8,8,12,13],[2,5,10,10,10,11],[2,6,6,10,12,12],[2,6,8,8,12,12],[2,6,8,10,10,12],[2,6,10,10,10,10],[2,7,7,7,10,15],[2,7,7,8,12,12],[2,7,7,10,10,12],[2,7,9,10,10,10],[2,8,8,8,8,14],[2,8,8,8,9,13],[2,8,8,8,10,12],[2,8,8,8,11,11],[2,8,8,9,9,12],[2,8,8,10,10,10]]
  | 6, 3 => [[3,3,6,12,12,12],[3,3,8,10,12,12],[3,3,10,10,10,12],[3,5,6,10,12,12],[3,5,8,8,12,12],[3,5,8,10,10,12],[3,5,10,10,10,10],[3,6,6,6,10,17],[3,6,6,6,12,15],[3,6,6,8,10,15],[3,6,6,9,12,12],[3,6,6,10,10,13],[3,6,6,10,11,12],[3,6,7,10,10,12],[3,6,8,8,8,15],[3,6,8,9,11,11],[3,6,8,10,10,11],[3,6,9,10,10,10],[3,7,8,10,10,10],[3,8,8,8,8,13],[3,8,8,8,9,12],[3,9,9,9,9,9]]
  | 6, 4 => [[4,4,4,12,12,12],[4,4,8,8,12,12],[4,5,5,10,12,12],[4,6,6,10,10,12],[4,6,8,8,11,11],[4,6,8,10,10,10],[4,7,7,7,7,16],[4,7,7,10,10,10],[4,7,8,8,8,13],[4,7,8,8,9,12],[4,8,8,8,8,12],[4,8,8,8,9,11]]
  | 6, 5 => [[5,5,5,5,12,16],[5,5,5,5,14,14],[5,5,5,7,12,14],[5,5,5,8,12,13],[5,5,5,9,12,12],[5,5,5,10,10,13],[5,5,5,10,11,12],[5,5,5,11,11,11],[5,5,6,8,12,12],[5,5,6,10,10,12],[5,5,7,7,10,14],[5,5,7,7,12,12],[5,5,7,10,10,11],[5,5,8,8,8,14],[5,5,8,8,10,12],[5,5,8,10,10,10],[5,6,6,6,10,15],[5,6,6,6,12,13],[5,6,6,7,12,12],[5,6,6,8,8,15],[5,6,6,8,10,13],[5,6,6,9,10,12],[5,6,6,10,10,11],[5,6,7,8,10,12],[5,6,7,10,10,10],[5,6,8,8,8,13],[5,6,8,9,10,10],[5,7,7,7,7,15],[5,7,7,7,8,14],[5,7,7,7,10,12],[5,7,7,7,11,11],[5,7,7,9,10,10],[5,7,8,8,8,12],[5,7,8,8,10,10],[5,8,8,8,8,11]]
  | 6, 6 => [[6,6,6,6,6,18],[6,6,6,6,7,17],[6,6,6,6,8,16],[6,6,6,6,9,15],[6,6,6,6,10,14],[6,6,6,6,11,13],[6,6,6,6,12,12],[6,6,6,7,7,16],[6,6,6,7,8,15],[6,6,6,7,10,13],[6,6,6,7,11,12],[6,6,6,8,8,14],[6,6,6,8,9,13],[6,6,6,8,10,12],[6,6,6,8,11,11],[6,6,6,9,9,12],[6,6,6,9,10,11],[6,6,6,10,10,10],[6,6,7,7,8,14],[6,6,7,7,10,12],[6,6,7,8,8,13],[6,6,7,8,10,11],[6,6,7,9,10,10],[6,6,8,8,8,12],[6,6,8,8,9,11],[6,6,8,8,10,10],[6,6,8,9,9,10],[6,6,9,9,9,9],[6,7,7,7,7,14],[6,7,7,7,8,13],[6,7,7,8,8,12],[6,7,7,8,10,10],[6,7,8,8,8,11],[6,8,8,8,8,10],[6,8,8,8,9,9]]
  | 6, 7 => [[7,7,7,7,7,13],[7,7,7,7,8,12],[7,7,7,7,9,11],[7,7,7,7,10,10],[7,7,7,8,8,11],[7,7,7,8,9,10],[7,7,7,9,9,9],[7,7,8,8,8,10],[7,7,8,8,9,9],[7,8,8,8,8,9]]
  | 6, 8 => [[8,8,8,8,8,8]]
  | 7, 2 => [[2,2,7,7,10,10,10],[2,2,8,8,8,8,12],[2,5,5,8,8,8,12],[2,5,7,7,7,10,10],[2,6,6,6,6,10,12],[2,6,6,6,8,10,10],[2,6,8,8,8,8,8],[2,7,7,7,7,7,11],[2,7,7,7,7,8,10],[2,7,7,7,8,8,9],[2,7,7,8,8,8,8]]
  | 7, 3 => [[3,3,6,6,6,12,12],[3,3,6,6,10,10,10],[3,5,6,6,6,10,12],[3,5,6,6,8,10,10],[3,5,8,8,8,8,8],[3,6,6,6,6,6,15],[3,6,6,6,6,9,12],[3,6,6,6,6,10,11],[3,6,6,6,7,10,10],[3,6,6,8,8,8,9],[3,6,7,8,8,8,8],[3,7,7,7,7,8,9],[3,7,7,7,8,8,8]]
  | 7, 4 => [[4,4,4,4,8,12,12],[4,4,4,8,8,8,12],[4,4,8,8,8,8,8],[4,5,5,5,5,12,12],[4,5,7,8,8,8,8],[4,6,6,6,6,10,10],[4,6,6,8,8,8,8],[4,7,7,7,7,7,9],[4,7,7,7,7,8,8]]
  | 7, 5 => [[5,5,5,5,5,10,13],[5,5,5,5,5,11,12],[5,5,5,5,6,10,12],[5,5,5,5,7,7,14],[5,5,5,5,7,10,11],[5,5,5,5,8,8,12],[5,5,5,5,8,10,10],[5,5,5,6,7,10,10],[5,5,5,7,7,7,12],[5,5,6,6,6,10,10],[5,5,6,8,8,8,8],[5,5,7,7,7,7,10],[5,6,6,6,6,6,13],[5,6,6,6,6,7,12],[5,6,6,6,6,9,10],[5,6,6,6,7,8,10],[5,6,6,7,8,8,8],[5,7,7,7,7,7,8]]
  | 7, 6 => [[6,6,6,6,6,6,12],[6,6,6,6,6,7,11],[6,6,6,6,6,8,10],[6,6,6,6,6,9,9],[6,6,6,6,7,7,10],[6,6,6,6,8,8,8],[6,6,6,7,7,8,8],[6,6,7,7,7,7,8],[6,7,7,7,7,7,7]]
  | 8, 2 => [[2,4,7,7,7,7,7,7],[2,6,6,6,6,6,6,10]]
  | 8, 3 => [[3,3,6,6,6,6,6,12],[3,5,6,6,6,6,6,10],[3,6,6,6,6,6,6,9]]
  | 8, 4 => [[4,4,4,4,4,4,12,12],[4,4,4,4,4,8,8,12],[4,4,4,4,8,8,8,8]]
  | 8, 5 => [[5,5,5,5,5,5,5,13],[5,5,5,5,5,5,6,12],[5,5,5,5,5,5,7,11],[5,5,5,5,5,5,8,10],[5,5,5,5,5,6,7,10],[5,5,5,5,7,7,7,7],[5,6,6,6,6,6,6,7]]
  | 8, 6 => [[6,6,6,6,6,6,6,6]]
  | 9, 3 => [[3,3,6,6,6,6,6,6,6]]
  | 9, 4 => [[4,4,4,4,4,4,4,8,12],[4,4,4,4,4,4,8,8,8]]
  | 9, 5 => [[5,5,5,5,5,5,5,5,8],[5,5,5,5,5,5,5,6,7]]
  | 10, 4 => [[4,4,4,4,4,4,4,4,4,12],[4,4,4,4,4,4,4,4,8,8]]
  | 11, 4 => [[4,4,4,4,4,4,4,4,4,4,8]]
  | 12, 4 => [[4,4,4,4,4,4,4,4,4,4,4,4]]
  | _, _ => []

def fourteen (c : List ℕ) : Prop := c∈fourteenLists c.length (c.headD 0)
instance (c : List ℕ) : Decidable (fourteen c) := inferInstanceAs (Decidable (c∈fourteenLists c.length (c.headD 0)))

private def rankOrders : ℕ → List (List ℕ)
  | 3 => [[0,1,2]]
  | 4 => [[0,3,2,1],[2,3,0,1],[0,1,3,2],[1,2,0,3],[0,3,1,2],[0,2,3,1],[1,2,3,0]]
  | 5 => [[1,3,4,0,2],[2,4,0,1,3],[0,4,3,2,1],[1,4,2,0,3],[1,4,0,3,2],[1,3,4,2,0],[4,2,3,0,1],[2,4,1,3,0],[3,4,0,1,2],[0,4,3,1,2],[2,4,1,0,3],[3,4,1,0,2],[1,3,0,4,2],[0,3,1,2,4],[0,3,2,4,1],[0,4,1,2,3],[0,4,2,1,3],[1,2,0,3,4],[1,4,3,0,2],[2,3,4,1,0]]
  | 6 => [[5,3,4,1,0,2],[5,2,0,3,1,4],[4,2,5,3,0,1],[5,0,4,1,2,3],[3,4,1,5,2,0],[5,2,0,1,3,4],[4,5,0,2,3,1],[1,2,3,5,0,4],[3,4,0,2,1,5],[4,5,2,0,1,3],[1,2,3,5,4,0],[4,3,2,1,0,5],[5,3,1,0,2,4],[0,5,3,2,1,4],[0,5,2,3,4,1],[1,5,0,4,3,2],[4,5,2,1,3,0],[5,1,2,3,0,4],[4,2,3,5,1,0],[0,3,1,4,2,5],[2,4,5,1,3,0],[3,5,0,4,1,2],[4,5,0,2,1,3],[5,2,4,3,1,0],[0,2,4,1,5,3],[4,2,1,5,0,3],[0,1,5,3,2,4],[1,0,2,5,3,4],[1,2,4,3,0,5],[1,2,4,5,3,0],[1,4,2,0,3,5],[1,5,3,0,2,4],[1,5,3,4,0,2],[2,3,0,4,1,5],[2,4,3,1,0,5],[2,5,3,1,0,4],[3,4,2,5,0,1],[3,4,2,5,1,0],[5,1,2,4,0,3],[5,2,3,0,1,4]]
  | 7 => [[6,5,3,4,1,0,2],[6,4,0,5,2,3,1],[1,5,3,6,4,2,0],[2,3,6,0,4,1,5],[5,1,6,4,2,0,3],[6,2,3,4,5,0,1],[6,4,5,2,1,3,0],[0,6,5,4,3,2,1],[0,5,2,3,4,1,6],[5,6,4,2,3,1,0],[6,2,3,4,0,1,5],[6,3,4,5,1,2,0],[4,2,3,0,1,5,6],[4,6,1,0,2,3,5],[6,1,3,0,4,5,2],[1,2,3,5,4,0,6],[2,3,5,6,4,0,1],[3,1,6,4,2,5,0],[2,1,0,5,3,4,6],[0,3,4,1,6,2,5],[1,2,6,4,5,3,0],[1,6,5,2,0,3,4],[2,3,4,0,5,1,6],[3,5,1,6,2,0,4],[4,1,3,0,5,6,2],[6,5,1,3,2,4,0],[0,2,5,4,1,3,6],[1,2,3,4,6,0,5],[1,2,4,5,0,3,6],[3,6,0,4,5,2,1]]
  | 8 => [[6,2,7,0,5,4,1,3],[6,7,2,0,3,5,4,1],[6,3,5,7,1,2,0,4],[7,1,4,2,5,6,3,0],[7,5,3,0,6,4,1,2],[6,2,7,3,4,5,0,1],[7,2,3,4,5,0,1,6],[2,7,5,1,6,3,4,0],[4,5,6,7,2,1,3,0],[6,1,5,7,2,4,3,0],[2,3,4,6,7,1,5,0],[4,5,6,0,1,2,3,7],[2,3,4,5,6,0,1,7],[1,2,3,7,4,6,0,5],[2,5,0,7,4,3,6,1],[7,4,0,5,6,2,1,3],[2,3,4,0,1,6,7,5],[2,3,4,0,7,5,1,6],[2,3,5,4,1,6,0,7]]
  | 9 => [[2,8,6,3,7,5,1,4,0],[8,4,7,5,6,2,1,0,3],[6,3,7,0,1,8,4,5,2],[6,7,8,2,0,3,4,5,1],[6,7,5,8,3,1,2,4,0],[7,8,1,2,6,5,0,3,4],[3,4,5,8,6,7,2,0,1],[2,1,7,0,5,6,4,8,3]]
  | 10 => [[9,2,8,5,0,6,7,1,3,4],[7,5,2,8,3,9,6,0,4,1],[8,3,0,9,5,2,7,4,6,1],[9,3,7,5,8,6,4,0,1,2],[1,2,3,4,5,6,7,8,0,9],[1,2,3,4,5,6,7,8,9,0]]
  | 11 => [[9,7,8,0,1,5,10,6,2,3,4],[9,6,2,10,3,0,7,8,1,4,5]]
  | 12 => [[10,8,0,1,2,3,4,5,9,11,6,7],[0,2,3,6,5,8,1,10,9,4,11,7]]
  | 13 => [[6,5,11,0,3,4,1,7,2,12,9,10,8]]
  | 14 => [[1,9,12,10,2,7,8,13,0,11,6,4,5,3]]
  | 15 => [[0,2,1,10,12,9,7,4,6,5,13,11,14,8,3]]
  | 16 => [[0,15,5,4,8,9,7,2,6,3,11,12,1,14,13,10]]
  | 17 => [[0,1,15,5,2,16,9,7,10,3,11,14,8,13,4,6,12]]
  | 18 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]]
  | 19 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]]
  | _ => []

def colLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,total => if total=0 then [[]] else []
  | n+1,low,total => (List.range (total/(n+1)+1-low)).flatMap (fun k =>
      (colLists n (low+k) (total-(low+k))).map ((low+k)::·))

theorem under (c : List ℕ) (a : ℕ) (le : ∀k∈c,a ≤ k) : a*c.length ≤ c.sum := by
  induction c with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun k h => le k (by simp [h]))
    have head := le x (by simp)
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

theorem col_mem (c : List ℕ) (low : ℕ) (order : c.Pairwise (·≤·))
    (parts : ∀s∈c,low ≤ s) : c∈colLists c.length low c.sum := by
  induction c generalizing low with
  | nil => simp [colLists]
  | cons x xs ih =>
    have lb := parts x (by simp)
    have ⟨gt,sorted⟩ := List.pairwise_cons.mp order
    have top : x≤(x+xs.sum)/(xs.length+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have h:=under xs x gt
      simp only [Nat.mul_add,Nat.mul_one]
      omega)
    simp only [List.length_cons,List.sum_cons,colLists,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨x-low,by omega,xs,?_,by rw [show low+(x-low)=x by omega]⟩
    rw [show low+(x-low)=x by omega,Nat.add_sub_cancel_left]
    exact ih x sorted gt


theorem splitColumn {n low total : ℕ} {p : List ℕ → Bool}
    (ok : ∀k, k < total/(n+1)+1-low →
      ((colLists n (low+k) (total-(low+k))).all (fun tail => p ((low+k)::tail)))=true) :
    ((colLists (n+1) low total).all p)=true := by
  rw [colLists]
  simp only [List.all_flatMap,List.all_map,Function.comp_def]
  exact List.all_eq_true.mpr (fun k hk => ok k (List.mem_range.mp hk))


private def classOK (c : List ℕ) : Bool :=
  decide (bound c.reverse ≤ 13) || (decide (fourteen c) || (rankOrders c.length).any (fun ix =>
    let o := ix.map (fun i=>(getElem? c i).getD 0)
    decide (bound o ≤ 13) && decide (o.Perm c)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth0 : ((colLists 0 2 48).all (fun tail=>classOK (tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth1 : ((colLists 1 2 48).all (fun tail=>classOK (tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth2 : ((colLists 2 2 48).all (fun tail=>classOK (tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_3 : ((colLists 2 3 45).all (fun tail=>classOK (3::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_4 : ((colLists 2 4 44).all (fun tail=>classOK (4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_5 : ((colLists 2 5 43).all (fun tail=>classOK (5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_6 : ((colLists 2 6 42).all (fun tail=>classOK (6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_7 : ((colLists 2 7 41).all (fun tail=>classOK (7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_8 : ((colLists 2 8 40).all (fun tail=>classOK (8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_9 : ((colLists 2 9 39).all (fun tail=>classOK (9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_10 : ((colLists 2 10 38).all (fun tail=>classOK (10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_12 : ((colLists 2 12 36).all (fun tail=>classOK (12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_13 : ((colLists 2 13 35).all (fun tail=>classOK (13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_14 : ((colLists 2 14 34).all (fun tail=>classOK (14::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_15 : ((colLists 2 15 33).all (fun tail=>classOK (15::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3_16 : ((colLists 2 16 32).all (fun tail=>classOK (16::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth3 : ((colLists 3 2 48).all (fun tail=>classOK (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<15 at hk
  interval_cases k
  · decide +kernel
  · exact classWidth3_3
  · exact classWidth3_4
  · exact classWidth3_5
  · exact classWidth3_6
  · exact classWidth3_7
  · exact classWidth3_8
  · exact classWidth3_9
  · exact classWidth3_10
  · decide +kernel
  · exact classWidth3_12
  · exact classWidth3_13
  · exact classWidth3_14
  · exact classWidth3_15
  · exact classWidth3_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_3 : ((colLists 2 3 43).all (fun tail=>classOK (2::3::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_4 : ((colLists 2 4 42).all (fun tail=>classOK (2::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_5 : ((colLists 2 5 41).all (fun tail=>classOK (2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_6 : ((colLists 2 6 40).all (fun tail=>classOK (2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_7 : ((colLists 2 7 39).all (fun tail=>classOK (2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_8 : ((colLists 2 8 38).all (fun tail=>classOK (2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_9 : ((colLists 2 9 37).all (fun tail=>classOK (2::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_11 : ((colLists 2 11 35).all (fun tail=>classOK (2::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_12 : ((colLists 2 12 34).all (fun tail=>classOK (2::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_13 : ((colLists 2 13 33).all (fun tail=>classOK (2::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_14 : ((colLists 2 14 32).all (fun tail=>classOK (2::14::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2_15 : ((colLists 2 15 31).all (fun tail=>classOK (2::15::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_2 : ((colLists 3 2 46).all (fun tail=>classOK (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<14 at hk
  interval_cases k
  · decide +kernel
  · exact classWidth4_2_3
  · exact classWidth4_2_4
  · exact classWidth4_2_5
  · exact classWidth4_2_6
  · exact classWidth4_2_7
  · exact classWidth4_2_8
  · exact classWidth4_2_9
  · decide +kernel
  · exact classWidth4_2_11
  · exact classWidth4_2_12
  · exact classWidth4_2_13
  · exact classWidth4_2_14
  · exact classWidth4_2_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3_4 : ((colLists 2 4 41).all (fun tail=>classOK (3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3_5 : ((colLists 2 5 40).all (fun tail=>classOK (3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3_6 : ((colLists 2 6 39).all (fun tail=>classOK (3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3_7 : ((colLists 2 7 38).all (fun tail=>classOK (3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3_9 : ((colLists 2 9 36).all (fun tail=>classOK (3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3_10 : ((colLists 2 10 35).all (fun tail=>classOK (3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3_11 : ((colLists 2 11 34).all (fun tail=>classOK (3::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3_12 : ((colLists 2 12 33).all (fun tail=>classOK (3::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3_13 : ((colLists 2 13 32).all (fun tail=>classOK (3::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3_14 : ((colLists 2 14 31).all (fun tail=>classOK (3::14::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3_15 : ((colLists 2 15 30).all (fun tail=>classOK (3::15::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_3 : ((colLists 3 3 45).all (fun tail=>classOK (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<13 at hk
  interval_cases k
  · decide +kernel
  · exact classWidth4_3_4
  · exact classWidth4_3_5
  · exact classWidth4_3_6
  · exact classWidth4_3_7
  · decide +kernel
  · exact classWidth4_3_9
  · exact classWidth4_3_10
  · exact classWidth4_3_11
  · exact classWidth4_3_12
  · exact classWidth4_3_13
  · exact classWidth4_3_14
  · exact classWidth4_3_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_4_5 : ((colLists 2 5 39).all (fun tail=>classOK (4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_4_6 : ((colLists 2 6 38).all (fun tail=>classOK (4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_4_8 : ((colLists 2 8 36).all (fun tail=>classOK (4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_4_9 : ((colLists 2 9 35).all (fun tail=>classOK (4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_4_10 : ((colLists 2 10 34).all (fun tail=>classOK (4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_4_11 : ((colLists 2 11 33).all (fun tail=>classOK (4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_4_12 : ((colLists 2 12 32).all (fun tail=>classOK (4::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_4_13 : ((colLists 2 13 31).all (fun tail=>classOK (4::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_4_14 : ((colLists 2 14 30).all (fun tail=>classOK (4::14::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_4 : ((colLists 3 4 44).all (fun tail=>classOK (4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<11 at hk
  interval_cases k
  · decide +kernel
  · exact classWidth4_4_5
  · exact classWidth4_4_6
  · decide +kernel
  · exact classWidth4_4_8
  · exact classWidth4_4_9
  · exact classWidth4_4_10
  · exact classWidth4_4_11
  · exact classWidth4_4_12
  · exact classWidth4_4_13
  · exact classWidth4_4_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_5_7 : ((colLists 2 7 36).all (fun tail=>classOK (5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_5_8 : ((colLists 2 8 35).all (fun tail=>classOK (5::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_5_9 : ((colLists 2 9 34).all (fun tail=>classOK (5::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_5_10 : ((colLists 2 10 33).all (fun tail=>classOK (5::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_5_11 : ((colLists 2 11 32).all (fun tail=>classOK (5::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_5_12 : ((colLists 2 12 31).all (fun tail=>classOK (5::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_5_13 : ((colLists 2 13 30).all (fun tail=>classOK (5::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_5 : ((colLists 3 5 43).all (fun tail=>classOK (5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<10 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact classWidth4_5_7
  · exact classWidth4_5_8
  · exact classWidth4_5_9
  · exact classWidth4_5_10
  · exact classWidth4_5_11
  · exact classWidth4_5_12
  · exact classWidth4_5_13
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_6_8 : ((colLists 2 8 34).all (fun tail=>classOK (6::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_6_9 : ((colLists 2 9 33).all (fun tail=>classOK (6::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_6_10 : ((colLists 2 10 32).all (fun tail=>classOK (6::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_6_12 : ((colLists 2 12 30).all (fun tail=>classOK (6::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_6_13 : ((colLists 2 13 29).all (fun tail=>classOK (6::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_6 : ((colLists 3 6 42).all (fun tail=>classOK (6::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact classWidth4_6_8
  · exact classWidth4_6_9
  · exact classWidth4_6_10
  · decide +kernel
  · exact classWidth4_6_12
  · exact classWidth4_6_13
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_7_10 : ((colLists 2 10 31).all (fun tail=>classOK (7::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_7_11 : ((colLists 2 11 30).all (fun tail=>classOK (7::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_7_12 : ((colLists 2 12 29).all (fun tail=>classOK (7::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_7 : ((colLists 3 7 41).all (fun tail=>classOK (7::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact classWidth4_7_10
  · exact classWidth4_7_11
  · exact classWidth4_7_12
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_9 : ((colLists 3 9 39).all (fun tail=>classOK (9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_10 : ((colLists 3 10 38).all (fun tail=>classOK (10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_11 : ((colLists 3 11 37).all (fun tail=>classOK (11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4_12 : ((colLists 3 12 36).all (fun tail=>classOK (12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth4 : ((colLists 4 2 48).all (fun tail=>classOK (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<11 at hk
  interval_cases k
  · exact classWidth4_2
  · exact classWidth4_3
  · exact classWidth4_4
  · exact classWidth4_5
  · exact classWidth4_6
  · exact classWidth4_7
  · decide +kernel
  · exact classWidth4_9
  · exact classWidth4_10
  · exact classWidth4_11
  · exact classWidth4_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2_3 : ((colLists 2 3 41).all (fun tail=>classOK (2::2::3::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2_4 : ((colLists 2 4 40).all (fun tail=>classOK (2::2::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2_5 : ((colLists 2 5 39).all (fun tail=>classOK (2::2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2_6 : ((colLists 2 6 38).all (fun tail=>classOK (2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2_7 : ((colLists 2 7 37).all (fun tail=>classOK (2::2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2_8 : ((colLists 2 8 36).all (fun tail=>classOK (2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2_10 : ((colLists 2 10 34).all (fun tail=>classOK (2::2::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2_11 : ((colLists 2 11 33).all (fun tail=>classOK (2::2::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2_12 : ((colLists 2 12 32).all (fun tail=>classOK (2::2::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2_13 : ((colLists 2 13 31).all (fun tail=>classOK (2::2::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2_14 : ((colLists 2 14 30).all (fun tail=>classOK (2::2::14::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_2 : ((colLists 3 2 44).all (fun tail=>classOK (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<13 at hk
  interval_cases k
  · decide +kernel
  · exact classWidth5_2_2_3
  · exact classWidth5_2_2_4
  · exact classWidth5_2_2_5
  · exact classWidth5_2_2_6
  · exact classWidth5_2_2_7
  · exact classWidth5_2_2_8
  · decide +kernel
  · exact classWidth5_2_2_10
  · exact classWidth5_2_2_11
  · exact classWidth5_2_2_12
  · exact classWidth5_2_2_13
  · exact classWidth5_2_2_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_3_4 : ((colLists 2 4 39).all (fun tail=>classOK (2::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_3_5 : ((colLists 2 5 38).all (fun tail=>classOK (2::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_3_6 : ((colLists 2 6 37).all (fun tail=>classOK (2::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_3_8 : ((colLists 2 8 35).all (fun tail=>classOK (2::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_3_9 : ((colLists 2 9 34).all (fun tail=>classOK (2::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_3_10 : ((colLists 2 10 33).all (fun tail=>classOK (2::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_3_11 : ((colLists 2 11 32).all (fun tail=>classOK (2::3::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_3_12 : ((colLists 2 12 31).all (fun tail=>classOK (2::3::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_3_13 : ((colLists 2 13 30).all (fun tail=>classOK (2::3::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_3_14 : ((colLists 2 14 29).all (fun tail=>classOK (2::3::14::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_3 : ((colLists 3 3 43).all (fun tail=>classOK (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<12 at hk
  interval_cases k
  · decide +kernel
  · exact classWidth5_2_3_4
  · exact classWidth5_2_3_5
  · exact classWidth5_2_3_6
  · decide +kernel
  · exact classWidth5_2_3_8
  · exact classWidth5_2_3_9
  · exact classWidth5_2_3_10
  · exact classWidth5_2_3_11
  · exact classWidth5_2_3_12
  · exact classWidth5_2_3_13
  · exact classWidth5_2_3_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_4_6 : ((colLists 2 6 36).all (fun tail=>classOK (2::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_4_7 : ((colLists 2 7 35).all (fun tail=>classOK (2::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_4_8 : ((colLists 2 8 34).all (fun tail=>classOK (2::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_4_9 : ((colLists 2 9 33).all (fun tail=>classOK (2::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_4_10 : ((colLists 2 10 32).all (fun tail=>classOK (2::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_4_11 : ((colLists 2 11 31).all (fun tail=>classOK (2::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_4_12 : ((colLists 2 12 30).all (fun tail=>classOK (2::4::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_4_13 : ((colLists 2 13 29).all (fun tail=>classOK (2::4::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_4_14 : ((colLists 2 14 28).all (fun tail=>classOK (2::4::14::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_4 : ((colLists 3 4 42).all (fun tail=>classOK (2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<11 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact classWidth5_2_4_6
  · exact classWidth5_2_4_7
  · exact classWidth5_2_4_8
  · exact classWidth5_2_4_9
  · exact classWidth5_2_4_10
  · exact classWidth5_2_4_11
  · exact classWidth5_2_4_12
  · exact classWidth5_2_4_13
  · exact classWidth5_2_4_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_5_7 : ((colLists 2 7 34).all (fun tail=>classOK (2::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_5_8 : ((colLists 2 8 33).all (fun tail=>classOK (2::5::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_5_9 : ((colLists 2 9 32).all (fun tail=>classOK (2::5::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_5_10 : ((colLists 2 10 31).all (fun tail=>classOK (2::5::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_5_11 : ((colLists 2 11 30).all (fun tail=>classOK (2::5::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_5_13 : ((colLists 2 13 28).all (fun tail=>classOK (2::5::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_5 : ((colLists 3 5 41).all (fun tail=>classOK (2::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact classWidth5_2_5_7
  · exact classWidth5_2_5_8
  · exact classWidth5_2_5_9
  · exact classWidth5_2_5_10
  · exact classWidth5_2_5_11
  · decide +kernel
  · exact classWidth5_2_5_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_6_8 : ((colLists 2 8 32).all (fun tail=>classOK (2::6::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_6_10 : ((colLists 2 10 30).all (fun tail=>classOK (2::6::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_6_11 : ((colLists 2 11 29).all (fun tail=>classOK (2::6::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_6_12 : ((colLists 2 12 28).all (fun tail=>classOK (2::6::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_6 : ((colLists 3 6 40).all (fun tail=>classOK (2::6::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact classWidth5_2_6_8
  · decide +kernel
  · exact classWidth5_2_6_10
  · exact classWidth5_2_6_11
  · exact classWidth5_2_6_12
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_7_11 : ((colLists 2 11 28).all (fun tail=>classOK (2::7::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_7_12 : ((colLists 2 12 27).all (fun tail=>classOK (2::7::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_7_13 : ((colLists 2 13 26).all (fun tail=>classOK (2::7::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_7 : ((colLists 3 7 39).all (fun tail=>classOK (2::7::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact classWidth5_2_7_11
  · exact classWidth5_2_7_12
  · exact classWidth5_2_7_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_9 : ((colLists 3 9 37).all (fun tail=>classOK (2::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2_10 : ((colLists 3 10 36).all (fun tail=>classOK (2::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_2 : ((colLists 4 2 46).all (fun tail=>classOK (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<10 at hk
  interval_cases k
  · exact classWidth5_2_2
  · exact classWidth5_2_3
  · exact classWidth5_2_4
  · exact classWidth5_2_5
  · exact classWidth5_2_6
  · exact classWidth5_2_7
  · decide +kernel
  · exact classWidth5_2_9
  · exact classWidth5_2_10
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_3_4 : ((colLists 2 4 38).all (fun tail=>classOK (3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_3_5 : ((colLists 2 5 37).all (fun tail=>classOK (3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_3_7 : ((colLists 2 7 35).all (fun tail=>classOK (3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_3_8 : ((colLists 2 8 34).all (fun tail=>classOK (3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_3_9 : ((colLists 2 9 33).all (fun tail=>classOK (3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_3_10 : ((colLists 2 10 32).all (fun tail=>classOK (3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_3_11 : ((colLists 2 11 31).all (fun tail=>classOK (3::3::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_3_12 : ((colLists 2 12 30).all (fun tail=>classOK (3::3::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_3_13 : ((colLists 2 13 29).all (fun tail=>classOK (3::3::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_3_14 : ((colLists 2 14 28).all (fun tail=>classOK (3::3::14::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_3 : ((colLists 3 3 42).all (fun tail=>classOK (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<12 at hk
  interval_cases k
  · decide +kernel
  · exact classWidth5_3_3_4
  · exact classWidth5_3_3_5
  · decide +kernel
  · exact classWidth5_3_3_7
  · exact classWidth5_3_3_8
  · exact classWidth5_3_3_9
  · exact classWidth5_3_3_10
  · exact classWidth5_3_3_11
  · exact classWidth5_3_3_12
  · exact classWidth5_3_3_13
  · exact classWidth5_3_3_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_4_6 : ((colLists 2 6 35).all (fun tail=>classOK (3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_4_7 : ((colLists 2 7 34).all (fun tail=>classOK (3::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_4_8 : ((colLists 2 8 33).all (fun tail=>classOK (3::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_4_9 : ((colLists 2 9 32).all (fun tail=>classOK (3::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_4_10 : ((colLists 2 10 31).all (fun tail=>classOK (3::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_4_11 : ((colLists 2 11 30).all (fun tail=>classOK (3::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_4_12 : ((colLists 2 12 29).all (fun tail=>classOK (3::4::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_4_13 : ((colLists 2 13 28).all (fun tail=>classOK (3::4::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_4 : ((colLists 3 4 41).all (fun tail=>classOK (3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<10 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact classWidth5_3_4_6
  · exact classWidth5_3_4_7
  · exact classWidth5_3_4_8
  · exact classWidth5_3_4_9
  · exact classWidth5_3_4_10
  · exact classWidth5_3_4_11
  · exact classWidth5_3_4_12
  · exact classWidth5_3_4_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_5_7 : ((colLists 2 7 33).all (fun tail=>classOK (3::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_5_8 : ((colLists 2 8 32).all (fun tail=>classOK (3::5::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_5_9 : ((colLists 2 9 31).all (fun tail=>classOK (3::5::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_5_10 : ((colLists 2 10 30).all (fun tail=>classOK (3::5::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_5_12 : ((colLists 2 12 28).all (fun tail=>classOK (3::5::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_5 : ((colLists 3 5 40).all (fun tail=>classOK (3::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact classWidth5_3_5_7
  · exact classWidth5_3_5_8
  · exact classWidth5_3_5_9
  · exact classWidth5_3_5_10
  · decide +kernel
  · exact classWidth5_3_5_12
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_6_9 : ((colLists 2 9 30).all (fun tail=>classOK (3::6::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_6_10 : ((colLists 2 10 29).all (fun tail=>classOK (3::6::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_6_11 : ((colLists 2 11 28).all (fun tail=>classOK (3::6::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_6_12 : ((colLists 2 12 27).all (fun tail=>classOK (3::6::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_6 : ((colLists 3 6 39).all (fun tail=>classOK (3::6::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact classWidth5_3_6_9
  · exact classWidth5_3_6_10
  · exact classWidth5_3_6_11
  · exact classWidth5_3_6_12
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_7_11 : ((colLists 2 11 27).all (fun tail=>classOK (3::7::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_7 : ((colLists 3 7 38).all (fun tail=>classOK (3::7::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact classWidth5_3_7_11
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3_9 : ((colLists 3 9 36).all (fun tail=>classOK (3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_3 : ((colLists 4 3 45).all (fun tail=>classOK (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · exact classWidth5_3_3
  · exact classWidth5_3_4
  · exact classWidth5_3_5
  · exact classWidth5_3_6
  · exact classWidth5_3_7
  · decide +kernel
  · exact classWidth5_3_9
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_4_6 : ((colLists 2 6 34).all (fun tail=>classOK (4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_4_7 : ((colLists 2 7 33).all (fun tail=>classOK (4::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_4_8 : ((colLists 2 8 32).all (fun tail=>classOK (4::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_4_9 : ((colLists 2 9 31).all (fun tail=>classOK (4::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_4_10 : ((colLists 2 10 30).all (fun tail=>classOK (4::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_4_11 : ((colLists 2 11 29).all (fun tail=>classOK (4::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_4_12 : ((colLists 2 12 28).all (fun tail=>classOK (4::4::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_4 : ((colLists 3 4 40).all (fun tail=>classOK (4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<10 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact classWidth5_4_4_6
  · exact classWidth5_4_4_7
  · exact classWidth5_4_4_8
  · exact classWidth5_4_4_9
  · exact classWidth5_4_4_10
  · exact classWidth5_4_4_11
  · exact classWidth5_4_4_12
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_5_7 : ((colLists 2 7 32).all (fun tail=>classOK (4::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_5_8 : ((colLists 2 8 31).all (fun tail=>classOK (4::5::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_5_9 : ((colLists 2 9 30).all (fun tail=>classOK (4::5::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_5_11 : ((colLists 2 11 28).all (fun tail=>classOK (4::5::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_5_12 : ((colLists 2 12 27).all (fun tail=>classOK (4::5::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_5 : ((colLists 3 5 39).all (fun tail=>classOK (4::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact classWidth5_4_5_7
  · exact classWidth5_4_5_8
  · exact classWidth5_4_5_9
  · decide +kernel
  · exact classWidth5_4_5_11
  · exact classWidth5_4_5_12
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_6_9 : ((colLists 2 9 29).all (fun tail=>classOK (4::6::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_6_10 : ((colLists 2 10 28).all (fun tail=>classOK (4::6::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_6_11 : ((colLists 2 11 27).all (fun tail=>classOK (4::6::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_6 : ((colLists 3 6 38).all (fun tail=>classOK (4::6::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact classWidth5_4_6_9
  · exact classWidth5_4_6_10
  · exact classWidth5_4_6_11
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_8 : ((colLists 3 8 36).all (fun tail=>classOK (4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_9 : ((colLists 3 9 35).all (fun tail=>classOK (4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_10 : ((colLists 3 10 34).all (fun tail=>classOK (4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4_11 : ((colLists 3 11 33).all (fun tail=>classOK (4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_4 : ((colLists 4 4 44).all (fun tail=>classOK (4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact classWidth5_4_4
  · exact classWidth5_4_5
  · exact classWidth5_4_6
  · decide +kernel
  · exact classWidth5_4_8
  · exact classWidth5_4_9
  · exact classWidth5_4_10
  · exact classWidth5_4_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_5_7 : ((colLists 2 7 31).all (fun tail=>classOK (5::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_5_8 : ((colLists 2 8 30).all (fun tail=>classOK (5::5::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_5_10 : ((colLists 2 10 28).all (fun tail=>classOK (5::5::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_5_11 : ((colLists 2 11 27).all (fun tail=>classOK (5::5::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_5_12 : ((colLists 2 12 26).all (fun tail=>classOK (5::5::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_5 : ((colLists 3 5 38).all (fun tail=>classOK (5::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact classWidth5_5_5_7
  · exact classWidth5_5_5_8
  · decide +kernel
  · exact classWidth5_5_5_10
  · exact classWidth5_5_5_11
  · exact classWidth5_5_5_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_6_9 : ((colLists 2 9 28).all (fun tail=>classOK (5::6::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_6_11 : ((colLists 2 11 26).all (fun tail=>classOK (5::6::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_6_12 : ((colLists 2 12 25).all (fun tail=>classOK (5::6::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_6 : ((colLists 3 6 37).all (fun tail=>classOK (5::6::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact classWidth5_5_6_9
  · decide +kernel
  · exact classWidth5_5_6_11
  · exact classWidth5_5_6_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_8 : ((colLists 3 8 35).all (fun tail=>classOK (5::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5_9 : ((colLists 3 9 34).all (fun tail=>classOK (5::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_5 : ((colLists 4 5 43).all (fun tail=>classOK (5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact classWidth5_5_5
  · exact classWidth5_5_6
  · decide +kernel
  · exact classWidth5_5_8
  · exact classWidth5_5_9
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_6_6_10 : ((colLists 2 10 26).all (fun tail=>classOK (6::6::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_6_6_11 : ((colLists 2 11 25).all (fun tail=>classOK (6::6::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_6_6_12 : ((colLists 2 12 24).all (fun tail=>classOK (6::6::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_6_6 : ((colLists 3 6 36).all (fun tail=>classOK (6::6::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact classWidth5_6_6_10
  · exact classWidth5_6_6_11
  · exact classWidth5_6_6_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_6_8 : ((colLists 3 8 34).all (fun tail=>classOK (6::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_6_9 : ((colLists 3 9 33).all (fun tail=>classOK (6::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_6 : ((colLists 4 6 42).all (fun tail=>classOK (6::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact classWidth5_6_6
  · decide +kernel
  · exact classWidth5_6_8
  · exact classWidth5_6_9
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_7_8 : ((colLists 3 8 33).all (fun tail=>classOK (7::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5_7 : ((colLists 4 7 41).all (fun tail=>classOK (7::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · exact classWidth5_7_8
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem classWidth5 : ((colLists 5 2 48).all (fun tail=>classOK (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact classWidth5_2
  · exact classWidth5_3
  · exact classWidth5_4
  · exact classWidth5_5
  · exact classWidth5_6
  · exact classWidth5_7
  · decide +kernel
  · decide +kernel

private theorem rangeChecked (w : ℕ) (width : w ≤ 5) :
    ((colLists w 2 48).all classOK)=true := by
  interval_cases w
  · exact classWidth0
  · exact classWidth1
  · exact classWidth2
  · exact classWidth3
  · exact classWidth4
  · exact classWidth5

theorem classify_hard (c : List ℕ) (mass : c.sum=48) (parts : ∀k∈c,2 ≤ k)
    (width : c.length ≤ 5) (hard : ∀ o : List ℕ,o.Perm c → 14 ≤ bound o) :
    ∃q : List ℕ,q.Perm c ∧ fourteen q := by
  let q := c.mergeSort (fun a b=>decide (a ≤ b))
  have perm : q.Perm c := List.mergeSort_perm _ _
  have order : q.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) c
  have small (a : ℕ) (ha : a∈q) : 2 ≤ a := parts a (perm.mem_iff.mp ha)
  have known : q∈colLists q.length 2 48 := (perm.sum_eq.trans mass) ▸ col_mem q 2 order small
  have lower := under c 2 parts
  have test := List.all_eq_true.mp (rangeChecked q.length (show q.length ≤ 5 by rw [perm.length_eq]; exact width)) q known
  rcases Bool.or_eq_true_iff.mp test with rev|more
  · have lower := hard q.reverse ((List.reverse_perm q).trans perm)
    have upper := of_decide_eq_true rev
    omega
  rcases Bool.or_eq_true_iff.mp more with listed|hint
  · exact ⟨q,perm,of_decide_eq_true listed⟩
  · obtain ⟨ix,_,ok⟩ := List.any_eq_true.mp hint
    obtain ⟨yes,op⟩ := Bool.and_eq_true_iff.mp ok
    have upper := of_decide_eq_true yes
    have lower := hard _ ((of_decide_eq_true op).trans perm)
    omega

end ToroidalSide48Counts


namespace ToroidalSide48Layers

/-- Every actual row fits in the corresponding template row. A template may
have additional rows at the end. -/
def dominated : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | a::xs,b::ys => decide (a ≤ b) && dominated xs ys

end ToroidalSide48Layers

namespace ToroidalSide48Histogram

/-- Read the descending sizes of all rows having at least two marks. -/
def shape (u : List ℕ) := (List.range u.length).reverse.flatMap fun k =>
  if 2 ≤ k then List.replicate (u.getD k 0) k else []
end ToroidalSide48Histogram

namespace ToroidalSide48Histogram

/-- The eight templates attained by the reduced side-48 strategy certificate. -/
def chosenTemplates : List (List ℕ) := [
  [3,3,2,2,2,2,2,2,2,2,2,2,2],
  [4,3,2,2,2,2,2,2,2,2,2,2],
  [3,3,3,2,2,2,2,2,2,2,2,2],
  [3,3,3,3,2,2,2,2,2,2,2],
  [3,2,2,2,2,2,2,2,2,2,2,2,2,2],
  [4,4,2,2,2,2,2,2,2,2,2],
  [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
  [4,3,3,3,3,3,2,2]]

def chosenTerminal (width : ℕ) (u : List ℕ) : Bool :=
  ToroidalSide48Profiles.shared width [] (shape u) ||
    chosenTemplates.any (ToroidalSide48Layers.dominated (shape u))

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram
open ToroidalSide35Empty

/-- A packed state number stores its successive load counts in base 49.
Its low five bits select an integer weight vector. -/
private def unpack : ℕ → ℕ → State
  | 0,_ => []
  | n+1,k => k%49 :: unpack n (k/49)

private theorem unpack_len (n k : ℕ) : (unpack n k).length=n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [unpack,ih]

private def state (d q : ℕ) := unpack (d+1) (q/32)

private def weight : ℕ → List ℤ
  | 0 => [0,0,0,1]
  | 1 => [0,1,1,1]
  | 2 => [0,1,1,1,1]
  | 3 => [0,1,1,1,2]
  | 4 => [0,1,1,1,3]
  | 5 => [0,1,1,2]
  | 6 => [0,1,1,2,2]
  | 7 => [0,1,1,2,3]
  | 8 => [0,1,1,3]
  | 9 => [0,1,1,3,3]
  | 10 => [0,1,2,2]
  | 11 => [0,1,2,2,2]
  | 12 => [0,1,2,2,3]
  | 13 => [0,1,2,3]
  | 14 => [0,1,2,3,4]
  | 15 => [0,1,3,3]
  | 16 => [0,2,3,3]
  | 17 => [0,2,3,3,3]
  | 18 => [0,2,3,4,0]
  | 19 => [0,7,8,0]
  | _ => []

private def encode : State → ℕ
  | [] => 0
  | a::rest => a+49*encode rest

private theorem decode_encode (u : State) (small : ∀a∈u,a<49) :
    unpack u.length (encode u)=u := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    have ha := small a (by simp)
    have hr := ih (fun b hb => small b (by simp [hb]))
    change (a+49*encode rest)%49 :: unpack rest.length ((a+49*encode rest)/49) = a::rest
    rw [show (a+49*encode rest)%49=a by omega,
        show (a+49*encode rest)/49=encode rest by omega,hr]

private def listed (d : ℕ) (u : State) (codes : List ℕ) :=
  decide (u.length=d+1) && (u.all (fun k=>decide (k<49)) &&
    codes.any (fun q => decide (q/32=encode u)))

private theorem listed_sound {d : ℕ} {u : State} {codes : List ℕ} (ok : listed d u codes=true) :
    ∃q∈codes,state d q=u := by
  obtain ⟨len,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,someCode⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨q,mem,eq⟩ := List.any_eq_true.mp someCode
  refine ⟨q,mem,?_⟩
  unfold state
  rw [of_decide_eq_true eq,←of_decide_eq_true len]
  exact decode_encode u (fun a ha=>of_decide_eq_true (List.all_eq_true.mp small a ha))

def Starts (c : List ℕ) : Prop :=
  ∃ (d : ℕ) (o : List ℕ), o.Perm c ∧
    Wins d (fun s=>chosenTerminal c.length s=true) o (48::List.replicate d 0)

/-- The weighted total for one histogram, shared over all hits of that histogram. -/
private def total (d : ℕ) (weights : List ℤ) (u : State) : ℤ :=
  ((List.range (d+1)).map (fun j => weights.getD j 0 * (u.getD j 0 : ℤ))).sum

private theorem total_eq (d : ℕ) (w : List ℤ) (u : State) :
    total d w u = ∑ j∈Finset.range (d+1), w.getD j 0 * (u.getD j 0 : ℤ) := by
  have eq : (List.range (d+1)).toFinset=Finset.range (d+1) := by ext k; simp
  simpa only [total,eq] using
    (List.sum_toFinset (fun j=> w.getD j 0 * (u.getD j 0 : ℤ)) (List.nodup_range (n:=d+1))).symm

private theorem score_eq (d a : ℕ) (u h : State) (w : List ℤ) :
    score d a u h w = 48 * total d w h - (a:ℤ) * total d w u := by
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

private def needed (d a cut : ℕ) (below : List ℕ) (u : State) (w : List ℤ) : Bool :=
  match u with
  | [] => false
  | x::xs =>
    let lo := a-xs.sum
    let hi := min (min x a+1) (x-cut)
    let bound := (a:ℤ)*total d w (x::xs)
    (List.range (hi-lo)).all (fun j =>
      let k := lo+j
      hitsOK xs (a-k) (fun t =>
        let h := k::t
        decide (bound < 48*total d w h) ||
          (decide (h.getD d 0=0) && listed d (next d (x::xs) h) below)))

/-- Every packed state in a suffix table admits a strategy on that suffix. -/
def Gate (d width : ℕ) (rest : List ℕ) (table : List ℕ) : Prop :=
  ∀ q∈table, Wins d (fun u=>chosenTerminal width u=true) rest (state d q)

theorem gateEnd {d width : ℕ} {table : List ℕ}
    (good : table.all (fun q=>chosenTerminal width (state d q))=true) :
    Gate d width [] table := by
  intro q hq
  exact Or.inr (List.all_eq_true.mp good q hq)

theorem gateStep (cut : ℕ) {d width a : ℕ} {rest here below : List ℕ}
    (lower : Gate d width rest below) (short : curve 48 cut rest ≤ 13)
    (checks : here.all (fun q=>needed d a cut below (state d q) (weight (q%32)))=true) :
    Gate d width (a::rest) here := by
  intro q hq
  have check := List.all_eq_true.mp checks q hq
  have lenU : (state d q).length=d+1 := unpack_len _ _
  right
  refine ⟨weight (q%32),?_⟩
  intro h len mass cap scoreOK
  by_cases quick : (state d q).getD 0 0-h.getD 0 0 ≤ cut
  · exact Or.inl ((curve_mono 48 rest quick).trans short)
  right
  cases hu : state d q with
  | nil => simp [hu] at lenU
  | cons x xs =>
    cases h with
    | nil => simp at len
    | cons k ks =>
      simp only [hu] at cap scoreOK lenU quick check ⊢
      have kx : k ≤ x := cap 0 (by omega)
      have tailCap (i : ℕ) (hi : i < xs.length) : ks.getD i 0 ≤ xs.getD i 0 :=
        cap (i+1) (by simp only [List.length_cons] at lenU; omega)
      have lens : ks.length=xs.length := by simpa using len.trans lenU.symm
      have tailSum := cap_sum xs ks lens tailCap
      change k+ks.sum=a at mass
      change ¬ x-k ≤ cut at quick
      let lo := a-xs.sum
      have low : lo ≤ k := by dsimp [lo]; omega
      have hidx : k-lo ∈ List.range (min (min x a+1) (x-cut)-lo) :=
        List.mem_range.mpr (by omega)
      change ((List.range (min (min x a+1) (x-cut)-lo)).all _)=true at check
      have checked := List.all_eq_true.mp check (k-lo) hidx
      let w := weight (q%32)
      let test := fun (t : State) =>
        decide ((a:ℤ)*total d w (x::xs) < 48*total d w (k::t)) ||
          (decide ((k::t).getD d 0=0) && listed d (next d (x::xs) (k::t)) below)
      have idx : lo+(k-lo)=k := by omega
      change hitsOK xs (a-(lo+(k-lo))) _=true at checked
      rw [idx,show a-k=ks.sum by omega] at checked
      have after := hitsOK_sound xs ks test lens tailCap checked
      rcases Bool.or_eq_true_iff.mp after with pos|ok
      · have less := of_decide_eq_true pos
        change (a:ℤ)*total d w (x::xs) < 48*total d w (k::ks) at less
        rw [score_eq] at scoreOK
        change 48*total d w (k::ks)-(a:ℤ)*total d w (x::xs) ≤ 0 at scoreOK
        omega
      · obtain ⟨top,found⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨z,hz,e⟩ := listed_sound found
        exact ⟨of_decide_eq_true top,e ▸ lower z hz⟩

theorem gateStart {c order table : List ℕ} {d : ℕ}
    (won : Gate d c.length order table) (perm : order.Perm c)
    (initial : listed d (48::List.replicate d 0) table=true) : Starts c := by
  obtain ⟨z,hz,e⟩ := listed_sound initial
  exact ⟨d,order,perm,e ▸ won z hz⟩

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram
private def t1_0 : List ℕ := [1107456,4720128,8332800,11945472,15558144,19170816]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_0 : Gate 3 3 [] t1_0 := gateEnd (by decide +kernel)
private def t1_1 : List ℕ := [1107456,1181184,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_1 : Gate 3 4 [] t1_1 := gateEnd (by decide +kernel)
private def t1_2 : List ℕ := [1107456,1181184,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_2 : Gate 3 5 [] t1_2 := gateEnd (by decide +kernel)
private def t1_3 : List ℕ := [419329]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_3 : Gate 3 3 [16] t1_3 := gateStep 13 g1_0 (by decide) (by decide +kernel)
private def t1_4 : List ℕ := [878593,4491277,8103949,11716621,15329293,18941965]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_4 : Gate 3 4 [5] t1_4 := gateStep 13 g1_1 (by decide) (by decide +kernel)
private def t1_5 : List ℕ := [803329,877057,950785,4416013,4489736,8028685,11641357,15254029,18866701]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_5 : Gate 3 4 [6] t1_5 := gateStep 13 g1_1 (by decide) (by decide +kernel)
private def t1_6 : List ℕ := [801793,4414477,8027149,11639821,15252493,18865165]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_6 : Gate 3 4 [7] t1_6 := gateStep 13 g1_1 (by decide) (by decide +kernel)
private def t1_7 : List ℕ := [726529,800257,873985,4339213,4412936,7951885,11564557,15177229]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_7 : Gate 3 4 [8] t1_7 := gateStep 13 g1_1 (by decide) (by decide +kernel)
private def t1_8 : List ℕ := [724993,798721,4337669]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_8 : Gate 3 4 [9] t1_8 := gateStep 13 g1_1 (by decide) (by decide +kernel)
private def t1_9 : List ℕ := [649729,723457,4262413,7875085,11487757]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_9 : Gate 3 4 [10] t1_9 := gateStep 13 g1_1 (by decide) (by decide +kernel)
private def t1_10 : List ℕ := [648193]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_10 : Gate 3 4 [11] t1_10 := gateStep 13 g1_1 (by decide) (by decide +kernel)
private def t1_11 : List ℕ := [572944,646675,720385,4185605,7798277]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_11 : Gate 3 4 [12] t1_11 := gateStep 13 g1_1 (by decide) (by decide +kernel)
private def t1_12 : List ℕ := [571408,4184069,7796744]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_12 : Gate 3 4 [13] t1_12 := gateStep 13 g1_1 (by decide) (by decide +kernel)
private def t1_13 : List ℕ := [1030657,1104385,4643328,4717069,8256000,8329741,11868672,11942413,15481344,15555085,19094029,19167757,22706701]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_13 : Gate 3 5 [2] t1_13 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_14 : List ℕ := [955393,1029121,4568064,4641805,8180736,8254477,11793408,11867149,15406093,15479821,19018765,19092493,22631424,22705167]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_14 : Gate 3 5 [3] t1_14 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_15 : List ℕ := [953857,4566541,4640264,8179213,8252936,11791885,15404557,19017229,22629901]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_15 : Gate 3 5 [4] t1_15 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_16 : List ℕ := [878593,952321,4491277,4565000,8103949,8177672,11716621,11790344,15329293,18941965]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_16 : Gate 3 5 [5] t1_16 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_17 : List ℕ := [803329,877057,950785,4416013,4489736,8028685,8102408,11641357,15254029,18866701]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_17 : Gate 3 5 [6] t1_17 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_18 : List ℕ := [801793,875521,4414477,4488200,8027149,8100872,11639821,15252493,18865165]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_18 : Gate 3 5 [7] t1_18 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_19 : List ℕ := [726529,800257,873985,4339213,4412936,7951885,11564557,15177229]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_19 : Gate 3 5 [8] t1_19 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_20 : List ℕ := [724993,798721,4337669,4411400]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_20 : Gate 3 5 [9] t1_20 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_21 : List ℕ := [649729,723457,4262413,7875085,11487757]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_21 : Gate 3 5 [10] t1_21 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_22 : List ℕ := [572944,646675,720385,4185605,7798277]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_22 : Gate 3 5 [12] t1_22 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_23 : List ℕ := [571408,4184069,7796744]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_23 : Gate 3 5 [13] t1_23 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_24 : List ℕ := [496129,4108813]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_24 : Gate 3 5 [14] t1_24 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_25 : List ℕ := [494593,4107269,7719944]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_25 : Gate 3 5 [15] t1_25 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_26 : List ℕ := [419329,4032013]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_26 : Gate 3 5 [16] t1_26 := gateStep 13 g1_2 (by decide) (by decide +kernel)
private def t1_27 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_27 : Gate 3 3 [16,16] t1_27 := gateStep 20 g1_3 (by decide) (by decide +kernel)
private def t1_28 : List ℕ := [419329]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_28 : Gate 3 4 [8,8] t1_28 := gateStep 16 g1_7 (by decide) (by decide +kernel)
private def t1_29 : List ℕ := [419329]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_29 : Gate 3 4 [10,6] t1_29 := gateStep 15 g1_5 (by decide) (by decide +kernel)
private def t1_30 : List ℕ := [417793]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_30 : Gate 3 4 [10,7] t1_30 := gateStep 16 g1_6 (by decide) (by decide +kernel)
private def t1_31 : List ℕ := [342529]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_31 : Gate 3 4 [10,8] t1_31 := gateStep 16 g1_7 (by decide) (by decide +kernel)
private def t1_32 : List ℕ := [341005]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_32 : Gate 3 4 [10,9] t1_32 := gateStep 17 g1_8 (by decide) (by decide +kernel)
private def t1_33 : List ℕ := [265729,339469]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_33 : Gate 3 4 [10,10] t1_33 := gateStep 17 g1_9 (by decide) (by decide +kernel)
private def t1_34 : List ℕ := [340993]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_34 : Gate 3 4 [11,8] t1_34 := gateStep 16 g1_7 (by decide) (by decide +kernel)
private def t1_35 : List ℕ := [339469]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_35 : Gate 3 4 [11,9] t1_35 := gateStep 17 g1_8 (by decide) (by decide +kernel)
private def t1_36 : List ℕ := [264193]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_36 : Gate 3 4 [11,10] t1_36 := gateStep 17 g1_9 (by decide) (by decide +kernel)
private def t1_37 : List ℕ := [262669]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_37 : Gate 3 4 [11,11] t1_37 := gateStep 18 g1_10 (by decide) (by decide +kernel)
private def t1_38 : List ℕ := [417793]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_38 : Gate 3 4 [12,5] t1_38 := gateStep 15 g1_4 (by decide) (by decide +kernel)
private def t1_39 : List ℕ := [342529]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_39 : Gate 3 4 [12,6] t1_39 := gateStep 15 g1_5 (by decide) (by decide +kernel)
private def t1_40 : List ℕ := [340993]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_40 : Gate 3 4 [12,7] t1_40 := gateStep 16 g1_6 (by decide) (by decide +kernel)
private def t1_41 : List ℕ := [265729,339469]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_41 : Gate 3 4 [12,8] t1_41 := gateStep 16 g1_7 (by decide) (by decide +kernel)
private def t1_42 : List ℕ := [264205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_42 : Gate 3 4 [12,9] t1_42 := gateStep 17 g1_8 (by decide) (by decide +kernel)
private def t1_43 : List ℕ := [188929,262657]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_43 : Gate 3 4 [12,10] t1_43 := gateStep 17 g1_9 (by decide) (by decide +kernel)
private def t1_44 : List ℕ := [185857,259599]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_44 : Gate 3 4 [12,12] t1_44 := gateStep 18 g1_11 (by decide) (by decide +kernel)
private def t1_45 : List ℕ := [184321]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_45 : Gate 3 4 [12,13] t1_45 := gateStep 19 g1_12 (by decide) (by decide +kernel)
private def t1_46 : List ℕ := [267265,340993]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_46 : Gate 3 4 [13,6] t1_46 := gateStep 15 g1_5 (by decide) (by decide +kernel)
private def t1_47 : List ℕ := [339457]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_47 : Gate 3 4 [13,7] t1_47 := gateStep 16 g1_6 (by decide) (by decide +kernel)
private def t1_48 : List ℕ := [264193]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_48 : Gate 3 4 [13,8] t1_48 := gateStep 16 g1_7 (by decide) (by decide +kernel)
private def t1_49 : List ℕ := [262669]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_49 : Gate 3 4 [13,9] t1_49 := gateStep 17 g1_8 (by decide) (by decide +kernel)
private def t1_50 : List ℕ := [340993]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_50 : Gate 3 4 [14,5] t1_50 := gateStep 15 g1_4 (by decide) (by decide +kernel)
private def t1_51 : List ℕ := [265729,339469]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_51 : Gate 3 4 [14,6] t1_51 := gateStep 15 g1_5 (by decide) (by decide +kernel)
private def t1_52 : List ℕ := [726529,800257,4339213,4412936,7951885,8025608,11564557,11638280,15177229,15250952]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_52 : Gate 3 5 [5,3] t1_52 := gateStep 14 g1_14 (by decide) (by decide +kernel)
private def t1_53 : List ℕ := [649729,723457,4262413,7875085,11487757]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_53 : Gate 3 5 [5,5] t1_53 := gateStep 15 g1_16 (by decide) (by decide +kernel)
private def t1_54 : List ℕ := [800257,873985,4412933]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_54 : Gate 3 5 [6,2] t1_54 := gateStep 14 g1_13 (by decide) (by decide +kernel)
private def t1_55 : List ℕ := [724993,4337677,7950349,11563021,15175693]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_55 : Gate 3 5 [6,3] t1_55 := gateStep 14 g1_14 (by decide) (by decide +kernel)
private def t1_56 : List ℕ := [648193,4260877,7873549,11486221]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_56 : Gate 3 5 [6,5] t1_56 := gateStep 15 g1_16 (by decide) (by decide +kernel)
private def t1_57 : List ℕ := [572929,646669,4185613,7798285]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_57 : Gate 3 5 [6,6] t1_57 := gateStep 15 g1_17 (by decide) (by decide +kernel)
private def t1_58 : List ℕ := [724993,4337677,7950349,11563021]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_58 : Gate 3 5 [7,2] t1_58 := gateStep 14 g1_13 (by decide) (by decide +kernel)
private def t1_59 : List ℕ := [572929,646672,720385,4185613,7798285,11410957]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_59 : Gate 3 5 [7,5] t1_59 := gateStep 15 g1_16 (by decide) (by decide +kernel)
private def t1_60 : List ℕ := [497665,571405,4110349,7723021]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_60 : Gate 3 5 [7,6] t1_60 := gateStep 15 g1_17 (by decide) (by decide +kernel)
private def t1_61 : List ℕ := [496129,569857,4108813,4182541,7721485,11334157]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_61 : Gate 3 5 [7,7] t1_61 := gateStep 16 g1_18 (by decide) (by decide +kernel)
private def t1_62 : List ℕ := [649729,723457,4262413,7875085,11487757,15100429]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_62 : Gate 3 5 [8,2] t1_62 := gateStep 14 g1_13 (by decide) (by decide +kernel)
private def t1_63 : List ℕ := [574465,648193,4187149,4260872,7799821,7873544,11412493,11486216]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_63 : Gate 3 5 [8,3] t1_63 := gateStep 14 g1_14 (by decide) (by decide +kernel)
private def t1_64 : List ℕ := [646657,4259333]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_64 : Gate 3 5 [8,4] t1_64 := gateStep 15 g1_15 (by decide) (by decide +kernel)
private def t1_65 : List ℕ := [571393,4184077,7796749,11409421]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_65 : Gate 3 5 [8,5] t1_65 := gateStep 15 g1_16 (by decide) (by decide +kernel)
private def t1_66 : List ℕ := [496129,569869,4108813,7721485]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_66 : Gate 3 5 [8,6] t1_66 := gateStep 15 g1_17 (by decide) (by decide +kernel)
private def t1_67 : List ℕ := [494593,568336,4107277,7719949]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_67 : Gate 3 5 [8,7] t1_67 := gateStep 16 g1_18 (by decide) (by decide +kernel)
private def t1_68 : List ℕ := [419329,493069,4032013,7644677]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_68 : Gate 3 5 [8,8] t1_68 := gateStep 16 g1_19 (by decide) (by decide +kernel)
private def t1_69 : List ℕ := [648193,4260877,7873549,11486221]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_69 : Gate 3 5 [9,2] t1_69 := gateStep 14 g1_13 (by decide) (by decide +kernel)
private def t1_70 : List ℕ := [572929,646657,4185613,4259336,7798285,11410957]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_70 : Gate 3 5 [9,3] t1_70 := gateStep 14 g1_14 (by decide) (by decide +kernel)
private def t1_71 : List ℕ := [496129,569872,4108813,7721485]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_71 : Gate 3 5 [9,5] t1_71 := gateStep 15 g1_16 (by decide) (by decide +kernel)
private def t1_72 : List ℕ := [420865,494605,4033549]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_72 : Gate 3 5 [9,6] t1_72 := gateStep 15 g1_17 (by decide) (by decide +kernel)
private def t1_73 : List ℕ := [419329,493057,4032013]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_73 : Gate 3 5 [9,7] t1_73 := gateStep 16 g1_18 (by decide) (by decide +kernel)
private def t1_74 : List ℕ := [344065,417793,491533,3956749,4030477,7569421]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_74 : Gate 3 5 [9,8] t1_74 := gateStep 16 g1_19 (by decide) (by decide +kernel)
private def t1_75 : List ℕ := [416269]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_75 : Gate 3 5 [9,9] t1_75 := gateStep 17 g1_20 (by decide) (by decide +kernel)
private def t1_76 : List ℕ := [572929,646657,720385,4185613,7798285,11410957]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_76 : Gate 3 5 [10,2] t1_76 := gateStep 14 g1_13 (by decide) (by decide +kernel)
private def t1_77 : List ℕ := [497665,571393,645121,4110349,4184072,7723021,7796744]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_77 : Gate 3 5 [10,3] t1_77 := gateStep 14 g1_14 (by decide) (by decide +kernel)
private def t1_78 : List ℕ := [569857,4182533]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_78 : Gate 3 5 [10,4] t1_78 := gateStep 15 g1_15 (by decide) (by decide +kernel)
private def t1_79 : List ℕ := [494593,4107277,7719949]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_79 : Gate 3 5 [10,5] t1_79 := gateStep 15 g1_16 (by decide) (by decide +kernel)
private def t1_80 : List ℕ := [419329,493069,4032013]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_80 : Gate 3 5 [10,6] t1_80 := gateStep 15 g1_17 (by decide) (by decide +kernel)
private def t1_81 : List ℕ := [417793,4030477,7643149]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_81 : Gate 3 5 [10,7] t1_81 := gateStep 16 g1_18 (by decide) (by decide +kernel)
private def t1_82 : List ℕ := [265729,339469,3878413]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_82 : Gate 3 5 [10,10] t1_82 := gateStep 17 g1_21 (by decide) (by decide +kernel)
private def t1_83 : List ℕ := [184321]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_83 : Gate 3 5 [10,15] t1_83 := gateStep 20 g1_25 (by decide) (by decide +kernel)
private def t1_84 : List ℕ := [494593,4107277,7719949]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_84 : Gate 3 5 [11,4] t1_84 := gateStep 15 g1_15 (by decide) (by decide +kernel)
private def t1_85 : List ℕ := [339469,3952143]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_85 : Gate 3 5 [11,9] t1_85 := gateStep 17 g1_20 (by decide) (by decide +kernel)
private def t1_86 : List ℕ := [185857,259599,3798533]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_86 : Gate 3 5 [12,12] t1_86 := gateStep 18 g1_22 (by decide) (by decide +kernel)
private def t1_87 : List ℕ := [184321]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_87 : Gate 3 5 [12,13] t1_87 := gateStep 19 g1_23 (by decide) (by decide +kernel)
private def t1_88 : List ℕ := [32257,105985]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_88 : Gate 3 5 [12,16] t1_88 := gateStep 20 g1_26 (by decide) (by decide +kernel)
private def t1_89 : List ℕ := [105985]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_89 : Gate 3 5 [14,14] t1_89 := gateStep 19 g1_24 (by decide) (by decide +kernel)
private def t1_90 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_90 : Gate 3 3 [16,16,16] t1_90 := gateStep 31 g1_27 (by decide) (by decide +kernel)
private def t1_91 : List ℕ := [32257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_91 : Gate 3 4 [10,10,8] t1_91 := gateStep 21 g1_31 (by decide) (by decide +kernel)
private def t1_92 : List ℕ := [29185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_92 : Gate 3 4 [10,10,10] t1_92 := gateStep 22 g1_33 (by decide) (by decide +kernel)
private def t1_93 : List ℕ := [27649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_93 : Gate 3 4 [11,10,10] t1_93 := gateStep 22 g1_33 (by decide) (by decide +kernel)
private def t1_94 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_94 : Gate 3 4 [11,11,10] t1_94 := gateStep 23 g1_36 (by decide) (by decide +kernel)
private def t1_95 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_95 : Gate 3 4 [11,11,11] t1_95 := gateStep 24 g1_37 (by decide) (by decide +kernel)
private def t1_96 : List ℕ := [32257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_96 : Gate 3 4 [12,8,8] t1_96 := gateStep 20 g1_28 (by decide) (by decide +kernel)
private def t1_97 : List ℕ := [32257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_97 : Gate 3 4 [12,10,6] t1_97 := gateStep 20 g1_29 (by decide) (by decide +kernel)
private def t1_98 : List ℕ := [29185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_98 : Gate 3 4 [12,10,8] t1_98 := gateStep 21 g1_31 (by decide) (by decide +kernel)
private def t1_99 : List ℕ := [27649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_99 : Gate 3 4 [12,10,9] t1_99 := gateStep 22 g1_32 (by decide) (by decide +kernel)
private def t1_100 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_100 : Gate 3 4 [12,10,10] t1_100 := gateStep 22 g1_33 (by decide) (by decide +kernel)
private def t1_101 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_101 : Gate 3 4 [12,11,9] t1_101 := gateStep 23 g1_35 (by decide) (by decide +kernel)
private def t1_102 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_102 : Gate 3 4 [12,11,10] t1_102 := gateStep 23 g1_36 (by decide) (by decide +kernel)
private def t1_103 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_103 : Gate 3 4 [12,11,11] t1_103 := gateStep 24 g1_37 (by decide) (by decide +kernel)
private def t1_104 : List ℕ := [29185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_104 : Gate 3 4 [12,12,6] t1_104 := gateStep 21 g1_39 (by decide) (by decide +kernel)
private def t1_105 : List ℕ := [27649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_105 : Gate 3 4 [12,12,7] t1_105 := gateStep 22 g1_40 (by decide) (by decide +kernel)
private def t1_106 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_106 : Gate 3 4 [12,12,8] t1_106 := gateStep 22 g1_41 (by decide) (by decide +kernel)
private def t1_107 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_107 : Gate 3 4 [12,12,9] t1_107 := gateStep 23 g1_42 (by decide) (by decide +kernel)
private def t1_108 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_108 : Gate 3 4 [12,12,10] t1_108 := gateStep 23 g1_43 (by decide) (by decide +kernel)
private def t1_109 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_109 : Gate 3 4 [12,12,12] t1_109 := gateStep 25 g1_44 (by decide) (by decide +kernel)
private def t1_110 : List ℕ := [18433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_110 : Gate 3 4 [12,12,13] t1_110 := gateStep 26 g1_45 (by decide) (by decide +kernel)
private def t1_111 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_111 : Gate 3 4 [13,10,9] t1_111 := gateStep 22 g1_32 (by decide) (by decide +kernel)
private def t1_112 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_112 : Gate 3 4 [13,10,10] t1_112 := gateStep 22 g1_33 (by decide) (by decide +kernel)
private def t1_113 : List ℕ := [27649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_113 : Gate 3 4 [13,12,6] t1_113 := gateStep 21 g1_39 (by decide) (by decide +kernel)
private def t1_114 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_114 : Gate 3 4 [13,12,7] t1_114 := gateStep 22 g1_40 (by decide) (by decide +kernel)
private def t1_115 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_115 : Gate 3 4 [13,12,8] t1_115 := gateStep 22 g1_41 (by decide) (by decide +kernel)
private def t1_116 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_116 : Gate 3 4 [13,12,9] t1_116 := gateStep 23 g1_42 (by decide) (by decide +kernel)
private def t1_117 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_117 : Gate 3 4 [13,12,10] t1_117 := gateStep 23 g1_43 (by decide) (by decide +kernel)
private def t1_118 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_118 : Gate 3 4 [13,13,6] t1_118 := gateStep 21 g1_46 (by decide) (by decide +kernel)
private def t1_119 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_119 : Gate 3 4 [13,13,8] t1_119 := gateStep 23 g1_48 (by decide) (by decide +kernel)
private def t1_120 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_120 : Gate 3 4 [13,13,9] t1_120 := gateStep 24 g1_49 (by decide) (by decide +kernel)
private def t1_121 : List ℕ := [29185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_121 : Gate 3 4 [14,8,8] t1_121 := gateStep 20 g1_28 (by decide) (by decide +kernel)
private def t1_122 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_122 : Gate 3 4 [14,10,8] t1_122 := gateStep 21 g1_31 (by decide) (by decide +kernel)
private def t1_123 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_123 : Gate 3 4 [14,10,10] t1_123 := gateStep 22 g1_33 (by decide) (by decide +kernel)
private def t1_124 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_124 : Gate 3 4 [14,11,8] t1_124 := gateStep 22 g1_34 (by decide) (by decide +kernel)
private def t1_125 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_125 : Gate 3 4 [14,11,9] t1_125 := gateStep 23 g1_35 (by decide) (by decide +kernel)
private def t1_126 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_126 : Gate 3 4 [14,12,6] t1_126 := gateStep 21 g1_39 (by decide) (by decide +kernel)
private def t1_127 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_127 : Gate 3 4 [14,12,7] t1_127 := gateStep 22 g1_40 (by decide) (by decide +kernel)
private def t1_128 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_128 : Gate 3 4 [14,12,8] t1_128 := gateStep 22 g1_41 (by decide) (by decide +kernel)
private def t1_129 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_129 : Gate 3 4 [14,13,7] t1_129 := gateStep 23 g1_47 (by decide) (by decide +kernel)
private def t1_130 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_130 : Gate 3 4 [14,14,5] t1_130 := gateStep 22 g1_50 (by decide) (by decide +kernel)
private def t1_131 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_131 : Gate 3 4 [14,14,6] t1_131 := gateStep 22 g1_51 (by decide) (by decide +kernel)
private def t1_132 : List ℕ := [27649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_132 : Gate 3 4 [15,10,6] t1_132 := gateStep 20 g1_29 (by decide) (by decide +kernel)
private def t1_133 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_133 : Gate 3 4 [15,10,7] t1_133 := gateStep 21 g1_30 (by decide) (by decide +kernel)
private def t1_134 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_134 : Gate 3 4 [15,10,8] t1_134 := gateStep 21 g1_31 (by decide) (by decide +kernel)
private def t1_135 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_135 : Gate 3 4 [15,12,5] t1_135 := gateStep 21 g1_38 (by decide) (by decide +kernel)
private def t1_136 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_136 : Gate 3 4 [15,12,6] t1_136 := gateStep 21 g1_39 (by decide) (by decide +kernel)
private def t1_137 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_137 : Gate 3 4 [16,8,8] t1_137 := gateStep 20 g1_28 (by decide) (by decide +kernel)
private def t1_138 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_138 : Gate 3 4 [16,10,6] t1_138 := gateStep 20 g1_29 (by decide) (by decide +kernel)
private def t1_139 : List ℕ := [342541]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_139 : Gate 3 5 [6,6,6] t1_139 := gateStep 18 g1_57 (by decide) (by decide +kernel)
private def t1_140 : List ℕ := [341005]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_140 : Gate 3 5 [7,6,6] t1_140 := gateStep 18 g1_57 (by decide) (by decide +kernel)
private def t1_141 : List ℕ := [340993]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_141 : Gate 3 5 [7,7,5] t1_141 := gateStep 18 g1_59 (by decide) (by decide +kernel)
private def t1_142 : List ℕ := [264193]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_142 : Gate 3 5 [7,7,7] t1_142 := gateStep 19 g1_61 (by decide) (by decide +kernel)
private def t1_143 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_143 : Gate 3 5 [7,12,16] t1_143 := gateStep 27 g1_88 (by decide) (by decide +kernel)
private def t1_144 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_144 : Gate 3 5 [7,14,14] t1_144 := gateStep 28 g1_89 (by decide) (by decide +kernel)
private def t1_145 : List ℕ := [265741,339469]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_145 : Gate 3 5 [8,6,6] t1_145 := gateStep 18 g1_57 (by decide) (by decide +kernel)
private def t1_146 : List ℕ := [265729,339469]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_146 : Gate 3 5 [8,7,5] t1_146 := gateStep 18 g1_59 (by decide) (by decide +kernel)
private def t1_147 : List ℕ := [190465,264205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_147 : Gate 3 5 [8,7,6] t1_147 := gateStep 18 g1_60 (by decide) (by decide +kernel)
private def t1_148 : List ℕ := [188929,262657]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_148 : Gate 3 5 [8,7,7] t1_148 := gateStep 19 g1_61 (by decide) (by decide +kernel)
private def t1_149 : List ℕ := [342529]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_149 : Gate 3 5 [8,8,2] t1_149 := gateStep 17 g1_62 (by decide) (by decide +kernel)
private def t1_150 : List ℕ := [264193]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_150 : Gate 3 5 [8,8,5] t1_150 := gateStep 19 g1_65 (by decide) (by decide +kernel)
private def t1_151 : List ℕ := [188929,262669]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_151 : Gate 3 5 [8,8,6] t1_151 := gateStep 19 g1_66 (by decide) (by decide +kernel)
private def t1_152 : List ℕ := [261133]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_152 : Gate 3 5 [8,8,7] t1_152 := gateStep 20 g1_67 (by decide) (by decide +kernel)
private def t1_153 : List ℕ := [185857]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_153 : Gate 3 5 [8,8,8] t1_153 := gateStep 20 g1_68 (by decide) (by decide +kernel)
private def t1_154 : List ℕ := [26113,99853]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_154 : Gate 3 5 [8,12,12] t1_154 := gateStep 25 g1_86 (by decide) (by decide +kernel)
private def t1_155 : List ℕ := [264205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_155 : Gate 3 5 [9,6,6] t1_155 := gateStep 18 g1_57 (by decide) (by decide +kernel)
private def t1_156 : List ℕ := [187393,261133]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_156 : Gate 3 5 [9,7,7] t1_156 := gateStep 19 g1_61 (by decide) (by decide +kernel)
private def t1_157 : List ℕ := [187393,261133]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_157 : Gate 3 5 [9,8,6] t1_157 := gateStep 19 g1_66 (by decide) (by decide +kernel)
private def t1_158 : List ℕ := [185857,259597]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_158 : Gate 3 5 [9,8,7] t1_158 := gateStep 20 g1_67 (by decide) (by decide +kernel)
private def t1_159 : List ℕ := [110593,184321]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_159 : Gate 3 5 [9,8,8] t1_159 := gateStep 20 g1_68 (by decide) (by decide +kernel)
private def t1_160 : List ℕ := [187393,261133]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_160 : Gate 3 5 [9,9,5] t1_160 := gateStep 19 g1_71 (by decide) (by decide +kernel)
private def t1_161 : List ℕ := [35329,109057,182797]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_161 : Gate 3 5 [9,9,8] t1_161 := gateStep 20 g1_74 (by decide) (by decide +kernel)
private def t1_162 : List ℕ := [181261]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_162 : Gate 3 5 [9,9,9] t1_162 := gateStep 22 g1_75 (by decide) (by decide +kernel)
private def t1_163 : List ℕ := [24577,98317]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_163 : Gate 3 5 [9,12,12] t1_163 := gateStep 25 g1_86 (by decide) (by decide +kernel)
private def t1_164 : List ℕ := [265729,339469]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_164 : Gate 3 5 [10,5,5] t1_164 := gateStep 17 g1_53 (by decide) (by decide +kernel)
private def t1_165 : List ℕ := [340993]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_165 : Gate 3 5 [10,6,3] t1_165 := gateStep 17 g1_55 (by decide) (by decide +kernel)
private def t1_166 : List ℕ := [264193]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_166 : Gate 3 5 [10,6,5] t1_166 := gateStep 18 g1_56 (by decide) (by decide +kernel)
private def t1_167 : List ℕ := [188929,262669]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_167 : Gate 3 5 [10,6,6] t1_167 := gateStep 18 g1_57 (by decide) (by decide +kernel)
private def t1_168 : List ℕ := [188929,262657]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_168 : Gate 3 5 [10,7,5] t1_168 := gateStep 18 g1_59 (by decide) (by decide +kernel)
private def t1_169 : List ℕ := [185857,259600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_169 : Gate 3 5 [10,7,7] t1_169 := gateStep 19 g1_61 (by decide) (by decide +kernel)
private def t1_170 : List ℕ := [265729,339469]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_170 : Gate 3 5 [10,8,2] t1_170 := gateStep 17 g1_62 (by decide) (by decide +kernel)
private def t1_171 : List ℕ := [190465,264193]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_171 : Gate 3 5 [10,8,3] t1_171 := gateStep 17 g1_63 (by decide) (by decide +kernel)
private def t1_172 : List ℕ := [261121]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_172 : Gate 3 5 [10,8,5] t1_172 := gateStep 19 g1_65 (by decide) (by decide +kernel)
private def t1_173 : List ℕ := [185857]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_173 : Gate 3 5 [10,8,6] t1_173 := gateStep 19 g1_66 (by decide) (by decide +kernel)
private def t1_174 : List ℕ := [184321]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_174 : Gate 3 5 [10,8,7] t1_174 := gateStep 20 g1_67 (by decide) (by decide +kernel)
private def t1_175 : List ℕ := [109057,182797]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_175 : Gate 3 5 [10,8,8] t1_175 := gateStep 20 g1_68 (by decide) (by decide +kernel)
private def t1_176 : List ℕ := [110593,184333]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_176 : Gate 3 5 [10,9,6] t1_176 := gateStep 19 g1_72 (by decide) (by decide +kernel)
private def t1_177 : List ℕ := [109057,182797]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_177 : Gate 3 5 [10,9,7] t1_177 := gateStep 20 g1_73 (by decide) (by decide +kernel)
private def t1_178 : List ℕ := [33793,107521,181261]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_178 : Gate 3 5 [10,9,8] t1_178 := gateStep 20 g1_74 (by decide) (by decide +kernel)
private def t1_179 : List ℕ := [188929,262657]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_179 : Gate 3 5 [10,10,2] t1_179 := gateStep 18 g1_76 (by decide) (by decide +kernel)
private def t1_180 : List ℕ := [113665,187393,261133]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_180 : Gate 3 5 [10,10,3] t1_180 := gateStep 18 g1_77 (by decide) (by decide +kernel)
private def t1_181 : List ℕ := [259600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_181 : Gate 3 5 [10,10,4] t1_181 := gateStep 20 g1_78 (by decide) (by decide +kernel)
private def t1_182 : List ℕ := [184321]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_182 : Gate 3 5 [10,10,5] t1_182 := gateStep 20 g1_79 (by decide) (by decide +kernel)
private def t1_183 : List ℕ := [109057,182797]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_183 : Gate 3 5 [10,10,6] t1_183 := gateStep 20 g1_80 (by decide) (by decide +kernel)
private def t1_184 : List ℕ := [107521,181249]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_184 : Gate 3 5 [10,10,7] t1_184 := gateStep 21 g1_81 (by decide) (by decide +kernel)
private def t1_185 : List ℕ := [29185,102925]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_185 : Gate 3 5 [10,10,10] t1_185 := gateStep 22 g1_82 (by decide) (by decide +kernel)
private def t1_186 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_186 : Gate 3 5 [10,10,15] t1_186 := gateStep 26 g1_83 (by decide) (by decide +kernel)
private def t1_187 : List ℕ := [23041,96781]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_187 : Gate 3 5 [10,12,12] t1_187 := gateStep 25 g1_86 (by decide) (by decide +kernel)
private def t1_188 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_188 : Gate 3 5 [10,12,13] t1_188 := gateStep 26 g1_87 (by decide) (by decide +kernel)
private def t1_189 : List ℕ := [187393,261133]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_189 : Gate 3 5 [11,6,6] t1_189 := gateStep 18 g1_57 (by decide) (by decide +kernel)
private def t1_190 : List ℕ := [110593,184321]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_190 : Gate 3 5 [11,7,7] t1_190 := gateStep 19 g1_61 (by decide) (by decide +kernel)
private def t1_191 : List ℕ := [185857,259585]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_191 : Gate 3 5 [11,8,5] t1_191 := gateStep 19 g1_65 (by decide) (by decide +kernel)
private def t1_192 : List ℕ := [110593,184321]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_192 : Gate 3 5 [11,8,6] t1_192 := gateStep 19 g1_66 (by decide) (by decide +kernel)
private def t1_193 : List ℕ := [182785]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_193 : Gate 3 5 [11,8,7] t1_193 := gateStep 20 g1_67 (by decide) (by decide +kernel)
private def t1_194 : List ℕ := [112129,185857,259597]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_194 : Gate 3 5 [11,10,3] t1_194 := gateStep 18 g1_77 (by decide) (by decide +kernel)
private def t1_195 : List ℕ := [182785]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_195 : Gate 3 5 [11,10,5] t1_195 := gateStep 20 g1_79 (by decide) (by decide +kernel)
private def t1_196 : List ℕ := [182785]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_196 : Gate 3 5 [11,11,4] t1_196 := gateStep 20 g1_84 (by decide) (by decide +kernel)
private def t1_197 : List ℕ := [101377]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_197 : Gate 3 5 [11,11,9] t1_197 := gateStep 23 g1_85 (by decide) (by decide +kernel)
private def t1_198 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_198 : Gate 3 5 [11,12,12] t1_198 := gateStep 25 g1_86 (by decide) (by decide +kernel)
private def t1_199 : List ℕ := [265729,339457]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_199 : Gate 3 5 [12,5,3] t1_199 := gateStep 16 g1_52 (by decide) (by decide +kernel)
private def t1_200 : List ℕ := [188929,262657]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_200 : Gate 3 5 [12,5,5] t1_200 := gateStep 17 g1_53 (by decide) (by decide +kernel)
private def t1_201 : List ℕ := [339469]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_201 : Gate 3 5 [12,6,2] t1_201 := gateStep 17 g1_54 (by decide) (by decide +kernel)
private def t1_202 : List ℕ := [264193]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_202 : Gate 3 5 [12,6,3] t1_202 := gateStep 17 g1_55 (by decide) (by decide +kernel)
private def t1_203 : List ℕ := [261121]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_203 : Gate 3 5 [12,6,5] t1_203 := gateStep 18 g1_56 (by decide) (by decide +kernel)
private def t1_204 : List ℕ := [264193]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_204 : Gate 3 5 [12,7,2] t1_204 := gateStep 17 g1_58 (by decide) (by decide +kernel)
private def t1_205 : List ℕ := [185857,259599]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_205 : Gate 3 5 [12,7,5] t1_205 := gateStep 18 g1_59 (by decide) (by decide +kernel)
private def t1_206 : List ℕ := [188929,262657]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_206 : Gate 3 5 [12,8,2] t1_206 := gateStep 17 g1_62 (by decide) (by decide +kernel)
private def t1_207 : List ℕ := [113665,187393,261121]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_207 : Gate 3 5 [12,8,3] t1_207 := gateStep 17 g1_63 (by decide) (by decide +kernel)
private def t1_208 : List ℕ := [259600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_208 : Gate 3 5 [12,8,4] t1_208 := gateStep 19 g1_64 (by decide) (by decide +kernel)
private def t1_209 : List ℕ := [261121]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_209 : Gate 3 5 [12,9,2] t1_209 := gateStep 18 g1_69 (by decide) (by decide +kernel)
private def t1_210 : List ℕ := [185857,259600]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_210 : Gate 3 5 [12,9,3] t1_210 := gateStep 18 g1_70 (by decide) (by decide +kernel)
private def t1_211 : List ℕ := [185857,259599]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_211 : Gate 3 5 [12,10,2] t1_211 := gateStep 18 g1_76 (by decide) (by decide +kernel)
private def t1_212 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_212 : Gate 3 5 [12,12,12] t1_212 := gateStep 25 g1_86 (by decide) (by decide +kernel)
private def t1_213 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_213 : Gate 3 4 [11,12,12,13] t1_213 := gateStep 35 g1_110 (by decide) (by decide +kernel)
private def t1_214 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_214 : Gate 3 4 [12,12,12,12] t1_214 := gateStep 34 g1_109 (by decide) (by decide +kernel)
private def t1_215 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_215 : Gate 3 4 [13,13,12,10] t1_215 := gateStep 32 g1_117 (by decide) (by decide +kernel)
private def t1_216 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_216 : Gate 3 4 [13,13,13,9] t1_216 := gateStep 34 g1_120 (by decide) (by decide +kernel)
private def t1_217 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_217 : Gate 3 4 [14,12,11,11] t1_217 := gateStep 33 g1_103 (by decide) (by decide +kernel)
private def t1_218 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_218 : Gate 3 4 [14,12,12,10] t1_218 := gateStep 31 g1_108 (by decide) (by decide +kernel)
private def t1_219 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_219 : Gate 3 4 [14,13,12,9] t1_219 := gateStep 32 g1_116 (by decide) (by decide +kernel)
private def t1_220 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_220 : Gate 3 4 [14,13,13,8] t1_220 := gateStep 32 g1_119 (by decide) (by decide +kernel)
private def t1_221 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_221 : Gate 3 4 [14,14,10,10] t1_221 := gateStep 32 g1_123 (by decide) (by decide +kernel)
private def t1_222 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_222 : Gate 3 4 [14,14,11,9] t1_222 := gateStep 33 g1_125 (by decide) (by decide +kernel)
private def t1_223 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_223 : Gate 3 4 [14,14,12,8] t1_223 := gateStep 32 g1_128 (by decide) (by decide +kernel)
private def t1_224 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_224 : Gate 3 4 [14,14,13,7] t1_224 := gateStep 33 g1_129 (by decide) (by decide +kernel)
private def t1_225 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_225 : Gate 3 4 [14,14,14,6] t1_225 := gateStep 32 g1_131 (by decide) (by decide +kernel)
private def t1_226 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_226 : Gate 3 4 [15,11,11,11] t1_226 := gateStep 32 g1_95 (by decide) (by decide +kernel)
private def t1_227 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_227 : Gate 3 4 [15,12,11,10] t1_227 := gateStep 31 g1_102 (by decide) (by decide +kernel)
private def t1_228 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_228 : Gate 3 4 [15,12,12,9] t1_228 := gateStep 31 g1_107 (by decide) (by decide +kernel)
private def t1_229 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_229 : Gate 3 4 [15,13,10,10] t1_229 := gateStep 31 g1_112 (by decide) (by decide +kernel)
private def t1_230 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_230 : Gate 3 4 [15,13,12,8] t1_230 := gateStep 31 g1_115 (by decide) (by decide +kernel)
private def t1_231 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_231 : Gate 3 4 [15,14,11,8] t1_231 := gateStep 32 g1_124 (by decide) (by decide +kernel)
private def t1_232 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_232 : Gate 3 4 [15,14,12,7] t1_232 := gateStep 32 g1_127 (by decide) (by decide +kernel)
private def t1_233 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_233 : Gate 3 4 [15,14,14,5] t1_233 := gateStep 32 g1_130 (by decide) (by decide +kernel)
private def t1_234 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_234 : Gate 3 4 [15,15,10,8] t1_234 := gateStep 31 g1_134 (by decide) (by decide +kernel)
private def t1_235 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_235 : Gate 3 4 [15,15,12,6] t1_235 := gateStep 31 g1_136 (by decide) (by decide +kernel)
private def t1_236 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_236 : Gate 3 4 [16,11,11,10] t1_236 := gateStep 31 g1_94 (by decide) (by decide +kernel)
private def t1_237 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_237 : Gate 3 4 [16,12,10,10] t1_237 := gateStep 30 g1_100 (by decide) (by decide +kernel)
private def t1_238 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_238 : Gate 3 4 [16,12,11,9] t1_238 := gateStep 31 g1_101 (by decide) (by decide +kernel)
private def t1_239 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_239 : Gate 3 4 [16,12,12,8] t1_239 := gateStep 30 g1_106 (by decide) (by decide +kernel)
private def t1_240 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_240 : Gate 3 4 [16,13,10,9] t1_240 := gateStep 31 g1_111 (by decide) (by decide +kernel)
private def t1_241 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_241 : Gate 3 4 [16,13,12,7] t1_241 := gateStep 31 g1_114 (by decide) (by decide +kernel)
private def t1_242 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_242 : Gate 3 4 [16,13,13,6] t1_242 := gateStep 30 g1_118 (by decide) (by decide +kernel)
private def t1_243 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_243 : Gate 3 4 [16,14,10,8] t1_243 := gateStep 31 g1_122 (by decide) (by decide +kernel)
private def t1_244 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_244 : Gate 3 4 [16,14,12,6] t1_244 := gateStep 31 g1_126 (by decide) (by decide +kernel)
private def t1_245 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_245 : Gate 3 4 [16,15,10,7] t1_245 := gateStep 31 g1_133 (by decide) (by decide +kernel)
private def t1_246 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_246 : Gate 3 4 [16,15,12,5] t1_246 := gateStep 31 g1_135 (by decide) (by decide +kernel)
private def t1_247 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_247 : Gate 3 4 [16,16,8,8] t1_247 := gateStep 31 g1_137 (by decide) (by decide +kernel)
private def t1_248 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_248 : Gate 3 4 [16,16,10,6] t1_248 := gateStep 31 g1_138 (by decide) (by decide +kernel)
private def t1_249 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_249 : Gate 3 4 [17,11,10,10] t1_249 := gateStep 29 g1_93 (by decide) (by decide +kernel)
private def t1_250 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_250 : Gate 3 4 [17,12,10,9] t1_250 := gateStep 30 g1_99 (by decide) (by decide +kernel)
private def t1_251 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_251 : Gate 3 4 [17,12,12,7] t1_251 := gateStep 30 g1_105 (by decide) (by decide +kernel)
private def t1_252 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_252 : Gate 3 4 [17,13,12,6] t1_252 := gateStep 30 g1_113 (by decide) (by decide +kernel)
private def t1_253 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_253 : Gate 3 4 [17,15,10,6] t1_253 := gateStep 30 g1_132 (by decide) (by decide +kernel)
private def t1_254 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_254 : Gate 3 4 [18,10,10,10] t1_254 := gateStep 29 g1_92 (by decide) (by decide +kernel)
private def t1_255 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_255 : Gate 3 4 [18,12,10,8] t1_255 := gateStep 29 g1_98 (by decide) (by decide +kernel)
private def t1_256 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_256 : Gate 3 4 [18,12,12,6] t1_256 := gateStep 29 g1_104 (by decide) (by decide +kernel)
private def t1_257 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_257 : Gate 3 4 [18,14,8,8] t1_257 := gateStep 29 g1_121 (by decide) (by decide +kernel)
private def t1_258 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_258 : Gate 3 4 [20,10,10,8] t1_258 := gateStep 27 g1_91 (by decide) (by decide +kernel)
private def t1_259 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_259 : Gate 3 4 [20,12,8,8] t1_259 := gateStep 27 g1_96 (by decide) (by decide +kernel)
private def t1_260 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_260 : Gate 3 4 [20,12,10,6] t1_260 := gateStep 27 g1_97 (by decide) (by decide +kernel)
private def t1_261 : List ℕ := [10753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_261 : Gate 3 5 [6,12,12,12] t1_261 := gateStep 34 g1_212 (by decide) (by decide +kernel)
private def t1_262 : List ℕ := [10753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_262 : Gate 3 5 [7,7,12,16] t1_262 := gateStep 32 g1_143 (by decide) (by decide +kernel)
private def t1_263 : List ℕ := [10753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_263 : Gate 3 5 [7,7,14,14] t1_263 := gateStep 33 g1_144 (by decide) (by decide +kernel)
private def t1_264 : List ℕ := [10753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_264 : Gate 3 5 [7,10,10,15] t1_264 := gateStep 34 g1_186 (by decide) (by decide +kernel)
private def t1_265 : List ℕ := [10753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_265 : Gate 3 5 [7,10,12,13] t1_265 := gateStep 34 g1_188 (by decide) (by decide +kernel)
private def t1_266 : List ℕ := [10753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_266 : Gate 3 5 [7,11,12,12] t1_266 := gateStep 33 g1_198 (by decide) (by decide +kernel)
private def t1_267 : List ℕ := [32257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_267 : Gate 3 5 [8,8,6,6] t1_267 := gateStep 22 g1_145 (by decide) (by decide +kernel)
private def t1_268 : List ℕ := [29185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_268 : Gate 3 5 [8,8,8,6] t1_268 := gateStep 23 g1_151 (by decide) (by decide +kernel)
private def t1_269 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_269 : Gate 3 5 [8,8,8,8] t1_269 := gateStep 25 g1_153 (by decide) (by decide +kernel)
private def t1_270 : List ℕ := [13825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_270 : Gate 3 5 [8,8,12,12] t1_270 := gateStep 31 g1_154 (by decide) (by decide +kernel)
private def t1_271 : List ℕ := [10753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_271 : Gate 3 5 [8,10,12,12] t1_271 := gateStep 32 g1_187 (by decide) (by decide +kernel)
private def t1_272 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_272 : Gate 3 5 [9,8,8,8] t1_272 := gateStep 25 g1_153 (by decide) (by decide +kernel)
private def t1_273 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_273 : Gate 3 5 [9,9,8,8] t1_273 := gateStep 25 g1_159 (by decide) (by decide +kernel)
private def t1_274 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_274 : Gate 3 5 [9,9,9,8] t1_274 := gateStep 25 g1_161 (by decide) (by decide +kernel)
private def t1_275 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_275 : Gate 3 5 [9,9,9,9] t1_275 := gateStep 28 g1_162 (by decide) (by decide +kernel)
private def t1_276 : List ℕ := [10753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_276 : Gate 3 5 [9,9,12,12] t1_276 := gateStep 31 g1_163 (by decide) (by decide +kernel)
private def t1_277 : List ℕ := [15361]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_277 : Gate 3 5 [9,10,10,10] t1_277 := gateStep 29 g1_185 (by decide) (by decide +kernel)
private def t1_278 : List ℕ := [9217]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_278 : Gate 3 5 [9,10,12,12] t1_278 := gateStep 32 g1_187 (by decide) (by decide +kernel)
private def t1_279 : List ℕ := [32257]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_279 : Gate 3 5 [10,6,6,6] t1_279 := gateStep 21 g1_139 (by decide) (by decide +kernel)
private def t1_280 : List ℕ := [27649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_280 : Gate 3 5 [10,7,7,7] t1_280 := gateStep 23 g1_142 (by decide) (by decide +kernel)
private def t1_281 : List ℕ := [29185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_281 : Gate 3 5 [10,8,6,6] t1_281 := gateStep 22 g1_145 (by decide) (by decide +kernel)
private def t1_282 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_282 : Gate 3 5 [10,8,7,7] t1_282 := gateStep 23 g1_148 (by decide) (by decide +kernel)
private def t1_283 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_283 : Gate 3 5 [10,8,8,6] t1_283 := gateStep 23 g1_151 (by decide) (by decide +kernel)
private def t1_284 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_284 : Gate 3 5 [10,8,8,7] t1_284 := gateStep 25 g1_152 (by decide) (by decide +kernel)
private def t1_285 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_285 : Gate 3 5 [10,8,8,8] t1_285 := gateStep 25 g1_153 (by decide) (by decide +kernel)
private def t1_286 : List ℕ := [27649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_286 : Gate 3 5 [10,9,6,6] t1_286 := gateStep 23 g1_155 (by decide) (by decide +kernel)
private def t1_287 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_287 : Gate 3 5 [10,9,7,7] t1_287 := gateStep 24 g1_156 (by decide) (by decide +kernel)
private def t1_288 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_288 : Gate 3 5 [10,9,8,6] t1_288 := gateStep 24 g1_157 (by decide) (by decide +kernel)
private def t1_289 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_289 : Gate 3 5 [10,9,8,8] t1_289 := gateStep 25 g1_159 (by decide) (by decide +kernel)
private def t1_290 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_290 : Gate 3 5 [10,9,9,8] t1_290 := gateStep 25 g1_161 (by decide) (by decide +kernel)
private def t1_291 : List ℕ := [18433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_291 : Gate 3 5 [10,9,9,9] t1_291 := gateStep 28 g1_162 (by decide) (by decide +kernel)
private def t1_292 : List ℕ := [27649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_292 : Gate 3 5 [10,10,6,5] t1_292 := gateStep 23 g1_166 (by decide) (by decide +kernel)
private def t1_293 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_293 : Gate 3 5 [10,10,6,6] t1_293 := gateStep 23 g1_167 (by decide) (by decide +kernel)
private def t1_294 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_294 : Gate 3 5 [10,10,7,5] t1_294 := gateStep 23 g1_168 (by decide) (by decide +kernel)
private def t1_295 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_295 : Gate 3 5 [10,10,7,7] t1_295 := gateStep 25 g1_169 (by decide) (by decide +kernel)
private def t1_296 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_296 : Gate 3 5 [10,10,8,5] t1_296 := gateStep 25 g1_172 (by decide) (by decide +kernel)
private def t1_297 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_297 : Gate 3 5 [10,10,8,6] t1_297 := gateStep 25 g1_173 (by decide) (by decide +kernel)
private def t1_298 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_298 : Gate 3 5 [10,10,8,7] t1_298 := gateStep 26 g1_174 (by decide) (by decide +kernel)
private def t1_299 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_299 : Gate 3 5 [10,10,8,8] t1_299 := gateStep 26 g1_175 (by decide) (by decide +kernel)
private def t1_300 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_300 : Gate 3 5 [10,10,9,6] t1_300 := gateStep 25 g1_176 (by decide) (by decide +kernel)
private def t1_301 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_301 : Gate 3 5 [10,10,9,7] t1_301 := gateStep 26 g1_177 (by decide) (by decide +kernel)
private def t1_302 : List ℕ := [18433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_302 : Gate 3 5 [10,10,9,8] t1_302 := gateStep 26 g1_178 (by decide) (by decide +kernel)
private def t1_303 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_303 : Gate 3 5 [10,10,10,2] t1_303 := gateStep 23 g1_179 (by decide) (by decide +kernel)
private def t1_304 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_304 : Gate 3 5 [10,10,10,3] t1_304 := gateStep 23 g1_180 (by decide) (by decide +kernel)
private def t1_305 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_305 : Gate 3 5 [10,10,10,5] t1_305 := gateStep 26 g1_182 (by decide) (by decide +kernel)
private def t1_306 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_306 : Gate 3 5 [10,10,10,6] t1_306 := gateStep 26 g1_183 (by decide) (by decide +kernel)
private def t1_307 : List ℕ := [18433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_307 : Gate 3 5 [10,10,10,7] t1_307 := gateStep 27 g1_184 (by decide) (by decide +kernel)
private def t1_308 : List ℕ := [13825]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_308 : Gate 3 5 [10,10,10,10] t1_308 := gateStep 29 g1_185 (by decide) (by decide +kernel)
private def t1_309 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_309 : Gate 3 5 [11,7,7,7] t1_309 := gateStep 23 g1_142 (by decide) (by decide +kernel)
private def t1_310 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_310 : Gate 3 5 [11,8,7,7] t1_310 := gateStep 23 g1_148 (by decide) (by decide +kernel)
private def t1_311 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_311 : Gate 3 5 [11,8,8,6] t1_311 := gateStep 23 g1_151 (by decide) (by decide +kernel)
private def t1_312 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_312 : Gate 3 5 [11,8,8,7] t1_312 := gateStep 25 g1_152 (by decide) (by decide +kernel)
private def t1_313 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_313 : Gate 3 5 [11,8,8,8] t1_313 := gateStep 25 g1_153 (by decide) (by decide +kernel)
private def t1_314 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_314 : Gate 3 5 [11,9,6,6] t1_314 := gateStep 23 g1_155 (by decide) (by decide +kernel)
private def t1_315 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_315 : Gate 3 5 [11,9,8,6] t1_315 := gateStep 24 g1_157 (by decide) (by decide +kernel)
private def t1_316 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_316 : Gate 3 5 [11,9,8,8] t1_316 := gateStep 25 g1_159 (by decide) (by decide +kernel)
private def t1_317 : List ℕ := [18433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_317 : Gate 3 5 [11,9,9,8] t1_317 := gateStep 25 g1_161 (by decide) (by decide +kernel)
private def t1_318 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_318 : Gate 3 5 [11,10,6,6] t1_318 := gateStep 23 g1_167 (by decide) (by decide +kernel)
private def t1_319 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_319 : Gate 3 5 [11,10,8,6] t1_319 := gateStep 25 g1_173 (by decide) (by decide +kernel)
private def t1_320 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_320 : Gate 3 5 [11,10,8,7] t1_320 := gateStep 26 g1_174 (by decide) (by decide +kernel)
private def t1_321 : List ℕ := [18433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_321 : Gate 3 5 [11,10,8,8] t1_321 := gateStep 26 g1_175 (by decide) (by decide +kernel)
private def t1_322 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_322 : Gate 3 5 [11,10,9,6] t1_322 := gateStep 25 g1_176 (by decide) (by decide +kernel)
private def t1_323 : List ℕ := [18433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_323 : Gate 3 5 [11,10,9,7] t1_323 := gateStep 26 g1_177 (by decide) (by decide +kernel)
private def t1_324 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_324 : Gate 3 5 [11,10,10,2] t1_324 := gateStep 23 g1_179 (by decide) (by decide +kernel)
private def t1_325 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_325 : Gate 3 5 [11,10,10,5] t1_325 := gateStep 26 g1_182 (by decide) (by decide +kernel)
private def t1_326 : List ℕ := [18433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_326 : Gate 3 5 [11,10,10,6] t1_326 := gateStep 26 g1_183 (by decide) (by decide +kernel)
private def t1_327 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_327 : Gate 3 5 [11,11,6,6] t1_327 := gateStep 24 g1_189 (by decide) (by decide +kernel)
private def t1_328 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_328 : Gate 3 5 [11,11,7,7] t1_328 := gateStep 25 g1_190 (by decide) (by decide +kernel)
private def t1_329 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_329 : Gate 3 5 [11,11,8,6] t1_329 := gateStep 25 g1_192 (by decide) (by decide +kernel)
private def t1_330 : List ℕ := [18433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_330 : Gate 3 5 [11,11,8,7] t1_330 := gateStep 27 g1_193 (by decide) (by decide +kernel)
private def t1_331 : List ℕ := [18433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_331 : Gate 3 5 [11,11,10,5] t1_331 := gateStep 27 g1_195 (by decide) (by decide +kernel)
private def t1_332 : List ℕ := [18433]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_332 : Gate 3 5 [11,11,11,4] t1_332 := gateStep 27 g1_196 (by decide) (by decide +kernel)
private def t1_333 : List ℕ := [10753]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_333 : Gate 3 5 [11,11,11,9] t1_333 := gateStep 31 g1_197 (by decide) (by decide +kernel)
private def t1_334 : List ℕ := [29185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_334 : Gate 3 5 [12,6,6,6] t1_334 := gateStep 21 g1_139 (by decide) (by decide +kernel)
private def t1_335 : List ℕ := [27649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_335 : Gate 3 5 [12,7,6,6] t1_335 := gateStep 22 g1_140 (by decide) (by decide +kernel)
private def t1_336 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_336 : Gate 3 5 [12,7,7,7] t1_336 := gateStep 23 g1_142 (by decide) (by decide +kernel)
private def t1_337 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_337 : Gate 3 5 [12,8,6,6] t1_337 := gateStep 22 g1_145 (by decide) (by decide +kernel)
private def t1_338 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_338 : Gate 3 5 [12,8,7,5] t1_338 := gateStep 22 g1_146 (by decide) (by decide +kernel)
private def t1_339 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_339 : Gate 3 5 [12,8,7,6] t1_339 := gateStep 22 g1_147 (by decide) (by decide +kernel)
private def t1_340 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_340 : Gate 3 5 [12,8,7,7] t1_340 := gateStep 23 g1_148 (by decide) (by decide +kernel)
private def t1_341 : List ℕ := [29185]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_341 : Gate 3 5 [12,8,8,2] t1_341 := gateStep 21 g1_149 (by decide) (by decide +kernel)
private def t1_342 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_342 : Gate 3 5 [12,8,8,5] t1_342 := gateStep 23 g1_150 (by decide) (by decide +kernel)
private def t1_343 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_343 : Gate 3 5 [12,8,8,6] t1_343 := gateStep 23 g1_151 (by decide) (by decide +kernel)
private def t1_344 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_344 : Gate 3 5 [12,8,8,7] t1_344 := gateStep 25 g1_152 (by decide) (by decide +kernel)
private def t1_345 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_345 : Gate 3 5 [12,9,6,6] t1_345 := gateStep 23 g1_155 (by decide) (by decide +kernel)
private def t1_346 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_346 : Gate 3 5 [12,9,8,6] t1_346 := gateStep 24 g1_157 (by decide) (by decide +kernel)
private def t1_347 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_347 : Gate 3 5 [12,9,8,7] t1_347 := gateStep 25 g1_158 (by decide) (by decide +kernel)
private def t1_348 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_348 : Gate 3 5 [12,9,9,5] t1_348 := gateStep 24 g1_160 (by decide) (by decide +kernel)
private def t1_349 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_349 : Gate 3 5 [12,10,5,5] t1_349 := gateStep 22 g1_164 (by decide) (by decide +kernel)
private def t1_350 : List ℕ := [27649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_350 : Gate 3 5 [12,10,6,3] t1_350 := gateStep 22 g1_165 (by decide) (by decide +kernel)
private def t1_351 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_351 : Gate 3 5 [12,10,6,5] t1_351 := gateStep 23 g1_166 (by decide) (by decide +kernel)
private def t1_352 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_352 : Gate 3 5 [12,10,6,6] t1_352 := gateStep 23 g1_167 (by decide) (by decide +kernel)
private def t1_353 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_353 : Gate 3 5 [12,10,7,5] t1_353 := gateStep 23 g1_168 (by decide) (by decide +kernel)
private def t1_354 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_354 : Gate 3 5 [12,10,7,7] t1_354 := gateStep 25 g1_169 (by decide) (by decide +kernel)
private def t1_355 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_355 : Gate 3 5 [12,10,8,2] t1_355 := gateStep 22 g1_170 (by decide) (by decide +kernel)
private def t1_356 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_356 : Gate 3 5 [12,10,8,3] t1_356 := gateStep 22 g1_171 (by decide) (by decide +kernel)
private def t1_357 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_357 : Gate 3 5 [12,10,8,5] t1_357 := gateStep 25 g1_172 (by decide) (by decide +kernel)
private def t1_358 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_358 : Gate 3 5 [12,10,10,2] t1_358 := gateStep 23 g1_179 (by decide) (by decide +kernel)
private def t1_359 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_359 : Gate 3 5 [12,10,10,3] t1_359 := gateStep 23 g1_180 (by decide) (by decide +kernel)
private def t1_360 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_360 : Gate 3 5 [12,10,10,4] t1_360 := gateStep 26 g1_181 (by decide) (by decide +kernel)
private def t1_361 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_361 : Gate 3 5 [12,11,6,6] t1_361 := gateStep 24 g1_189 (by decide) (by decide +kernel)
private def t1_362 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_362 : Gate 3 5 [12,11,8,5] t1_362 := gateStep 25 g1_191 (by decide) (by decide +kernel)
private def t1_363 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_363 : Gate 3 5 [12,11,10,3] t1_363 := gateStep 24 g1_194 (by decide) (by decide +kernel)
private def t1_364 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_364 : Gate 3 5 [12,12,5,3] t1_364 := gateStep 22 g1_199 (by decide) (by decide +kernel)
private def t1_365 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_365 : Gate 3 5 [12,12,5,5] t1_365 := gateStep 23 g1_200 (by decide) (by decide +kernel)
private def t1_366 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_366 : Gate 3 5 [12,12,6,2] t1_366 := gateStep 23 g1_201 (by decide) (by decide +kernel)
private def t1_367 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_367 : Gate 3 5 [12,12,6,3] t1_367 := gateStep 23 g1_202 (by decide) (by decide +kernel)
private def t1_368 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_368 : Gate 3 5 [12,12,6,5] t1_368 := gateStep 25 g1_203 (by decide) (by decide +kernel)
private def t1_369 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_369 : Gate 3 5 [12,12,7,2] t1_369 := gateStep 23 g1_204 (by decide) (by decide +kernel)
private def t1_370 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_370 : Gate 3 5 [12,12,7,5] t1_370 := gateStep 25 g1_205 (by decide) (by decide +kernel)
private def t1_371 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_371 : Gate 3 5 [12,12,8,2] t1_371 := gateStep 23 g1_206 (by decide) (by decide +kernel)
private def t1_372 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_372 : Gate 3 5 [12,12,8,3] t1_372 := gateStep 23 g1_207 (by decide) (by decide +kernel)
private def t1_373 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_373 : Gate 3 5 [12,12,8,4] t1_373 := gateStep 26 g1_208 (by decide) (by decide +kernel)
private def t1_374 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_374 : Gate 3 5 [12,12,9,2] t1_374 := gateStep 25 g1_209 (by decide) (by decide +kernel)
private def t1_375 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_375 : Gate 3 5 [12,12,9,3] t1_375 := gateStep 25 g1_210 (by decide) (by decide +kernel)
private def t1_376 : List ℕ := [19969]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_376 : Gate 3 5 [12,12,10,2] t1_376 := gateStep 25 g1_211 (by decide) (by decide +kernel)
private def t1_377 : List ℕ := [27649]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_377 : Gate 3 5 [13,6,6,6] t1_377 := gateStep 21 g1_139 (by decide) (by decide +kernel)
private def t1_378 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_378 : Gate 3 5 [13,7,6,6] t1_378 := gateStep 22 g1_140 (by decide) (by decide +kernel)
private def t1_379 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_379 : Gate 3 5 [13,7,7,7] t1_379 := gateStep 23 g1_142 (by decide) (by decide +kernel)
private def t1_380 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_380 : Gate 3 5 [13,8,6,6] t1_380 := gateStep 22 g1_145 (by decide) (by decide +kernel)
private def t1_381 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_381 : Gate 3 5 [13,8,7,6] t1_381 := gateStep 22 g1_147 (by decide) (by decide +kernel)
private def t1_382 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_382 : Gate 3 5 [13,8,7,7] t1_382 := gateStep 23 g1_148 (by decide) (by decide +kernel)
private def t1_383 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_383 : Gate 3 5 [13,8,8,5] t1_383 := gateStep 23 g1_150 (by decide) (by decide +kernel)
private def t1_384 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_384 : Gate 3 5 [13,8,8,6] t1_384 := gateStep 23 g1_151 (by decide) (by decide +kernel)
private def t1_385 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_385 : Gate 3 5 [13,9,6,6] t1_385 := gateStep 23 g1_155 (by decide) (by decide +kernel)
private def t1_386 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_386 : Gate 3 5 [13,10,6,6] t1_386 := gateStep 23 g1_167 (by decide) (by decide +kernel)
private def t1_387 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_387 : Gate 3 5 [13,12,5,5] t1_387 := gateStep 23 g1_200 (by decide) (by decide +kernel)
private def t1_388 : List ℕ := [21505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_388 : Gate 3 5 [13,12,8,2] t1_388 := gateStep 23 g1_206 (by decide) (by decide +kernel)
private def t1_389 : List ℕ := [26113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_389 : Gate 3 5 [14,6,6,6] t1_389 := gateStep 21 g1_139 (by decide) (by decide +kernel)
private def t1_390 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_390 : Gate 3 5 [14,7,7,5] t1_390 := gateStep 22 g1_141 (by decide) (by decide +kernel)
private def t1_391 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_391 : Gate 3 5 [14,8,6,6] t1_391 := gateStep 22 g1_145 (by decide) (by decide +kernel)
private def t1_392 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_392 : Gate 3 5 [14,8,7,5] t1_392 := gateStep 22 g1_146 (by decide) (by decide +kernel)
private def t1_393 : List ℕ := [23041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_393 : Gate 3 5 [14,10,5,5] t1_393 := gateStep 22 g1_164 (by decide) (by decide +kernel)
private def t1_394 : List ℕ := [24577]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_394 : Gate 3 5 [15,6,6,6] t1_394 := gateStep 21 g1_139 (by decide) (by decide +kernel)
private def t1_395 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_395 : Gate 3 5 [5,9,10,12,12] t1_395 := gateStep 40 g1_278 (by decide) (by decide +kernel)
private def t1_396 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_396 : Gate 3 5 [6,6,12,12,12] t1_396 := gateStep 39 g1_261 (by decide) (by decide +kernel)
private def t1_397 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_397 : Gate 3 5 [6,7,7,12,16] t1_397 := gateStep 38 g1_262 (by decide) (by decide +kernel)
private def t1_398 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_398 : Gate 3 5 [6,7,7,14,14] t1_398 := gateStep 39 g1_263 (by decide) (by decide +kernel)
private def t1_399 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_399 : Gate 3 5 [6,7,10,10,15] t1_399 := gateStep 40 g1_264 (by decide) (by decide +kernel)
private def t1_400 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_400 : Gate 3 5 [6,7,10,12,13] t1_400 := gateStep 40 g1_265 (by decide) (by decide +kernel)
private def t1_401 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_401 : Gate 3 5 [6,7,11,12,12] t1_401 := gateStep 39 g1_266 (by decide) (by decide +kernel)
private def t1_402 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_402 : Gate 3 5 [6,8,10,12,12] t1_402 := gateStep 39 g1_271 (by decide) (by decide +kernel)
private def t1_403 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_403 : Gate 3 5 [6,9,9,12,12] t1_403 := gateStep 39 g1_276 (by decide) (by decide +kernel)
private def t1_404 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_404 : Gate 3 5 [6,11,11,11,9] t1_404 := gateStep 41 g1_333 (by decide) (by decide +kernel)
private def t1_405 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_405 : Gate 3 5 [8,8,8,12,12] t1_405 := gateStep 38 g1_270 (by decide) (by decide +kernel)
private def t1_406 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_406 : Gate 3 5 [8,10,10,10,10] t1_406 := gateStep 37 g1_308 (by decide) (by decide +kernel)
private def t1_407 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_407 : Gate 3 5 [9,9,10,10,10] t1_407 := gateStep 36 g1_277 (by decide) (by decide +kernel)
private def t1_408 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_408 : Gate 3 5 [11,10,9,9,9] t1_408 := gateStep 36 g1_291 (by decide) (by decide +kernel)
private def t1_409 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_409 : Gate 3 5 [11,10,10,9,8] t1_409 := gateStep 34 g1_302 (by decide) (by decide +kernel)
private def t1_410 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_410 : Gate 3 5 [11,10,10,10,7] t1_410 := gateStep 35 g1_307 (by decide) (by decide +kernel)
private def t1_411 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_411 : Gate 3 5 [11,11,9,9,8] t1_411 := gateStep 33 g1_317 (by decide) (by decide +kernel)
private def t1_412 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_412 : Gate 3 5 [11,11,10,8,8] t1_412 := gateStep 35 g1_321 (by decide) (by decide +kernel)
private def t1_413 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_413 : Gate 3 5 [11,11,10,9,7] t1_413 := gateStep 35 g1_323 (by decide) (by decide +kernel)
private def t1_414 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_414 : Gate 3 5 [11,11,10,10,6] t1_414 := gateStep 35 g1_326 (by decide) (by decide +kernel)
private def t1_415 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_415 : Gate 3 5 [11,11,11,8,7] t1_415 := gateStep 36 g1_330 (by decide) (by decide +kernel)
private def t1_416 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_416 : Gate 3 5 [11,11,11,10,5] t1_416 := gateStep 36 g1_331 (by decide) (by decide +kernel)
private def t1_417 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_417 : Gate 3 5 [11,11,11,11,4] t1_417 := gateStep 36 g1_332 (by decide) (by decide +kernel)
private def t1_418 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_418 : Gate 3 5 [12,9,9,9,9] t1_418 := gateStep 35 g1_275 (by decide) (by decide +kernel)
private def t1_419 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_419 : Gate 3 5 [12,10,9,9,8] t1_419 := gateStep 32 g1_290 (by decide) (by decide +kernel)
private def t1_420 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_420 : Gate 3 5 [12,10,10,8,8] t1_420 := gateStep 34 g1_299 (by decide) (by decide +kernel)
private def t1_421 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_421 : Gate 3 5 [12,10,10,9,7] t1_421 := gateStep 34 g1_301 (by decide) (by decide +kernel)
private def t1_422 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_422 : Gate 3 5 [12,10,10,10,6] t1_422 := gateStep 34 g1_306 (by decide) (by decide +kernel)
private def t1_423 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_423 : Gate 3 5 [12,11,9,8,8] t1_423 := gateStep 33 g1_316 (by decide) (by decide +kernel)
private def t1_424 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_424 : Gate 3 5 [12,11,10,8,7] t1_424 := gateStep 35 g1_320 (by decide) (by decide +kernel)
private def t1_425 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_425 : Gate 3 5 [12,11,10,9,6] t1_425 := gateStep 33 g1_322 (by decide) (by decide +kernel)
private def t1_426 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_426 : Gate 3 5 [12,11,10,10,5] t1_426 := gateStep 35 g1_325 (by decide) (by decide +kernel)
private def t1_427 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_427 : Gate 3 5 [12,11,11,7,7] t1_427 := gateStep 33 g1_328 (by decide) (by decide +kernel)
private def t1_428 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_428 : Gate 3 5 [12,11,11,8,6] t1_428 := gateStep 33 g1_329 (by decide) (by decide +kernel)
private def t1_429 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_429 : Gate 3 5 [12,12,9,8,7] t1_429 := gateStep 34 g1_347 (by decide) (by decide +kernel)
private def t1_430 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_430 : Gate 3 5 [12,12,10,7,7] t1_430 := gateStep 34 g1_354 (by decide) (by decide +kernel)
private def t1_431 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_431 : Gate 3 5 [12,12,10,10,4] t1_431 := gateStep 35 g1_360 (by decide) (by decide +kernel)
private def t1_432 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_432 : Gate 3 5 [12,12,11,8,5] t1_432 := gateStep 34 g1_362 (by decide) (by decide +kernel)
private def t1_433 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_433 : Gate 3 5 [12,12,11,10,3] t1_433 := gateStep 33 g1_363 (by decide) (by decide +kernel)
private def t1_434 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_434 : Gate 3 5 [12,12,12,7,5] t1_434 := gateStep 34 g1_370 (by decide) (by decide +kernel)
private def t1_435 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_435 : Gate 3 5 [12,12,12,8,4] t1_435 := gateStep 35 g1_373 (by decide) (by decide +kernel)
private def t1_436 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_436 : Gate 3 5 [12,12,12,9,3] t1_436 := gateStep 34 g1_375 (by decide) (by decide +kernel)
private def t1_437 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_437 : Gate 3 5 [12,12,12,10,2] t1_437 := gateStep 34 g1_376 (by decide) (by decide +kernel)
private def t1_438 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_438 : Gate 3 5 [13,9,9,9,8] t1_438 := gateStep 31 g1_274 (by decide) (by decide +kernel)
private def t1_439 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_439 : Gate 3 5 [13,10,9,8,8] t1_439 := gateStep 32 g1_289 (by decide) (by decide +kernel)
private def t1_440 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_440 : Gate 3 5 [13,10,10,8,7] t1_440 := gateStep 34 g1_298 (by decide) (by decide +kernel)
private def t1_441 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_441 : Gate 3 5 [13,10,10,9,6] t1_441 := gateStep 32 g1_300 (by decide) (by decide +kernel)
private def t1_442 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_442 : Gate 3 5 [13,10,10,10,5] t1_442 := gateStep 34 g1_305 (by decide) (by decide +kernel)
private def t1_443 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_443 : Gate 3 5 [13,11,8,8,8] t1_443 := gateStep 33 g1_313 (by decide) (by decide +kernel)
private def t1_444 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_444 : Gate 3 5 [13,11,10,8,6] t1_444 := gateStep 33 g1_319 (by decide) (by decide +kernel)
private def t1_445 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_445 : Gate 3 5 [13,12,8,8,7] t1_445 := gateStep 34 g1_344 (by decide) (by decide +kernel)
private def t1_446 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_446 : Gate 3 5 [13,12,9,8,6] t1_446 := gateStep 33 g1_346 (by decide) (by decide +kernel)
private def t1_447 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_447 : Gate 3 5 [13,12,9,9,5] t1_447 := gateStep 33 g1_348 (by decide) (by decide +kernel)
private def t1_448 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_448 : Gate 3 5 [13,12,10,8,5] t1_448 := gateStep 34 g1_357 (by decide) (by decide +kernel)
private def t1_449 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_449 : Gate 3 5 [13,12,10,10,3] t1_449 := gateStep 31 g1_359 (by decide) (by decide +kernel)
private def t1_450 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_450 : Gate 3 5 [13,12,11,6,6] t1_450 := gateStep 33 g1_361 (by decide) (by decide +kernel)
private def t1_451 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_451 : Gate 3 5 [13,12,12,6,5] t1_451 := gateStep 34 g1_368 (by decide) (by decide +kernel)
private def t1_452 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_452 : Gate 3 5 [13,12,12,8,3] t1_452 := gateStep 31 g1_372 (by decide) (by decide +kernel)
private def t1_453 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_453 : Gate 3 5 [13,12,12,9,2] t1_453 := gateStep 34 g1_374 (by decide) (by decide +kernel)
private def t1_454 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_454 : Gate 3 5 [13,13,8,7,7] t1_454 := gateStep 32 g1_382 (by decide) (by decide +kernel)
private def t1_455 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_455 : Gate 3 5 [13,13,8,8,6] t1_455 := gateStep 32 g1_384 (by decide) (by decide +kernel)
private def t1_456 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_456 : Gate 3 5 [13,13,10,6,6] t1_456 := gateStep 32 g1_386 (by decide) (by decide +kernel)
private def t1_457 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_457 : Gate 3 5 [13,13,12,5,5] t1_457 := gateStep 32 g1_387 (by decide) (by decide +kernel)
private def t1_458 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_458 : Gate 3 5 [13,13,12,8,2] t1_458 := gateStep 32 g1_388 (by decide) (by decide +kernel)
private def t1_459 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_459 : Gate 3 5 [14,9,9,8,8] t1_459 := gateStep 31 g1_273 (by decide) (by decide +kernel)
private def t1_460 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_460 : Gate 3 5 [14,10,8,8,8] t1_460 := gateStep 32 g1_285 (by decide) (by decide +kernel)
private def t1_461 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_461 : Gate 3 5 [14,10,10,7,7] t1_461 := gateStep 32 g1_295 (by decide) (by decide +kernel)
private def t1_462 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_462 : Gate 3 5 [14,10,10,8,6] t1_462 := gateStep 32 g1_297 (by decide) (by decide +kernel)
private def t1_463 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_463 : Gate 3 5 [14,11,8,8,7] t1_463 := gateStep 33 g1_312 (by decide) (by decide +kernel)
private def t1_464 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_464 : Gate 3 5 [14,11,9,8,6] t1_464 := gateStep 32 g1_315 (by decide) (by decide +kernel)
private def t1_465 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_465 : Gate 3 5 [14,11,11,6,6] t1_465 := gateStep 32 g1_327 (by decide) (by decide +kernel)
private def t1_466 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_466 : Gate 3 5 [14,12,8,7,7] t1_466 := gateStep 31 g1_340 (by decide) (by decide +kernel)
private def t1_467 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_467 : Gate 3 5 [14,12,8,8,6] t1_467 := gateStep 31 g1_343 (by decide) (by decide +kernel)
private def t1_468 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_468 : Gate 3 5 [14,12,10,6,6] t1_468 := gateStep 31 g1_352 (by decide) (by decide +kernel)
private def t1_469 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_469 : Gate 3 5 [14,12,10,7,5] t1_469 := gateStep 31 g1_353 (by decide) (by decide +kernel)
private def t1_470 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_470 : Gate 3 5 [14,12,10,10,2] t1_470 := gateStep 31 g1_358 (by decide) (by decide +kernel)
private def t1_471 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_471 : Gate 3 5 [14,12,12,5,5] t1_471 := gateStep 31 g1_365 (by decide) (by decide +kernel)
private def t1_472 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_472 : Gate 3 5 [14,12,12,8,2] t1_472 := gateStep 31 g1_371 (by decide) (by decide +kernel)
private def t1_473 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_473 : Gate 3 5 [14,13,7,7,7] t1_473 := gateStep 32 g1_379 (by decide) (by decide +kernel)
private def t1_474 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_474 : Gate 3 5 [14,13,8,7,6] t1_474 := gateStep 31 g1_381 (by decide) (by decide +kernel)
private def t1_475 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_475 : Gate 3 5 [14,13,8,8,5] t1_475 := gateStep 32 g1_383 (by decide) (by decide +kernel)
private def t1_476 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_476 : Gate 3 5 [14,13,9,6,6] t1_476 := gateStep 32 g1_385 (by decide) (by decide +kernel)
private def t1_477 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_477 : Gate 3 5 [14,14,8,6,6] t1_477 := gateStep 32 g1_391 (by decide) (by decide +kernel)
private def t1_478 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_478 : Gate 3 5 [14,14,8,7,5] t1_478 := gateStep 32 g1_392 (by decide) (by decide +kernel)
private def t1_479 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_479 : Gate 3 5 [14,14,10,5,5] t1_479 := gateStep 32 g1_393 (by decide) (by decide +kernel)
private def t1_480 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_480 : Gate 3 5 [15,9,8,8,8] t1_480 := gateStep 31 g1_272 (by decide) (by decide +kernel)
private def t1_481 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_481 : Gate 3 5 [15,10,8,8,7] t1_481 := gateStep 32 g1_284 (by decide) (by decide +kernel)
private def t1_482 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_482 : Gate 3 5 [15,10,9,7,7] t1_482 := gateStep 31 g1_287 (by decide) (by decide +kernel)
private def t1_483 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_483 : Gate 3 5 [15,10,9,8,6] t1_483 := gateStep 31 g1_288 (by decide) (by decide +kernel)
private def t1_484 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_484 : Gate 3 5 [15,10,10,8,5] t1_484 := gateStep 32 g1_296 (by decide) (by decide +kernel)
private def t1_485 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_485 : Gate 3 5 [15,10,10,10,3] t1_485 := gateStep 30 g1_304 (by decide) (by decide +kernel)
private def t1_486 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_486 : Gate 3 5 [15,11,8,7,7] t1_486 := gateStep 31 g1_310 (by decide) (by decide +kernel)
private def t1_487 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_487 : Gate 3 5 [15,11,8,8,6] t1_487 := gateStep 31 g1_311 (by decide) (by decide +kernel)
private def t1_488 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_488 : Gate 3 5 [15,11,10,6,6] t1_488 := gateStep 31 g1_318 (by decide) (by decide +kernel)
private def t1_489 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_489 : Gate 3 5 [15,11,10,10,2] t1_489 := gateStep 31 g1_324 (by decide) (by decide +kernel)
private def t1_490 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_490 : Gate 3 5 [15,12,7,7,7] t1_490 := gateStep 31 g1_336 (by decide) (by decide +kernel)
private def t1_491 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_491 : Gate 3 5 [15,12,8,7,6] t1_491 := gateStep 30 g1_339 (by decide) (by decide +kernel)
private def t1_492 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_492 : Gate 3 5 [15,12,8,8,5] t1_492 := gateStep 31 g1_342 (by decide) (by decide +kernel)
private def t1_493 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_493 : Gate 3 5 [15,12,9,6,6] t1_493 := gateStep 31 g1_345 (by decide) (by decide +kernel)
private def t1_494 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_494 : Gate 3 5 [15,12,10,6,5] t1_494 := gateStep 31 g1_351 (by decide) (by decide +kernel)
private def t1_495 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_495 : Gate 3 5 [15,12,10,8,3] t1_495 := gateStep 30 g1_356 (by decide) (by decide +kernel)
private def t1_496 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_496 : Gate 3 5 [15,12,12,6,3] t1_496 := gateStep 31 g1_367 (by decide) (by decide +kernel)
private def t1_497 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_497 : Gate 3 5 [15,12,12,7,2] t1_497 := gateStep 31 g1_369 (by decide) (by decide +kernel)
private def t1_498 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_498 : Gate 3 5 [15,13,8,6,6] t1_498 := gateStep 31 g1_380 (by decide) (by decide +kernel)
private def t1_499 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_499 : Gate 3 5 [15,14,7,7,5] t1_499 := gateStep 32 g1_390 (by decide) (by decide +kernel)
private def t1_500 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_500 : Gate 3 5 [15,15,6,6,6] t1_500 := gateStep 31 g1_394 (by decide) (by decide +kernel)
private def t1_501 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_501 : Gate 3 5 [16,8,8,8,8] t1_501 := gateStep 31 g1_269 (by decide) (by decide +kernel)
private def t1_502 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_502 : Gate 3 5 [16,10,8,7,7] t1_502 := gateStep 30 g1_282 (by decide) (by decide +kernel)
private def t1_503 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_503 : Gate 3 5 [16,10,8,8,6] t1_503 := gateStep 30 g1_283 (by decide) (by decide +kernel)
private def t1_504 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_504 : Gate 3 5 [16,10,10,6,6] t1_504 := gateStep 30 g1_293 (by decide) (by decide +kernel)
private def t1_505 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_505 : Gate 3 5 [16,10,10,7,5] t1_505 := gateStep 30 g1_294 (by decide) (by decide +kernel)
private def t1_506 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_506 : Gate 3 5 [16,10,10,10,2] t1_506 := gateStep 30 g1_303 (by decide) (by decide +kernel)
private def t1_507 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_507 : Gate 3 5 [16,11,7,7,7] t1_507 := gateStep 31 g1_309 (by decide) (by decide +kernel)
private def t1_508 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_508 : Gate 3 5 [16,11,9,6,6] t1_508 := gateStep 31 g1_314 (by decide) (by decide +kernel)
private def t1_509 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_509 : Gate 3 5 [16,12,8,6,6] t1_509 := gateStep 30 g1_337 (by decide) (by decide +kernel)
private def t1_510 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_510 : Gate 3 5 [16,12,8,7,5] t1_510 := gateStep 30 g1_338 (by decide) (by decide +kernel)
private def t1_511 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_511 : Gate 3 5 [16,12,10,5,5] t1_511 := gateStep 30 g1_349 (by decide) (by decide +kernel)
private def t1_512 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_512 : Gate 3 5 [16,12,10,8,2] t1_512 := gateStep 30 g1_355 (by decide) (by decide +kernel)
private def t1_513 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_513 : Gate 3 5 [16,12,12,5,3] t1_513 := gateStep 30 g1_364 (by decide) (by decide +kernel)
private def t1_514 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_514 : Gate 3 5 [16,12,12,6,2] t1_514 := gateStep 31 g1_366 (by decide) (by decide +kernel)
private def t1_515 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_515 : Gate 3 5 [16,13,7,6,6] t1_515 := gateStep 31 g1_378 (by decide) (by decide +kernel)
private def t1_516 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_516 : Gate 3 5 [16,14,6,6,6] t1_516 := gateStep 31 g1_389 (by decide) (by decide +kernel)
private def t1_517 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_517 : Gate 3 5 [17,10,7,7,7] t1_517 := gateStep 30 g1_280 (by decide) (by decide +kernel)
private def t1_518 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_518 : Gate 3 5 [17,10,9,6,6] t1_518 := gateStep 30 g1_286 (by decide) (by decide +kernel)
private def t1_519 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_519 : Gate 3 5 [17,10,10,6,5] t1_519 := gateStep 30 g1_292 (by decide) (by decide +kernel)
private def t1_520 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_520 : Gate 3 5 [17,12,7,6,6] t1_520 := gateStep 30 g1_335 (by decide) (by decide +kernel)
private def t1_521 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_521 : Gate 3 5 [17,12,10,6,3] t1_521 := gateStep 30 g1_350 (by decide) (by decide +kernel)
private def t1_522 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_522 : Gate 3 5 [17,13,6,6,6] t1_522 := gateStep 30 g1_377 (by decide) (by decide +kernel)
private def t1_523 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_523 : Gate 3 5 [18,8,8,8,6] t1_523 := gateStep 28 g1_268 (by decide) (by decide +kernel)
private def t1_524 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_524 : Gate 3 5 [18,10,8,6,6] t1_524 := gateStep 29 g1_281 (by decide) (by decide +kernel)
private def t1_525 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_525 : Gate 3 5 [18,12,6,6,6] t1_525 := gateStep 29 g1_334 (by decide) (by decide +kernel)
private def t1_526 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_526 : Gate 3 5 [18,12,8,8,2] t1_526 := gateStep 29 g1_341 (by decide) (by decide +kernel)
private def t1_527 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_527 : Gate 3 5 [20,8,8,6,6] t1_527 := gateStep 27 g1_267 (by decide) (by decide +kernel)
private def t1_528 : List ℕ := [1537]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g1_528 : Gate 3 5 [20,10,6,6,6] t1_528 := gateStep 27 g1_279 (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start0 : Starts [16,16,16] := gateStart g1_90 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start1 : Starts [5,12,15,16] := gateStart g1_246 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start2 : Starts [5,14,14,15] := gateStart g1_233 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start3 : Starts [6,10,12,20] := gateStart g1_260 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start4 : Starts [6,10,15,17] := gateStart g1_253 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start5 : Starts [6,10,16,16] := gateStart g1_248 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start6 : Starts [6,12,12,18] := gateStart g1_256 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start7 : Starts [6,12,13,17] := gateStart g1_252 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start8 : Starts [6,12,14,16] := gateStart g1_244 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start9 : Starts [6,12,15,15] := gateStart g1_235 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start10 : Starts [6,13,13,16] := gateStart g1_242 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start11 : Starts [6,14,14,14] := gateStart g1_225 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start12 : Starts [7,10,15,16] := gateStart g1_245 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start13 : Starts [7,12,12,17] := gateStart g1_251 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start14 : Starts [7,12,13,16] := gateStart g1_241 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start15 : Starts [7,12,14,15] := gateStart g1_232 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start16 : Starts [7,13,14,14] := gateStart g1_224 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start17 : Starts [8,8,12,20] := gateStart g1_259 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start18 : Starts [8,8,14,18] := gateStart g1_257 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start19 : Starts [8,8,16,16] := gateStart g1_247 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start20 : Starts [8,10,10,20] := gateStart g1_258 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start21 : Starts [8,10,12,18] := gateStart g1_255 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start22 : Starts [8,10,14,16] := gateStart g1_243 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start23 : Starts [8,10,15,15] := gateStart g1_234 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start24 : Starts [8,11,14,15] := gateStart g1_231 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start25 : Starts [8,12,12,16] := gateStart g1_239 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start26 : Starts [8,12,13,15] := gateStart g1_230 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start27 : Starts [8,12,14,14] := gateStart g1_223 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start28 : Starts [8,13,13,14] := gateStart g1_220 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start29 : Starts [9,10,12,17] := gateStart g1_250 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start30 : Starts [9,10,13,16] := gateStart g1_240 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start31 : Starts [9,11,12,16] := gateStart g1_238 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start32 : Starts [9,11,14,14] := gateStart g1_222 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start33 : Starts [9,12,12,15] := gateStart g1_228 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start34 : Starts [9,12,13,14] := gateStart g1_219 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start35 : Starts [9,13,13,13] := gateStart g1_216 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start36 : Starts [10,10,10,18] := gateStart g1_254 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start37 : Starts [10,10,11,17] := gateStart g1_249 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start38 : Starts [10,10,12,16] := gateStart g1_237 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start39 : Starts [10,10,13,15] := gateStart g1_229 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start40 : Starts [10,10,14,14] := gateStart g1_221 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start41 : Starts [10,11,11,16] := gateStart g1_236 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start42 : Starts [10,11,12,15] := gateStart g1_227 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start43 : Starts [10,12,12,14] := gateStart g1_218 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start44 : Starts [10,12,13,13] := gateStart g1_215 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start45 : Starts [11,11,11,15] := gateStart g1_226 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start46 : Starts [11,11,12,14] := gateStart g1_217 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start47 : Starts [11,12,12,13] := gateStart g1_213 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start48 : Starts [12,12,12,12] := gateStart g1_214 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start49 : Starts [2,6,12,12,16] := gateStart g1_514 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start50 : Starts [2,7,12,12,15] := gateStart g1_497 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start51 : Starts [2,8,8,12,18] := gateStart g1_526 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start52 : Starts [2,8,10,12,16] := gateStart g1_512 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start53 : Starts [2,8,12,12,14] := gateStart g1_472 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start54 : Starts [2,8,12,13,13] := gateStart g1_458 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start55 : Starts [2,9,12,12,13] := gateStart g1_453 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start56 : Starts [2,10,10,10,16] := gateStart g1_506 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start57 : Starts [2,10,10,11,15] := gateStart g1_489 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start58 : Starts [2,10,10,12,14] := gateStart g1_470 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start59 : Starts [2,10,12,12,12] := gateStart g1_437 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start60 : Starts [3,5,12,12,16] := gateStart g1_513 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start61 : Starts [3,6,10,12,17] := gateStart g1_521 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start62 : Starts [3,6,12,12,15] := gateStart g1_496 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start63 : Starts [3,8,10,12,15] := gateStart g1_495 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start64 : Starts [3,8,12,12,13] := gateStart g1_452 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start65 : Starts [3,9,12,12,12] := gateStart g1_436 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start66 : Starts [3,10,10,10,15] := gateStart g1_485 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start67 : Starts [3,10,10,12,13] := gateStart g1_449 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start68 : Starts [3,10,11,12,12] := gateStart g1_433 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start69 : Starts [4,8,12,12,12] := gateStart g1_435 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start70 : Starts [4,10,10,12,12] := gateStart g1_431 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start71 : Starts [4,11,11,11,11] := gateStart g1_417 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start72 : Starts [5,5,10,12,16] := gateStart g1_511 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start73 : Starts [5,5,10,14,14] := gateStart g1_479 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start74 : Starts [5,5,12,12,14] := gateStart g1_471 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start75 : Starts [5,5,12,13,13] := gateStart g1_457 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start76 : Starts [5,6,10,10,17] := gateStart g1_519 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start77 : Starts [5,6,10,12,15] := gateStart g1_494 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start78 : Starts [5,6,12,12,13] := gateStart g1_451 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start79 : Starts [5,7,7,14,15] := gateStart g1_499 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start80 : Starts [5,7,8,12,16] := gateStart g1_510 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start81 : Starts [5,7,8,14,14] := gateStart g1_478 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start82 : Starts [5,7,10,10,16] := gateStart g1_505 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start83 : Starts [5,7,10,12,14] := gateStart g1_469 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start84 : Starts [5,7,12,12,12] := gateStart g1_434 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start85 : Starts [5,8,8,12,15] := gateStart g1_492 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start86 : Starts [5,8,8,13,14] := gateStart g1_475 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start87 : Starts [5,8,10,10,15] := gateStart g1_484 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start88 : Starts [5,8,10,12,13] := gateStart g1_448 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start89 : Starts [5,8,11,12,12] := gateStart g1_432 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start90 : Starts [5,9,9,12,13] := gateStart g1_447 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start91 : Starts [5,9,10,12,12] := gateStart g1_395 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start92 : Starts [5,10,10,10,13] := gateStart g1_442 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start93 : Starts [5,10,10,11,12] := gateStart g1_426 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start94 : Starts [5,10,11,11,11] := gateStart g1_416 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start95 : Starts [6,6,6,10,20] := gateStart g1_528 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start96 : Starts [6,6,6,12,18] := gateStart g1_525 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start97 : Starts [6,6,6,13,17] := gateStart g1_522 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start98 : Starts [6,6,6,14,16] := gateStart g1_516 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start99 : Starts [6,6,6,15,15] := gateStart g1_500 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start100 : Starts [6,6,7,12,17] := gateStart g1_520 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start101 : Starts [6,6,7,13,16] := gateStart g1_515 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start102 : Starts [6,6,8,8,20] := gateStart g1_527 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start103 : Starts [6,6,8,10,18] := gateStart g1_524 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start104 : Starts [6,6,8,12,16] := gateStart g1_509 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start105 : Starts [6,6,8,13,15] := gateStart g1_498 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start106 : Starts [6,6,8,14,14] := gateStart g1_477 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start107 : Starts [6,6,9,10,17] := gateStart g1_518 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start108 : Starts [6,6,9,11,16] := gateStart g1_508 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start109 : Starts [6,6,9,12,15] := gateStart g1_493 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start110 : Starts [6,6,9,13,14] := gateStart g1_476 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start111 : Starts [6,6,10,10,16] := gateStart g1_504 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start112 : Starts [6,6,10,11,15] := gateStart g1_488 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start113 : Starts [6,6,10,12,14] := gateStart g1_468 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start114 : Starts [6,6,10,13,13] := gateStart g1_456 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start115 : Starts [6,6,11,11,14] := gateStart g1_465 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start116 : Starts [6,6,11,12,13] := gateStart g1_450 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start117 : Starts [6,6,12,12,12] := gateStart g1_396 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start118 : Starts [6,7,7,12,16] := gateStart g1_397 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start119 : Starts [6,7,7,14,14] := gateStart g1_398 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start120 : Starts [6,7,8,12,15] := gateStart g1_491 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start121 : Starts [6,7,8,13,14] := gateStart g1_474 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start122 : Starts [6,7,10,10,15] := gateStart g1_399 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start123 : Starts [6,7,10,12,13] := gateStart g1_400 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start124 : Starts [6,7,11,12,12] := gateStart g1_401 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start125 : Starts [6,8,8,8,18] := gateStart g1_523 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start126 : Starts [6,8,8,10,16] := gateStart g1_503 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start127 : Starts [6,8,8,11,15] := gateStart g1_487 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start128 : Starts [6,8,8,12,14] := gateStart g1_467 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start129 : Starts [6,8,8,13,13] := gateStart g1_455 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start130 : Starts [6,8,9,10,15] := gateStart g1_483 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start131 : Starts [6,8,9,11,14] := gateStart g1_464 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start132 : Starts [6,8,9,12,13] := gateStart g1_446 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start133 : Starts [6,8,10,10,14] := gateStart g1_462 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start134 : Starts [6,8,10,11,13] := gateStart g1_444 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start135 : Starts [6,8,10,12,12] := gateStart g1_402 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start136 : Starts [6,8,11,11,12] := gateStart g1_428 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start137 : Starts [6,9,9,12,12] := gateStart g1_403 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start138 : Starts [6,9,10,10,13] := gateStart g1_441 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start139 : Starts [6,9,10,11,12] := gateStart g1_425 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start140 : Starts [6,9,11,11,11] := gateStart g1_404 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start141 : Starts [6,10,10,10,12] := gateStart g1_422 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start142 : Starts [6,10,10,11,11] := gateStart g1_414 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start143 : Starts [7,7,7,10,17] := gateStart g1_517 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start144 : Starts [7,7,7,11,16] := gateStart g1_507 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start145 : Starts [7,7,7,12,15] := gateStart g1_490 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start146 : Starts [7,7,7,13,14] := gateStart g1_473 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start147 : Starts [7,7,8,10,16] := gateStart g1_502 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start148 : Starts [7,7,8,11,15] := gateStart g1_486 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start149 : Starts [7,7,8,12,14] := gateStart g1_466 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start150 : Starts [7,7,8,13,13] := gateStart g1_454 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start151 : Starts [7,7,9,10,15] := gateStart g1_482 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start152 : Starts [7,7,10,10,14] := gateStart g1_461 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start153 : Starts [7,7,10,12,12] := gateStart g1_430 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start154 : Starts [7,7,11,11,12] := gateStart g1_427 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start155 : Starts [7,8,8,10,15] := gateStart g1_481 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start156 : Starts [7,8,8,11,14] := gateStart g1_463 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start157 : Starts [7,8,8,12,13] := gateStart g1_445 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start158 : Starts [7,8,9,12,12] := gateStart g1_429 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start159 : Starts [7,8,10,10,13] := gateStart g1_440 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start160 : Starts [7,8,10,11,12] := gateStart g1_424 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start161 : Starts [7,8,11,11,11] := gateStart g1_415 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start162 : Starts [7,9,10,10,12] := gateStart g1_421 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start163 : Starts [7,9,10,11,11] := gateStart g1_413 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start164 : Starts [7,10,10,10,11] := gateStart g1_410 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start165 : Starts [8,8,8,8,16] := gateStart g1_501 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start166 : Starts [8,8,8,9,15] := gateStart g1_480 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start167 : Starts [8,8,8,10,14] := gateStart g1_460 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start168 : Starts [8,8,8,11,13] := gateStart g1_443 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start169 : Starts [8,8,8,12,12] := gateStart g1_405 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start170 : Starts [8,8,9,9,14] := gateStart g1_459 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start171 : Starts [8,8,9,10,13] := gateStart g1_439 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start172 : Starts [8,8,9,11,12] := gateStart g1_423 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start173 : Starts [8,8,10,10,12] := gateStart g1_420 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start174 : Starts [8,8,10,11,11] := gateStart g1_412 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start175 : Starts [8,9,9,9,13] := gateStart g1_438 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start176 : Starts [8,9,9,10,12] := gateStart g1_419 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start177 : Starts [8,9,9,11,11] := gateStart g1_411 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start178 : Starts [8,9,10,10,11] := gateStart g1_409 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start179 : Starts [8,10,10,10,10] := gateStart g1_406 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start180 : Starts [9,9,9,9,12] := gateStart g1_418 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start181 : Starts [9,9,9,10,11] := gateStart g1_408 (by decide) (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start182 : Starts [9,9,10,10,10] := gateStart g1_407 (by decide) (by decide)
end ToroidalSide48Histogram

namespace ToroidalSide48Histogram


def col3_16 : List (List ℕ) := [[16,16,16]]

theorem start3_16 {c : List ℕ} (mem : c∈col3_16) : Starts c := by
  simp only [col3_16,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact start0

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram


def col4_5 : List (List ℕ) := [[5,12,15,16],[5,14,14,15]]

theorem start4_5 {c : List ℕ} (mem : c∈col4_5) : Starts c := by
  simp only [col4_5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact start1
  · exact start2


def col4_6 : List (List ℕ) := [[6,10,12,20],[6,10,15,17],[6,10,16,16],[6,12,12,18],[6,12,13,17],[6,12,14,16],[6,12,15,15],[6,13,13,16],[6,14,14,14]]

theorem start4_6 {c : List ℕ} (mem : c∈col4_6) : Starts c := by
  simp only [col4_6,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start3
  · exact start4
  · exact start5
  · exact start6
  · exact start7
  · exact start8
  · exact start9
  · exact start10
  · exact start11


def col4_7 : List (List ℕ) := [[7,10,15,16],[7,12,12,17],[7,12,13,16],[7,12,14,15],[7,13,14,14]]

theorem start4_7 {c : List ℕ} (mem : c∈col4_7) : Starts c := by
  simp only [col4_7,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact start12
  · exact start13
  · exact start14
  · exact start15
  · exact start16


def col4_8 : List (List ℕ) := [[8,8,12,20],[8,8,14,18],[8,8,16,16],[8,10,10,20],[8,10,12,18],[8,10,14,16],[8,10,15,15],[8,11,14,15],[8,12,12,16],[8,12,13,15],[8,12,14,14],[8,13,13,14]]

theorem start4_8 {c : List ℕ} (mem : c∈col4_8) : Starts c := by
  simp only [col4_8,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start17
  · exact start18
  · exact start19
  · exact start20
  · exact start21
  · exact start22
  · exact start23
  · exact start24
  · exact start25
  · exact start26
  · exact start27
  · exact start28


def col4_9 : List (List ℕ) := [[9,10,12,17],[9,10,13,16],[9,11,12,16],[9,11,14,14],[9,12,12,15],[9,12,13,14],[9,13,13,13]]

theorem start4_9 {c : List ℕ} (mem : c∈col4_9) : Starts c := by
  simp only [col4_9,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start29
  · exact start30
  · exact start31
  · exact start32
  · exact start33
  · exact start34
  · exact start35


def col4_10 : List (List ℕ) := [[10,10,10,18],[10,10,11,17],[10,10,12,16],[10,10,13,15],[10,10,14,14],[10,11,11,16],[10,11,12,15],[10,12,12,14],[10,12,13,13]]

theorem start4_10 {c : List ℕ} (mem : c∈col4_10) : Starts c := by
  simp only [col4_10,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start36
  · exact start37
  · exact start38
  · exact start39
  · exact start40
  · exact start41
  · exact start42
  · exact start43
  · exact start44


def col4_11 : List (List ℕ) := [[11,11,11,15],[11,11,12,14],[11,12,12,13]]

theorem start4_11 {c : List ℕ} (mem : c∈col4_11) : Starts c := by
  simp only [col4_11,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact start45
  · exact start46
  · exact start47


def col4_12 : List (List ℕ) := [[12,12,12,12]]

theorem start4_12 {c : List ℕ} (mem : c∈col4_12) : Starts c := by
  simp only [col4_12,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact start48

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram


def col5_2 : List (List ℕ) := [[2,6,12,12,16],[2,7,12,12,15],[2,8,8,12,18],[2,8,10,12,16],[2,8,12,12,14],[2,8,12,13,13],[2,9,12,12,13],[2,10,10,10,16],[2,10,10,11,15],[2,10,10,12,14],[2,10,12,12,12]]

theorem start5_2 {c : List ℕ} (mem : c∈col5_2) : Starts c := by
  simp only [col5_2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start49
  · exact start50
  · exact start51
  · exact start52
  · exact start53
  · exact start54
  · exact start55
  · exact start56
  · exact start57
  · exact start58
  · exact start59


def col5_3 : List (List ℕ) := [[3,5,12,12,16],[3,6,10,12,17],[3,6,12,12,15],[3,8,10,12,15],[3,8,12,12,13],[3,9,12,12,12],[3,10,10,10,15],[3,10,10,12,13],[3,10,11,12,12]]

theorem start5_3 {c : List ℕ} (mem : c∈col5_3) : Starts c := by
  simp only [col5_3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start60
  · exact start61
  · exact start62
  · exact start63
  · exact start64
  · exact start65
  · exact start66
  · exact start67
  · exact start68


def col5_4 : List (List ℕ) := [[4,8,12,12,12],[4,10,10,12,12],[4,11,11,11,11]]

theorem start5_4 {c : List ℕ} (mem : c∈col5_4) : Starts c := by
  simp only [col5_4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact start69
  · exact start70
  · exact start71


def col5_5 : List (List ℕ) := [[5,5,10,12,16],[5,5,10,14,14],[5,5,12,12,14],[5,5,12,13,13],[5,6,10,10,17],[5,6,10,12,15],[5,6,12,12,13],[5,7,7,14,15],[5,7,8,12,16],[5,7,8,14,14],[5,7,10,10,16],[5,7,10,12,14],[5,7,12,12,12],[5,8,8,12,15],[5,8,8,13,14],[5,8,10,10,15],[5,8,10,12,13],[5,8,11,12,12],[5,9,9,12,13],[5,9,10,12,12],[5,10,10,10,13],[5,10,10,11,12],[5,10,11,11,11]]

theorem start5_5 {c : List ℕ} (mem : c∈col5_5) : Starts c := by
  simp only [col5_5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start72
  · exact start73
  · exact start74
  · exact start75
  · exact start76
  · exact start77
  · exact start78
  · exact start79
  · exact start80
  · exact start81
  · exact start82
  · exact start83
  · exact start84
  · exact start85
  · exact start86
  · exact start87
  · exact start88
  · exact start89
  · exact start90
  · exact start91
  · exact start92
  · exact start93
  · exact start94


def col5_6 : List (List ℕ) := [[6,6,6,10,20],[6,6,6,12,18],[6,6,6,13,17],[6,6,6,14,16],[6,6,6,15,15],[6,6,7,12,17],[6,6,7,13,16],[6,6,8,8,20],[6,6,8,10,18],[6,6,8,12,16],[6,6,8,13,15],[6,6,8,14,14],[6,6,9,10,17],[6,6,9,11,16],[6,6,9,12,15],[6,6,9,13,14],[6,6,10,10,16],[6,6,10,11,15],[6,6,10,12,14],[6,6,10,13,13],[6,6,11,11,14],[6,6,11,12,13],[6,6,12,12,12],[6,7,7,12,16],[6,7,7,14,14],[6,7,8,12,15],[6,7,8,13,14],[6,7,10,10,15],[6,7,10,12,13],[6,7,11,12,12],[6,8,8,8,18],[6,8,8,10,16],[6,8,8,11,15],[6,8,8,12,14],[6,8,8,13,13],[6,8,9,10,15],[6,8,9,11,14],[6,8,9,12,13],[6,8,10,10,14],[6,8,10,11,13],[6,8,10,12,12],[6,8,11,11,12],[6,9,9,12,12],[6,9,10,10,13],[6,9,10,11,12],[6,9,11,11,11],[6,10,10,10,12],[6,10,10,11,11]]

theorem start5_6 {c : List ℕ} (mem : c∈col5_6) : Starts c := by
  simp only [col5_6,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start95
  · exact start96
  · exact start97
  · exact start98
  · exact start99
  · exact start100
  · exact start101
  · exact start102
  · exact start103
  · exact start104
  · exact start105
  · exact start106
  · exact start107
  · exact start108
  · exact start109
  · exact start110
  · exact start111
  · exact start112
  · exact start113
  · exact start114
  · exact start115
  · exact start116
  · exact start117
  · exact start118
  · exact start119
  · exact start120
  · exact start121
  · exact start122
  · exact start123
  · exact start124
  · exact start125
  · exact start126
  · exact start127
  · exact start128
  · exact start129
  · exact start130
  · exact start131
  · exact start132
  · exact start133
  · exact start134
  · exact start135
  · exact start136
  · exact start137
  · exact start138
  · exact start139
  · exact start140
  · exact start141
  · exact start142


def col5_7 : List (List ℕ) := [[7,7,7,10,17],[7,7,7,11,16],[7,7,7,12,15],[7,7,7,13,14],[7,7,8,10,16],[7,7,8,11,15],[7,7,8,12,14],[7,7,8,13,13],[7,7,9,10,15],[7,7,10,10,14],[7,7,10,12,12],[7,7,11,11,12],[7,8,8,10,15],[7,8,8,11,14],[7,8,8,12,13],[7,8,9,12,12],[7,8,10,10,13],[7,8,10,11,12],[7,8,11,11,11],[7,9,10,10,12],[7,9,10,11,11],[7,10,10,10,11]]

theorem start5_7 {c : List ℕ} (mem : c∈col5_7) : Starts c := by
  simp only [col5_7,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start143
  · exact start144
  · exact start145
  · exact start146
  · exact start147
  · exact start148
  · exact start149
  · exact start150
  · exact start151
  · exact start152
  · exact start153
  · exact start154
  · exact start155
  · exact start156
  · exact start157
  · exact start158
  · exact start159
  · exact start160
  · exact start161
  · exact start162
  · exact start163
  · exact start164


def col5_8 : List (List ℕ) := [[8,8,8,8,16],[8,8,8,9,15],[8,8,8,10,14],[8,8,8,11,13],[8,8,8,12,12],[8,8,9,9,14],[8,8,9,10,13],[8,8,9,11,12],[8,8,10,10,12],[8,8,10,11,11],[8,9,9,9,13],[8,9,9,10,12],[8,9,9,11,11],[8,9,10,10,11],[8,10,10,10,10]]

theorem start5_8 {c : List ℕ} (mem : c∈col5_8) : Starts c := by
  simp only [col5_8,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start165
  · exact start166
  · exact start167
  · exact start168
  · exact start169
  · exact start170
  · exact start171
  · exact start172
  · exact start173
  · exact start174
  · exact start175
  · exact start176
  · exact start177
  · exact start178
  · exact start179


def col5_9 : List (List ℕ) := [[9,9,9,9,12],[9,9,9,10,11],[9,9,10,10,10]]

theorem start5_9 {c : List ℕ} (mem : c∈col5_9) : Starts c := by
  simp only [col5_9,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact start180
  · exact start181
  · exact start182

end ToroidalSide48Histogram


namespace ToroidalSide48Layers

theorem dominated_iff_forall₂ (r t : List ℕ) :
    dominated r t=true ↔ List.Forall₂ (·≤·) r (t.take r.length) := by
  induction r generalizing t with
  | nil => simp [dominated]
  | cons a l ih =>
    cases t with
    | nil => simp [dominated]
    | cons b bs => simp [dominated,ih]

end ToroidalSide48Layers


namespace ToroidalSide48Histogram
open ToroidalSide48Counts
private theorem listedPart (c : List ℕ) (mem : fourteen c) (width : c.length ≤ 5) : Starts c := by
  unfold fourteen fourteenLists at mem
  split at mem
  · exact start3_16 mem
  · exact start4_5 mem
  · exact start4_6 mem
  · exact start4_7 mem
  · exact start4_8 mem
  · exact start4_9 mem
  · exact start4_10 mem
  · exact start4_11 mem
  · exact start4_12 mem
  · exact start5_2 mem
  · exact start5_3 mem
  · exact start5_4 mem
  · exact start5_5 mem
  · exact start5_6 mem
  · exact start5_7 mem
  · exact start5_8 mem
  · exact start5_9 mem
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp at mem
end ToroidalSide48Histogram
namespace ToroidalSide48Histogram
open Finset ToroidalSide40Reshift ToroidalSide48Horizontal

private def chosenPrefix (u : State) (q : ℕ) := (List.range q).reverse.flatMap fun k =>
  if 2 ≤ k then List.replicate (u.getD k 0) k else []

private theorem count_chosenPrefix (u : State) (q k : ℕ) :
    (chosenPrefix u q).count k=if 2 ≤ k ∧ k < q then u.getD k 0 else 0 := by
  induction q with
  | zero => simp [chosenPrefix]
  | succ q ih =>
    have step : chosenPrefix u (q+1)=(if 2 ≤ q then List.replicate (u.getD q 0) q else [])++chosenPrefix u q := by
      simp [chosenPrefix,List.range_succ]
    rw [step,List.count_append,ih]
    by_cases eq : q=k
    · subst q
      by_cases active : 2 ≤ k <;> simp [active]
    · have next : (2 ≤ k ∧ k < q+1) ↔ (2 ≤ k ∧ k < q) := by omega
      simp only [next]
      by_cases active : 2 ≤ q <;> simp [active,List.count_replicate,eq]

/-- The descending sizes read from the attained histogram index exactly
the physical rows containing at least two marks. -/
private theorem chosen_order (d : ℕ) (f : K→ℕ) (cap : ∀y,f y ≤ d) :
    (shape (hist d f)).Perm ((univ.filter (fun y=>2 ≤ f y)).toList.map f) := by
  let l := (univ.filter (fun y=>2 ≤ f y)).toList.map f
  apply List.perm_iff_count.mpr
  intro k
  change (chosenPrefix (hist d f) (hist d f).length).count k=l.count k
  rw [count_chosenPrefix,show (hist d f).length=d+1 by simp [hist,tab]]
  by_cases body : 2 ≤ k
  · rw [ToroidalSide48Hist.body_count f l (List.Perm.refl _) k body]
    by_cases within : k < d+1
    · rw [if_pos (show 2 ≤ k ∧ k < d+1 from ⟨body,within⟩)]
      exact hist_at d f within
    · have empty : level f k=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have eq := (mem_filter.mp hy).2
        change f y=k at eq
        have := cap y
        omega
      simp [within,empty]
  · have absent (h : k∈l) : False := by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact body (mem_filter.mp (mem_toList.mp hy)).2
    simp [body,List.count_eq_zero_of_not_mem absent]

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram
open Finset ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSmallColumns ToroidalSide48Horizontal
open ToroidalSide48Counts

private theorem coverTemplates : chosenTemplates.Perm (([[3,3,2,2,2,2,2,2,2,2,2,2,2],[3,3,3,2,2,2,2,2,2,2,2,2],[4,4,2,2,2,2,2,2,2,2,2],[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]] : List (List ℕ)) ++ ([[4,3,2,2,2,2,2,2,2,2,2,2],[3,3,3,3,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2,2,2],[4,3,3,3,3,3,2,2]] : List (List ℕ))) := by decide

end ToroidalSide48Histogram

open Finset ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSmallColumns
open ToroidalSide48Histogram ToroidalSide48Counts ToroidalSide48Horizontal

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro A mass two
  dsimp only
  intro noQuick hard widthBound
  let C := univ.filter (fun i=>(A i).Nonempty)
  let c := C.toList.map (fun i=>(A i).card)
  obtain ⟨sum,parts⟩ := ToroidalProfilePacking.columns A mass two
  obtain ⟨q,qp,mem⟩ := ToroidalSide48Counts.classify_hard c sum parts widthBound hard
  obtain ⟨d,order,perm,win⟩ := ToroidalSide48Histogram.listedPart q mem (by rw [qp.length_eq]; exact widthBound)
  have width : q.length=C.card := by simpa [c] using qp.length_eq
  obtain ⟨v,reached⟩ := play_order A C (fun i hi=>mem_filter.mpr ⟨mem_univ _,hi⟩) order (perm.trans qp) d _ win
  rcases reached with quick|⟨cap,accept⟩
  · exact (noQuick ⟨v,quick⟩).elim
  refine ⟨v,?_⟩
  let R := row A univ v
  let s := univ.filter (fun y=>2 ≤ load A v y)
  let r := shape (hist d (load A v))
  let size := fun i=>(R i).card
  have ord : r.Perm (s.toList.map size) := ToroidalSide48Histogram.chosen_order d (load A v) cap
  have lift : Relation.Comp (fun shape ids => shape=ids.map size) List.Perm r s.toList := by
    rw [List.eq_map_comp_perm]
    exact ord
  obtain ⟨ids,eq,idperm⟩ := lift
  have nd := idperm.nodup_iff.mpr s.nodup_toList
  have setEq := (List.toFinset_eq_of_perm _ _ idperm).trans s.toList_toFinset
  rcases Bool.or_eq_true_iff.mp accept with greedy|templates
  · left
    change Placed R s
    rw [←setEq]
    apply from_shared R C C.card le_rfl ids nd
    · intro ii _ j hj
      exact mem_filter.mpr ⟨mem_univ _,⟨_,(mem_filter.mp hj).2⟩⟩
    · rw [←eq,←width]
      exact greedy
  · obtain ⟨t,known,fit⟩ := List.any_eq_true.mp templates
    right
    refine ⟨ids,idperm,t,ToroidalSide48Histogram.coverTemplates.mem_iff.mp known,?_⟩
    change List.Forall₂ (·≤·) (ids.map size) (t.take ids.length)
    have dim : (ids.map size).length=ids.length := by simp
    simpa only [eq,dim] using (ToroidalSide48Layers.dominated_iff_forall₂ r t).mp fit

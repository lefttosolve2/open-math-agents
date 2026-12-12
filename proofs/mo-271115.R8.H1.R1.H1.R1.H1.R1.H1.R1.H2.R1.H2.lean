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

theorem under (c : List ℕ) (a : ℕ) (le : ∀k∈c,a ≤ k) : a*c.length ≤ c.sum := by
  induction c with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun k h => le k (by simp [h]))
    have head := le x (by simp)
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

private def remaining (e a : ℕ) := e*(48-a)/48

private def cut (cap a : ℕ) : ℕ :=
  if 48 ≤ a then 48 else min 48 ((48*(cap+1)-1)/(48-a))

private theorem cut_ok (cap a : ℕ) : remaining (cut cap a) a ≤ cap := by
  by_cases big : 48 ≤ a
  · simp [remaining,Nat.sub_eq_zero_of_le big]
  · have pos : 0<48-a := by omega
    have low : cut cap a ≤ (48*(cap+1)-1)/(48-a) := by simp [cut,big]
    have prod := (Nat.le_div_iff_mul_le pos).mp low
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<48)).mpr (by omega)

private theorem cut_bad {a cap e : ℕ} (bad : cap < remaining e a) : cut cap a < e := by
  by_contra! small
  have upper : remaining e a ≤ remaining (cut cap a) a :=
    Nat.div_le_div_right (Nat.mul_le_mul_right (48-a) small)
  exact (not_lt_of_ge (upper.trans (cut_ok cap a))) bad

private theorem bound_reverse_cons (a : ℕ) (t : List ℕ) :
    bound (a::t).reverse=remaining (bound t.reverse) a := by
  simp [bound,remaining,List.reverse_cons,List.foldl_append]

private theorem bound_one (a : ℕ) : bound [a]=48-a := by
  simp [bound]

/-- Enumerate only those sorted tails whose reverse order still exceeds cap. -/
private def sparse : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,s,cap => if s=0 ∧ cap<48 then [[]] else []
  | 1,lo,s,cap => if lo ≤ s ∧ cap<48-s then [[s]] else []
  | 2,lo,s,cap =>
    (List.range (s/2+1-lo)).filterMap (fun j=>
      let x := lo+j
      let y := s-x
      if cap < remaining (48-y) x then some [x,y] else none)
  | n+3,lo,s,cap => (List.range (s/(n+3)+1-lo)).flatMap (fun j=>
    let x := lo+j
    (sparse (n+2) x (s-x) (cut cap x)).map (x::·))

private theorem sparse_mem (c : List ℕ) (lo : ℕ) (order : c.Pairwise (·≤·))
    (parts : ∀ a∈c,lo ≤ a) (cap : ℕ) (bad : cap < bound c.reverse) :
    c∈sparse c.length lo c.sum cap := by
  induction c generalizing lo cap with
  | nil =>
    change cap<48 at bad
    simp [sparse,bad]
  | cons x xs ih =>
    have lb := parts x (by simp)
    have ⟨gt,sorted⟩ := List.pairwise_cons.mp order
    have top : x≤(x+xs.sum)/(xs.length+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have h:=under xs x gt
      simp only [Nat.mul_add,Nat.mul_one]
      omega)
    rw [bound_reverse_cons] at bad
    have tailBad := cut_bad bad
    have back : lo+(x-lo)=x := by omega
    cases xs with
    | nil =>
      have b : cap<48-x := by simpa [bound,remaining] using bad
      simp [sparse,lb,b]
    | cons y ys =>
      cases ys with
      | nil =>
        have b : cap < remaining (48-y) x := by simpa only [List.reverse_singleton,bound_one] using bad
        change [x,y] ∈ (List.range ((x+y)/2+1-lo)).filterMap _
        simp only [List.mem_filterMap,List.mem_range]
        refine ⟨x-lo,?_,?_⟩
        · simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at top
          omega
        · simp [back,b]
      | cons z zs =>
        let tail := y::z::zs
        change (x::tail)∈(List.range ((x+tail.sum)/(tail.length+1)+1-lo)).flatMap
          (fun k=>(sparse tail.length (lo+k) ((x+tail.sum)-(lo+k)) (cut cap (lo+k))).map ((lo+k)::·))
        simp only [List.mem_flatMap,List.mem_range,List.mem_map]
        have hidx : x-lo<(x+tail.sum)/(tail.length+1)+1-lo := by
          change x≤(x+tail.sum)/(tail.length+1) at top
          omega
        refine ⟨x-lo,hidx,tail,?_,by rw [back]⟩
        rw [back,Nat.add_sub_cancel_left]
        exact ih x sorted gt _ tailBad

private def Good (c : List ℕ) : Prop := fourteen c ∨ ∃o : List ℕ,o.Perm c ∧ bound o ≤ 13

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem rankOK (w : ℕ) :
    (rankOrders w).all (fun ix=>decide (ix.Perm (List.range w)))=true := by
  by_cases small : w<20
  · interval_cases w <;> decide +kernel
  · have e : rankOrders w=[] := by
      unfold rankOrders
      split <;> first | rfl | omega
    simp [e]

private theorem chosenPerm (w id : ℕ) :
    ((rankOrders w).getD id (List.range w)).Perm (List.range w) := by
  have aux (xs : List (List ℕ)) (k : ℕ)
      (all : ∀ y∈xs,y.Perm (List.range w)) :
      (xs.getD k (List.range w)).Perm (List.range w) := by
    induction xs generalizing k with
    | nil => cases k <;> exact List.Perm.refl _
    | cons x xs ih =>
      cases k with
      | zero => exact all x (by simp)
      | succ k => exact ih k (fun y hy=>all y (by simp [hy]))
  exact aux _ _ (fun ix hi=>of_decide_eq_true (List.all_eq_true.mp (rankOK w) ix hi))

private def ordered (c : List ℕ) (idx : ℕ) :=
  ((rankOrders c.length).getD idx (List.range c.length)).map (fun j=>c.getD j 0)

private theorem ordered_perm (c : List ℕ) (id : ℕ) : (ordered c id).Perm c := by
  have eq : (List.range c.length).map (fun j=>c.getD j 0)=c := by
    apply List.ext_getElem
    · simp
    · intro i hi hc
      simp only [List.getElem_map,List.getElem_range]
      exact List.getD_eq_getElem c 0 hc
  simpa only [ordered,eq] using (chosenPerm c.length id).map (fun j=>c.getD j 0)

private def tagTest (c : List ℕ) : ℕ → Bool
  | 0 => decide (bound c.reverse ≤ 13)
  | 1 => decide (fourteen c)
  | i+2 => decide (bound (ordered c i) ≤ 13)

private theorem tag_sound (c : List ℕ) (i : ℕ) (ok : tagTest c i=true) : Good c := by
  cases i with
  | zero => exact Or.inr ⟨c.reverse,List.reverse_perm c,of_decide_eq_true ok⟩
  | succ i =>
    cases i with
    | zero => exact Or.inl (of_decide_eq_true ok)
    | succ i => exact Or.inr ⟨ordered c i,ordered_perm c i,of_decide_eq_true ok⟩

private def tagged (b : ℕ) (f : List ℕ→List ℕ) : ℕ→List (List ℕ)→Bool
  | _, [] => true
  | z, t::ts =>
    let key := if z%2=0 then 0 else 1+(z/2)%b
    let remain := if z%2=0 then z/2 else (z/2)/b
    tagTest (f t) key && tagged b f remain ts

private theorem passTags (radix digits : ℕ) {tails : List (List ℕ)} {f : List ℕ→List ℕ}
    (ok : tagged radix f digits tails=true) : ∀t∈tails,Good (f t) := by
  induction tails generalizing digits with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro t ht
    rcases List.mem_cons.mp ht with rfl|inside
    · exact tag_sound _ _ head
    · exact ih _ rest _ inside

private theorem forkSparse {n lo s cap : ℕ} {f : List ℕ→List ℕ}
    (go : ∀k,k < s/(n+3)+1-lo →
      ∀t∈sparse (n+2) (lo+k) (s-(lo+k)) (cut cap (lo+k)), Good (f ((lo+k)::t))) :
    ∀t∈sparse (n+3) lo s cap, Good (f t) := by
  intro t ht
  simp only [sparse,List.mem_flatMap,List.mem_range,List.mem_map] at ht
  obtain ⟨k,hk,r,hr,rfl⟩ := ht
  exact go k hk r hr



set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_2_2 : ∀t∈sparse 4 2 44 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<10 at hk
  interval_cases k
  · exact passTags 41 0x7 (by decide +kernel)
  · exact passTags 41 0x0 (by decide +kernel)
  · exact passTags 41 0x4fcd (by decide +kernel)
  · exact passTags 41 0x842e097c535cd5a85 (by decide +kernel)
  · exact passTags 41 0xb97d (by decide +kernel)
  · exact passTags 41 0xe21e9ebb689faacd9d14eef (by decide +kernel)
  · exact passTags 41 0x1109c491f (by decide +kernel)
  · exact passTags 41 0x1531e0db7b126db3 (by decide +kernel)
  · exact passTags 41 0x1 (by decide +kernel)
  · exact passTags 41 0x9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_2_3 : ∀t∈sparse 4 3 43 15, Good (2::3::t) := by
  apply forkSparse
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact passTags 41 0x4fcb (by decide +kernel)
  · exact passTags 41 0x2434e9e6c2853fded (by decide +kernel)
  · exact passTags 41 0x1749853d8b0f8b04f75353386e6b4d034a3b425ed (by decide +kernel)
  · exact passTags 41 0xc3e8b4d0a0a2edb6ee9e2c873 (by decide +kernel)
  · exact passTags 41 0x290bf33d097a545084a2e261276c1a7da65ed (by decide +kernel)
  · exact passTags 41 0xc42e72392cdce360654a24005 (by decide +kernel)
  · exact passTags 41 0x50783453b61f (by decide +kernel)
  · exact passTags 41 0x84f3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_2_5 : ∀t∈sparse 4 5 41 16, Good (2::5::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 41 0x16f26a1d93ab02553c361a8c630a48fcaf3c1027baa348b (by decide +kernel)
  · exact passTags 41 0x115fe67553c7b18891da7c72183dda9b57fcb (by decide +kernel)
  · exact passTags 41 0x538c15952c223b55457770346e25f6d (by decide +kernel)
  · exact passTags 41 0x3dd126a9d4774f26b (by decide +kernel)
  · exact passTags 41 0x34aee635 (by decide +kernel)
  · exact passTags 41 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_2 : ∀t∈sparse 5 2 46 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact sw6_2_2
  · exact sw6_2_3
  · exact passTags 41 0x4f10b4fec4a73d34bccd397b4f8351c3b49cc4c60fd6706920f768dafdc463b961b9adf4527c0ca97b32fd50bd9d (by decide +kernel)
  · exact sw6_2_5
  · exact passTags 41 0x5a2acc4552b9b6a1e9 (by decide +kernel)
  · exact passTags 41 0x14d28571c406934669be2dd50079 (by decide +kernel)
  · exact passTags 41 0xf294244daf0f0f (by decide +kernel)
  · exact passTags 41 0x5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_3_3 : ∀t∈sparse 4 3 42 15, Good (3::3::t) := by
  apply forkSparse
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact passTags 41 0x3c5a06f482324eed5 (by decide +kernel)
  · exact passTags 41 0x263a70fa478843f6e702895d6343a52ca69bc7b425ed (by decide +kernel)
  · exact passTags 41 0x91fb3c8a7081b76371532b97b7206a36ecc956b1b7ea23a2b2c5097b425ed (by decide +kernel)
  · exact passTags 41 0x42eb2f38ada1b2c778c58e9611b378307a9f479a425ed (by decide +kernel)
  · exact passTags 41 0xe2f86ec6180b626a93d922e412188eab425ed (by decide +kernel)
  · exact passTags 41 0x12e2b0bdca4126c676874d (by decide +kernel)
  · exact passTags 41 0xd6f7bf736d (by decide +kernel)
  · exact passTags 41 0x573 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_3_4 : ∀t∈sparse 4 4 41 16, Good (3::4::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact passTags 41 0x1f40e38cf5115ba4d2b4725ed (by decide +kernel)
  · exact passTags 41 0x28158147280971bb32b806bb0cc017d473f4ed7aa3f425ed (by decide +kernel)
  · exact passTags 41 0x67560cf85e32f8c66073790d5509985a1409 (by decide +kernel)
  · exact passTags 41 0x55938e29ebff2effdd49ee98b8bc2ad (by decide +kernel)
  · exact passTags 41 0x547b771a708c3fb29 (by decide +kernel)
  · exact passTags 41 0x2e0ba1a5 (by decide +kernel)
  · exact passTags 41 0x1f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_3_5 : ∀t∈sparse 4 5 40 16, Good (3::5::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 41 0x1c7bf2d654643cc23b9359ad3676b710f601d27a1765e17d679097b425ed (by decide +kernel)
  · exact passTags 41 0x25ebd8eb46d1d082c3e467dc76d97d178038826a8a6d (by decide +kernel)
  · exact passTags 41 0x106f1246e3f2e714cc8d432d8c25ed (by decide +kernel)
  · exact passTags 41 0x2793765e664edafd (by decide +kernel)
  · exact passTags 41 0x1afcd5 (by decide +kernel)
  · exact passTags 41 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_3 : ∀t∈sparse 5 3 45 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact sw6_3_3
  · exact sw6_3_4
  · exact sw6_3_5
  · exact passTags 41 0x57ac57c2e84381f45c29e6ec64cb9e9cd8a3594a99c8a4f9ef607abaa3732271 (by decide +kernel)
  · exact passTags 41 0x2cfe78455e9cd90089c7af72d45ccc8049ed (by decide +kernel)
  · exact passTags 41 0x2e4f80766f (by decide +kernel)
  · exact passTags 41 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_4 : ∀t∈sparse 5 4 44 15, Good (4::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 41 0x187acd7810c5ef0abbd65534940cd (by decide +kernel)
  · exact passTags 41 0x34030fa9306436dad31279773244dd80b93e466573b4bf17fe118a7fdc5aee31e8835da150c97f (by decide +kernel)
  · exact passTags 41 0x1e0769a3c984e92f921ee186691 (by decide +kernel)
  · exact passTags 41 0x56bf311d8b285d99896104b5d8ab (by decide +kernel)
  · exact passTags 41 0x49208487 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_5 : ∀t∈sparse 5 5 43 15, Good (5::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 41 0xabdf566555f12a1a68426ad3f411f28e19c0ad96cd3aeb79cb7b735cd7c8026b803da8d781cf523af2ced708bcb61720d02d4411d1a6e608f27 (by decide +kernel)
  · exact passTags 41 0x4a5a8a36ae95cbffae4034ba73546007634c2345911024236f65f552f (by decide +kernel)
  · exact passTags 41 0xa299bf73b1be1e04cc40d5f (by decide +kernel)
  · exact passTags 41 0x29c7f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6 : ∀t∈sparse 6 2 48 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact sw6_2
  · exact sw6_3
  · exact sw6_4
  · exact sw6_5
  · exact passTags 41 0x1627927dde57e41136011180110e6b6aec7b9539eb5ece14378af0b804ca9daf17ade08f4f (by decide +kernel)
  · exact passTags 41 0x25adb2e3a70bb4f (by decide +kernel)
  · exact passTags 41 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_2_2 : ∀t∈sparse 4 2 42 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<9 at hk
  interval_cases k
  · exact passTags 31 0x4c51 (by decide +kernel)
  · exact passTags 31 0x0 (by decide +kernel)
  · exact passTags 31 0x4c4f (by decide +kernel)
  · exact passTags 31 0x1183786e31af25c0e8fa5941 (by decide +kernel)
  · exact passTags 31 0x113b700c7 (by decide +kernel)
  · exact passTags 31 0x2d9fd92c626491c2456a814d275f (by decide +kernel)
  · exact passTags 31 0xf28c9fb (by decide +kernel)
  · exact passTags 31 0x285351e387 (by decide +kernel)
  · exact passTags 31 0x1bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_2 : ∀t∈sparse 5 2 44 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact sw7_2_2_2
  · exact passTags 31 0x0 (by decide +kernel)
  · exact passTags 31 0x1ea8fc2254a8e69da82ab0b4287 (by decide +kernel)
  · exact passTags 31 0x7a9ee005166f98bcb62e1a0537eab448acad093a7909e07c8455fa456eb6dd3fba5633c87 (by decide +kernel)
  · exact passTags 31 0x462f4de53df658b0d2625b9b7 (by decide +kernel)
  · exact passTags 31 0xd84736654678626f4aa34ee097 (by decide +kernel)
  · exact passTags 31 0x19f4d9a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_3 : ∀t∈sparse 5 3 43 15, Good (2::3::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 31 0x155422d9f1a752d7bf54e154287 (by decide +kernel)
  · exact passTags 31 0xeb8e4d91dc781133e76a028947667a39e1f3573358c99ec23e37260b2ee3b3fc325f02bbbff82f7d4d7e161c97c0f129f10dbcda3ac1 (by decide +kernel)
  · exact passTags 31 0xee1d97de602b16bd2400fd034d3bee0f8e7a870d208f0433670ece4cd1fe22c1a7287a03149de95392d96693de1a5a1906a3a00d3ac1 (by decide +kernel)
  · exact passTags 31 0x95e4e9d8e37af1aaff7ae1340ecd7f7247019777807e48b4a8529 (by decide +kernel)
  · exact passTags 31 0x5de21af3f6c8a4769028c1 (by decide +kernel)
  · exact passTags 31 0x8cc9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_4 : ∀t∈sparse 5 4 42 16, Good (2::4::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 31 0x623a5d580d7972d4254b90a4e5b912fdf5847 (by decide +kernel)
  · exact passTags 31 0x156e5aba2e88e53169c90c602981d4e130ce73fcb5ea58bef11d6b9dc4c55d57 (by decide +kernel)
  · exact passTags 31 0x385ada9aafcfb2e51d5da63a75f2255e97 (by decide +kernel)
  · exact passTags 31 0x3b315c5901d48519 (by decide +kernel)
  · exact passTags 31 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_5 : ∀t∈sparse 5 5 41 16, Good (2::5::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 31 0x5f277588c2df20393d3fdfe6daf0853b8667297de690c16414bd2eeed038f94a36f3508ebad04142833557 (by decide +kernel)
  · exact passTags 31 0x321f62866d2fbca27ffe9be05178c697ba9c20b3 (by decide +kernel)
  · exact passTags 31 0x25deabead13e1 (by decide +kernel)
  · exact passTags 31 0x13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2 : ∀t∈sparse 6 2 46 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw7_2_2
  · exact sw7_2_3
  · exact sw7_2_4
  · exact sw7_2_5
  · exact passTags 31 0xb5f2d337554bb090f02ef9f96e06f5 (by decide +kernel)
  · exact passTags 31 0xe7dd03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_3_3 : ∀t∈sparse 4 3 39 17, Good (3::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact passTags 31 0x4f5463431 (by decide +kernel)
  · exact passTags 31 0x9bb5b2b51f0e64d6569ead89bb7f3122997 (by decide +kernel)
  · exact passTags 31 0x23cf321521b5 (by decide +kernel)
  · exact passTags 31 0x78c90b9c84f3aa77f59220f548ec23e8e7 (by decide +kernel)
  · exact passTags 31 0x93dba5808f (by decide +kernel)
  · exact passTags 31 0x243b8c0da389 (by decide +kernel)
  · exact passTags 31 0xa7e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_3_4 : ∀t∈sparse 4 4 38 17, Good (3::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 31 0x3c488227ae7bc33d45a87556dd72823869e32f694a80f10fbcda3ac1 (by decide +kernel)
  · exact passTags 31 0x583cf1c3e173d294698534827863e1b8da3ac1 (by decide +kernel)
  · exact passTags 31 0x5e05cd22c513ca463bb15e0bb07fbda3ac1 (by decide +kernel)
  · exact passTags 31 0x8127ff2e0659c799fac1 (by decide +kernel)
  · exact passTags 31 0x28532d2b41 (by decide +kernel)
  · exact passTags 31 0xbd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_3 : ∀t∈sparse 5 3 42 15, Good (3::3::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw7_3_3_3
  · exact sw7_3_3_4
  · exact passTags 31 0x5dfaff7e50c1d9ad779d59c7f428060de3989ca06664e35ffad196f3732d8cb3cc96cd4fd6960ef05094af4ceaf3b7c4da3ac1 (by decide +kernel)
  · exact passTags 31 0x20cc413e9936f1019d77e7abdc2dc35f799b77334f761b57a41 (by decide +kernel)
  · exact passTags 31 0x23840435634542c1 (by decide +kernel)
  · exact passTags 31 0xbd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_4 : ∀t∈sparse 5 4 41 16, Good (3::4::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 31 0x53a3a0b2e79ed6f460f970472047a89a38f6098895b96879e4fcbdc64e85d4bc5691fa278d743b20e4ae2eff149a90336387bcda3ac1 (by decide +kernel)
  · exact passTags 31 0x741bd1a0e2f0381375516e2116d175c75a976f0654d8da082ee8e0eb1583f07c615576c46f2343370009c1 (by decide +kernel)
  · exact passTags 31 0x5c9a94c4897de5657a6eae93773c86d85535d207 (by decide +kernel)
  · exact passTags 31 0x25deabed1910d (by decide +kernel)
  · exact passTags 31 0xd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_5 : ∀t∈sparse 5 5 40 16, Good (3::5::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 31 0x2445e63a06b05d73531cd6b8273b86e41c6955b600b8468a86f730ca8daa965087f174bd65de3ac1 (by decide +kernel)
  · exact passTags 31 0x1847cd21a2ec7e97fefbe1acebb26f0345 (by decide +kernel)
  · exact passTags 31 0xa680ba81 (by decide +kernel)
  · exact passTags 31 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3 : ∀t∈sparse 6 3 45 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw7_3_3
  · exact sw7_3_4
  · exact sw7_3_5
  · exact passTags 31 0xf16292964bffec86a511891b46c7e6b93 (by decide +kernel)
  · exact passTags 31 0xf65 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_4 : ∀t∈sparse 6 4 44 15, Good (4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 31 0x27dcbc125768e042789140731835b742b113aedc12349cc73480531d83dbffb29593aec3d66c7cdc4cef41a98aa47 (by decide +kernel)
  · exact passTags 31 0x49237bbb50050b2f5b225c4b9405c35d58bc833e84d7ca68bc66f304e4a6512c98be27bf (by decide +kernel)
  · exact passTags 31 0x2704bca46a80dcdd5 (by decide +kernel)
  · exact passTags 31 0x3f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7 : ∀t∈sparse 7 2 48 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw7_2
  · exact sw7_3
  · exact sw7_4
  · exact passTags 31 0xd18a3f433cc39f91f8ab4ce699e0acfe3d5cb16c33d2aac98f7c2ebee68325622fc090de0c68ff836d81cdc512d78d11a346329 (by decide +kernel)
  · exact passTags 31 0xbd6ff60560e072b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_2_2 : ∀t∈sparse 5 2 42 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact passTags 20 0x10ae16ab9f58313b13b13b13b13b (by decide +kernel)
  · exact passTags 20 0x0 (by decide +kernel)
  · exact passTags 20 0x43dab0e918ae5c053b13b13b13b13b13b (by decide +kernel)
  · exact passTags 20 0x3ca22d4670b780b053e58e0a58b3c275d489a409e9e577e3e0d26c7b1 (by decide +kernel)
  · exact passTags 20 0xade12bbc96edc6f30d20d20d20d20d (by decide +kernel)
  · exact passTags 20 0x159c7510313b13b (by decide +kernel)
  · exact passTags 20 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_2_3 : ∀t∈sparse 5 3 41 17, Good (2::2::3::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 20 0x0 (by decide +kernel)
  · exact passTags 20 0x12c7b13b (by decide +kernel)
  · exact passTags 20 0x0 (by decide +kernel)
  · exact passTags 20 0x1f8ce84d20d (by decide +kernel)
  · exact passTags 20 0x0 (by decide +kernel)
  · exact passTags 20 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_2 : ∀t∈sparse 6 2 44 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw8_2_2_2
  · exact sw8_2_2_3
  · exact passTags 20 0x2b4828927055dced07be6d3f21e19b67f2898d42131f479ea93a89814f08e3a41113d551cd380933b1e1 (by decide +kernel)
  · exact passTags 20 0x16a1d487f26dea8fd9b70f2222e47dcc9a0d20d1c7bd407f32e7e0f9b264b6b221 (by decide +kernel)
  · exact passTags 20 0x325ad2907611db1 (by decide +kernel)
  · exact passTags 20 0x591 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_3_4 : ∀t∈sparse 5 4 39 17, Good (2::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 20 0x45a8b8cd043f48552969694db0e684407c53f65e587b13b13b13b13b13b13b13b13b13b13b13b4c892560193b13b13b13b (by decide +kernel)
  · exact passTags 20 0x65ce8d5e800fc87b13b13b13b13b13b13b (by decide +kernel)
  · exact passTags 20 0x3d7d4123ed5f4f27244c13ad (by decide +kernel)
  · exact passTags 20 0x1b0b13b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_3 : ∀t∈sparse 6 3 43 15, Good (2::3::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 20 0x7ab06a988628d1ec44e8b08c2926c2222c2eed96407a07278837785f13b13b13b13b13b13b13b13b13b19e9c74dd (by decide +kernel)
  · exact sw8_2_3_4
  · exact passTags 20 0x50505adf3583ab2a4a68b64d9dd4a9ffe7fe21e98b881fe8d8ad8c7d13b13b13b13b13b13b (by decide +kernel)
  · exact passTags 20 0x132c8c0031f696b3bb (by decide +kernel)
  · exact passTags 20 0x25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_4 : ∀t∈sparse 6 4 42 16, Good (2::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 20 0x2e0302a0a670b5b34479d0d9b751665c7a64af3b9bb13b13b13b13b13b13b13b13b13c4e253b (by decide +kernel)
  · exact passTags 20 0xcf6835a520d502e1e558518958a72c570698ef0878b13b13b (by decide +kernel)
  · exact passTags 20 0x13ad5b4d20d20d (by decide +kernel)
  · exact passTags 20 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2 : ∀t∈sparse 7 2 46 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw8_2_2
  · exact sw8_2_3
  · exact sw8_2_4
  · exact passTags 20 0x1ee6cdf80e562b57a6d194a1f556a089435daf1c3388c25bb0562d0b13b (by decide +kernel)
  · exact passTags 20 0x17c7329 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_3_3 : ∀t∈sparse 5 3 39 17, Good (3::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 20 0x587edc88215e57a8f58144da9fee0cacdc6d2df2dd98d (by decide +kernel)
  · exact passTags 20 0x45a8b8cd043f48552969694db0e684407c53f65e587b13b13b13b13b13b13b13b13b13b13b13b13b13b13b13b13b13b13b (by decide +kernel)
  · exact passTags 20 0x65ce8d5f0ad6eb965a753aefb2c623b13b (by decide +kernel)
  · exact passTags 20 0x544359442390eff5cbf8f2df (by decide +kernel)
  · exact passTags 20 0x250f2df (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_3_4_4 : ∀t∈sparse 4 4 34 19, Good (3::3::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 20 0xed099bac0b1c697a35b013b13b13b13b13b13b13b13b13b (by decide +kernel)
  · exact passTags 20 0x68400db0a3e733b13b13b13b13b13b (by decide +kernel)
  · exact passTags 20 0x6ff01447b13b13b13b (by decide +kernel)
  · exact passTags 20 0x2ef33b13b (by decide +kernel)
  · exact passTags 20 0x7b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_3_4 : ∀t∈sparse 5 4 38 17, Good (3::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw8_3_3_4_4
  · exact passTags 20 0x14d5582ea6dd7b288b2e8ad044f6d299ed3d13b13b13b13b13b (by decide +kernel)
  · exact passTags 20 0x402173c4a715640f335f (by decide +kernel)
  · exact passTags 20 0x467f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_3 : ∀t∈sparse 6 3 42 15, Good (3::3::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw8_3_3_3
  · exact sw8_3_3_4
  · exact passTags 20 0x1a97d6aa5ff041655a2e8041b51108fa230d3724e705b18dc838a993b13b13b (by decide +kernel)
  · exact passTags 20 0xe76983a182729 (by decide +kernel)
  · exact passTags 20 0x7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_4_4 : ∀t∈sparse 5 4 37 18, Good (3::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 20 0x13de1e4608b491ddbd9fb506fb2d0adcf941f4cd5d78ab823c653b49fd0a9b65b216223b13b13b13b15a53b (by decide +kernel)
  · exact passTags 20 0x4650738e78412c1120b622776623b13b (by decide +kernel)
  · exact passTags 20 0x1a432756c20d20d (by decide +kernel)
  · exact passTags 20 0x215 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_4 : ∀t∈sparse 6 4 41 16, Good (3::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw8_3_4_4
  · exact passTags 20 0xa072f0a56a3623d7c92f321a0f0f5b9b889ca23f09ed0b13b (by decide +kernel)
  · exact passTags 20 0xcb5f57535 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3 : ∀t∈sparse 7 3 45 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw8_3_3
  · exact sw8_3_4
  · exact passTags 20 0xe22a92b24bb5661fa80421a7c6c7eceb968df2df2de60d (by decide +kernel)
  · exact passTags 20 0x55c9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_4 : ∀t∈sparse 7 4 44 15, Good (4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 20 0x2f8dce09e5014d8b940290e475335e6bebb330b73965b069868c5abfda8985a82032b13b08970f50c4eb13b13b13b139 (by decide +kernel)
  · exact passTags 20 0x47b9566167d1fea9b33472d5f2ef (by decide +kernel)
  · exact passTags 20 0x17b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8 : ∀t∈sparse 8 2 48 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw8_2
  · exact sw8_3
  · exact sw8_4
  · exact passTags 20 0x80fdedddd10dd29716745187069 (by decide +kernel)
  · exact passTags 20 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2_2_2 : ∀t∈sparse 5 2 40 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact passTags 9 0xb510742af410f837cf858d67b76d2d2d (by decide +kernel)
  · exact passTags 9 0x98a467 (by decide +kernel)
  · exact passTags 9 0x9b2cc06af7fa33435ad5ba97f722d2d2d2d (by decide +kernel)
  · exact passTags 9 0x105e41935 (by decide +kernel)
  · exact passTags 9 0x1dc63df168a4aae956d2d (by decide +kernel)
  · exact passTags 9 0x0 (by decide +kernel)
  · exact passTags 9 0xf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2_2 : ∀t∈sparse 6 2 42 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw9_2_2_2_2
  · exact passTags 9 0x126a09c5c1 (by decide +kernel)
  · exact passTags 9 0x1532c36e3f5a790a750582246e4f418703944d3d0df6789761bb2b6c912d (by decide +kernel)
  · exact passTags 9 0x2019fe4dccaa6e28b987e19a7b536e460298f2d (by decide +kernel)
  · exact passTags 9 0x1564e4b8565 (by decide +kernel)
  · exact passTags 9 0x7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2_3 : ∀t∈sparse 6 3 41 17, Good (2::2::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 9 0x0 (by decide +kernel)
  · exact passTags 9 0xb9ab9c645d2d (by decide +kernel)
  · exact passTags 9 0x0 (by decide +kernel)
  · exact passTags 9 0xd5bd45 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2 : ∀t∈sparse 7 2 44 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw9_2_2_2
  · exact sw9_2_2_3
  · exact passTags 9 0x7c065689847a5b22ff58755a29d6c42fd8dd003b026947c02941b0824f9cbda0c5e1dd2d9b1 (by decide +kernel)
  · exact passTags 9 0x4e0518d25528c0d1009bbf (by decide +kernel)
  · exact passTags 9 0xad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_3_3 : ∀t∈sparse 6 3 40 17, Good (2::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 9 0xb9ab9c645d2d (by decide +kernel)
  · exact passTags 9 0xe8cbdeda9d13ae97f19c05c550006e8a9d57d819d7a98de8d2d2d2d2d2d2d2d (by decide +kernel)
  · exact passTags 9 0x5b95ed (by decide +kernel)
  · exact passTags 9 0x57c5d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_3_4_4 : ∀t∈sparse 5 4 35 19, Good (2::3::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 9 0x50a65bcc5a5452dc354aeef582868a533fb6cdf05d2d2d2d2d2d2d (by decide +kernel)
  · exact passTags 9 0x1dd5254c56d993bf32d2d (by decide +kernel)
  · exact passTags 9 0x5b95ed (by decide +kernel)
  · exact passTags 9 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_3_4 : ∀t∈sparse 6 4 39 17, Good (2::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw9_2_3_4_4
  · exact passTags 9 0x1786831cbee6e392d2d (by decide +kernel)
  · exact passTags 9 0x95d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_3 : ∀t∈sparse 7 3 43 15, Good (2::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw9_2_3_3
  · exact sw9_2_3_4
  · exact passTags 9 0x30856e6b49bc355ed2d2d (by decide +kernel)
  · exact passTags 9 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2 : ∀t∈sparse 8 2 46 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw9_2_2
  · exact sw9_2_3
  · exact passTags 9 0x3e0fcfb44606b82f12e6cfb074fb4e1eddfe828380815f050b2eee7f60f027d2d2d (by decide +kernel)
  · exact passTags 9 0x1758c8930217 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_3_3_4 : ∀t∈sparse 5 4 35 19, Good (3::3::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 9 0x50a896857e95baad4610e01bb552dfcdd76808a9efe59bac4d2d2d (by decide +kernel)
  · exact passTags 9 0x319fbc909b5a7acdb10b5 (by decide +kernel)
  · exact passTags 9 0x5efa49 (by decide +kernel)
  · exact passTags 9 0x5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_3_3 : ∀t∈sparse 6 3 39 17, Good (3::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 9 0xb5941e6f350411154f6c65d2afbbf21b759ec418b2affaf5357cfb3efe6ac27391be998cb (by decide +kernel)
  · exact sw9_3_3_3_4
  · exact passTags 9 0x18658833d8baafa8b2d (by decide +kernel)
  · exact passTags 9 0x6b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_3_4 : ∀t∈sparse 6 4 38 17, Good (3::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 9 0x2b8da2827e40b1c38e4dc2178cf89d08f8fa97acd58398487188d68196ea9ec9699b26fed (by decide +kernel)
  · exact passTags 9 0x2729d1133e27b8f9d2f (by decide +kernel)
  · exact passTags 9 0x65 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_3 : ∀t∈sparse 7 3 42 15, Good (3::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw9_3_3_3
  · exact sw9_3_3_4
  · exact passTags 9 0x1873111253dfbb7 (by decide +kernel)
  · exact passTags 9 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_4 : ∀t∈sparse 7 4 41 16, Good (3::4::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact passTags 9 0x446b9d90ebf894b98100d902da12c0ef7baa4a1ddc85eff31d0953e05e36dfe3274b (by decide +kernel)
  · exact passTags 9 0x1e2e54ee8f2b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3 : ∀t∈sparse 8 3 45 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw9_3_3
  · exact sw9_3_4
  · exact passTags 9 0xabb91cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9 : ∀t∈sparse 9 2 48 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw9_2
  · exact sw9_3
  · exact passTags 9 0x4705a678704307a5c4fc72e5d3dc4bc5b881a80a1efdb3 (by decide +kernel)
  · exact passTags 9 0x1597 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2_2_2_2 : ∀t∈sparse 5 2 38 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 7 0x7c211fbd93e0040f30a7c11e357420f3bbe25781 (by decide +kernel)
  · exact passTags 7 0x11c427b93 (by decide +kernel)
  · exact passTags 7 0x4e923e90ba10c88dbc59a3d980a290d1058163fc7 (by decide +kernel)
  · exact passTags 7 0x279 (by decide +kernel)
  · exact passTags 7 0x145e3a37 (by decide +kernel)
  · exact passTags 7 0x279 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2_2_2 : ∀t∈sparse 6 2 40 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw10_2_2_2_2_2
  · exact passTags 7 0x231ffb45b267 (by decide +kernel)
  · exact passTags 7 0x463062a843526734e53feac401289203aaa1632b0185f13b13b13b13b1 (by decide +kernel)
  · exact passTags 7 0x2af07b (by decide +kernel)
  · exact passTags 7 0x32807 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2_2 : ∀t∈sparse 7 2 42 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw10_2_2_2_2
  · exact passTags 7 0xbe62c1e03b1 (by decide +kernel)
  · exact passTags 7 0x31b549793c7c7685bda7eea512b31e24c3e3b13b13b13b1 (by decide +kernel)
  · exact passTags 7 0xf96b28115c911 (by decide +kernel)
  · exact passTags 7 0x5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2 : ∀t∈sparse 8 2 44 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw10_2_2_2
  · exact passTags 7 0x4ac382a6cfac0313b1 (by decide +kernel)
  · exact passTags 7 0x669faa315a5a46461111f3626f08f13b13b13b5 (by decide +kernel)
  · exact passTags 7 0x589 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_3 : ∀t∈sparse 8 3 43 15, Good (2::3::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 7 0x81df9f2909fc0fb5ad191553ee78c5e35d9c9111773b13b13b13b13b1 (by decide +kernel)
  · exact passTags 7 0x3faac555ae6eb054f70e930e9e5adeefebb13b13b13b1 (by decide +kernel)
  · exact passTags 7 0x711 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2 : ∀t∈sparse 9 2 46 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw10_2_2
  · exact sw10_2_3
  · exact passTags 7 0xda2e6cee57b3b1 (by decide +kernel)
  · exact passTags 7 0xd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_3_3_3 : ∀t∈sparse 7 3 39 17, Good (3::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 7 0x81df9f2909fc0fb5ad191553ee78c5e35d9c9111780a692afd0ea67bd (by decide +kernel)
  · exact passTags 7 0x48eac244501f6b16eb9e2653a7af138113b13b13b1 (by decide +kernel)
  · exact passTags 7 0x41f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_3_3 : ∀t∈sparse 8 3 42 15, Good (3::3::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw10_3_3_3
  · exact passTags 7 0x9db1651853210852f71f8e33d3c7b13b13b1 (by decide +kernel)
  · exact passTags 7 0x4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_3 : ∀t∈sparse 9 3 45 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw10_3_3
  · exact passTags 7 0x20c7e56ca7b60a3217d1e9d1555f (by decide +kernel)
  · exact passTags 7 0xb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10 : ∀t∈sparse 10 2 48 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw10_2
  · exact sw10_3
  · exact passTags 7 0x922a206bae511078f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2_2_2_2_2_2 : ∀t∈sparse 5 2 36 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 3 0x7370d88ae671e8d17f5fd59999999999999 (by decide +kernel)
  · exact passTags 3 0x5c4399 (by decide +kernel)
  · exact passTags 3 0xc02f3098c93e58026399999999999 (by decide +kernel)
  · exact passTags 3 0xaa19 (by decide +kernel)
  · exact passTags 3 0x5c4399 (by decide +kernel)
  · exact passTags 3 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2_2_2_2_2 : ∀t∈sparse 6 2 38 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw11_2_2_2_2_2_2
  · exact passTags 3 0x4dd90999 (by decide +kernel)
  · exact passTags 3 0x25f65bc5afa72dd439999999999 (by decide +kernel)
  · exact passTags 3 0x6d67 (by decide +kernel)
  · exact passTags 3 0x15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2_2_2_2 : ∀t∈sparse 7 2 40 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw11_2_2_2_2_2
  · exact passTags 3 0x14cb12532d999 (by decide +kernel)
  · exact passTags 3 0x25f65bc5afa72dd439999999999 (by decide +kernel)
  · exact passTags 3 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2_2_2 : ∀t∈sparse 8 2 42 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw11_2_2_2_2
  · exact passTags 3 0x15 (by decide +kernel)
  · exact passTags 3 0x1d3163999 (by decide +kernel)
  · exact passTags 3 0x17 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2_2 : ∀t∈sparse 9 2 44 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw11_2_2_2
  · exact passTags 3 0x81 (by decide +kernel)
  · exact passTags 3 0x376bc3159999 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2 : ∀t∈sparse 10 2 46 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw11_2_2
  · exact passTags 3 0x1f28b46988e5495df1999999 (by decide +kernel)
  · exact passTags 3 0x81 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11 : ∀t∈sparse 11 2 48 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw11_2
  · exact passTags 3 0x7370d89d307774b974953f2d599999999ed (by decide +kernel)
  · exact passTags 3 0x1c63 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2_2_2_2_2_2 : ∀t∈sparse 5 2 34 20, Good (2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 3 0x6f12d67d8ace830a5bebc750ff10199999999999999999 (by decide +kernel)
  · exact passTags 3 0x5c4399 (by decide +kernel)
  · exact passTags 3 0x6936945b0199999 (by decide +kernel)
  · exact passTags 3 0x1d3163999 (by decide +kernel)
  · exact passTags 3 0x1239 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2_2_2_2_2 : ∀t∈sparse 6 2 36 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw12_2_2_2_2_2_2_2
  · exact passTags 3 0x14c8692819999 (by decide +kernel)
  · exact passTags 3 0x2cfe0df3c6b32cd5999999999 (by decide +kernel)
  · exact passTags 3 0x15 (by decide +kernel)
  · exact passTags 3 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2_2_2_2 : ∀t∈sparse 7 2 38 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw12_2_2_2_2_2_2
  · exact passTags 3 0x15 (by decide +kernel)
  · exact passTags 3 0x1d3163999 (by decide +kernel)
  · exact passTags 3 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2_2_2 : ∀t∈sparse 8 2 40 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw12_2_2_2_2_2
  · exact passTags 3 0x81 (by decide +kernel)
  · exact passTags 3 0x376bc3159999 (by decide +kernel)
  · exact passTags 3 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2_2 : ∀t∈sparse 9 2 42 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw12_2_2_2_2
  · exact passTags 3 0x0 (by decide +kernel)
  · exact passTags 3 0x81 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2 : ∀t∈sparse 10 2 44 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw12_2_2_2
  · exact passTags 3 0x0 (by decide +kernel)
  · exact passTags 3 0x123b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2 : ∀t∈sparse 11 2 46 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw12_2_2
  · exact passTags 3 0xf6099 (by decide +kernel)
  · exact passTags 3 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12 : ∀t∈sparse 12 2 48 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw12_2
  · exact passTags 3 0xcf98199 (by decide +kernel)
  · exact passTags 3 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2_2_2_2_2_2 : ∀t∈sparse 5 2 32 21, Good (2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 2 0x3ffffffffffffffffffffffffffffffff (by decide +kernel)
  · exact passTags 2 0xffffffff (by decide +kernel)
  · exact passTags 2 0x3ffffffffffff (by decide +kernel)
  · exact passTags 2 0x3fffff (by decide +kernel)
  · exact passTags 2 0xf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2_2_2_2_2 : ∀t∈sparse 6 2 34 20, Good (2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw13_2_2_2_2_2_2_2_2
  · exact passTags 2 0xffff (by decide +kernel)
  · exact passTags 2 0xfffff (by decide +kernel)
  · exact passTags 2 0x3f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2_2_2_2 : ∀t∈sparse 7 2 36 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw13_2_2_2_2_2_2_2
  · exact passTags 2 0x3f (by decide +kernel)
  · exact passTags 2 0xfffffffff (by decide +kernel)
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2_2_2 : ∀t∈sparse 8 2 38 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw13_2_2_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)
  · exact passTags 2 0x3f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2_2 : ∀t∈sparse 9 2 40 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw13_2_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)
  · exact passTags 2 0x3ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2 : ∀t∈sparse 10 2 42 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw13_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2 : ∀t∈sparse 11 2 44 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw13_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)
  · exact passTags 2 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2 : ∀t∈sparse 12 2 46 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw13_2_2
  · exact passTags 2 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13 : ∀t∈sparse 13 2 48 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw13_2
  · exact passTags 2 0x3f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2_2_2_2_2_2 : ∀t∈sparse 5 2 30 22, Good (2::2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 2 0x3ffffffffffffffffffffffff (by decide +kernel)
  · exact passTags 2 0xfffffffffffffff (by decide +kernel)
  · exact passTags 2 0x3f (by decide +kernel)
  · exact passTags 2 0xfff (by decide +kernel)
  · exact passTags 2 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2_2_2_2_2 : ∀t∈sparse 6 2 32 21, Good (2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw14_2_2_2_2_2_2_2_2_2
  · exact passTags 2 0xfffffff (by decide +kernel)
  · exact passTags 2 0xffffffff (by decide +kernel)
  · exact passTags 2 0xf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2_2_2_2 : ∀t∈sparse 7 2 34 20, Good (2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw14_2_2_2_2_2_2_2_2
  · exact passTags 2 0x3 (by decide +kernel)
  · exact passTags 2 0x3f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2_2_2 : ∀t∈sparse 8 2 36 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw14_2_2_2_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)
  · exact passTags 2 0x3ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2_2 : ∀t∈sparse 9 2 38 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw14_2_2_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2 : ∀t∈sparse 10 2 40 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw14_2_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)
  · exact passTags 2 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2 : ∀t∈sparse 11 2 42 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw14_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2 : ∀t∈sparse 12 2 44 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw14_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2 : ∀t∈sparse 13 2 46 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw14_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14 : ∀t∈sparse 14 2 48 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw14_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2_2_2_2_2_2 : ∀t∈sparse 6 2 30 22, Good (2::2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 2 0xfffffffffffffffffffffffffffffffff (by decide +kernel)
  · exact passTags 2 0xfffffffffffffffffff (by decide +kernel)
  · exact passTags 2 0xf (by decide +kernel)
  · exact passTags 2 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2_2_2_2_2 : ∀t∈sparse 7 2 32 21, Good (2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw15_2_2_2_2_2_2_2_2_2
  · exact passTags 2 0xfffffffffff (by decide +kernel)
  · exact passTags 2 0x3ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2_2_2_2 : ∀t∈sparse 8 2 34 20, Good (2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw15_2_2_2_2_2_2_2_2
  · exact passTags 2 0x3fff (by decide +kernel)
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2_2_2 : ∀t∈sparse 9 2 36 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw15_2_2_2_2_2_2_2
  · exact passTags 2 0xf (by decide +kernel)
  · exact passTags 2 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2_2 : ∀t∈sparse 10 2 38 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2_2_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2 : ∀t∈sparse 11 2 40 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2 : ∀t∈sparse 12 2 42 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2 : ∀t∈sparse 13 2 44 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2 : ∀t∈sparse 14 2 46 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15 : ∀t∈sparse 15 2 48 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2_2_2_2_2_2 : ∀t∈sparse 7 2 30 22, Good (2::2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 2 0x3ffffffffffffffffffffffffffff (by decide +kernel)
  · exact passTags 2 0xfffffffffff (by decide +kernel)
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2_2_2_2_2 : ∀t∈sparse 8 2 32 21, Good (2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw16_2_2_2_2_2_2_2_2_2
  · exact passTags 2 0x3ffffff (by decide +kernel)
  · exact passTags 2 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2_2_2_2 : ∀t∈sparse 9 2 34 20, Good (2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2_2_2_2_2_2
  · exact passTags 2 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2_2_2 : ∀t∈sparse 10 2 36 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2_2 : ∀t∈sparse 11 2 38 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2 : ∀t∈sparse 12 2 40 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2 : ∀t∈sparse 13 2 42 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2 : ∀t∈sparse 14 2 44 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2 : ∀t∈sparse 15 2 46 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16 : ∀t∈sparse 16 2 48 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2
  · exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw17 : ∀t∈sparse 17 2 48 13, Good (t) := by
  exact passTags 2 0x3ffffffffffffffffff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw18 : ∀t∈sparse 18 2 48 13, Good (t) := by
  exact passTags 2 0x3fff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw19 : ∀t∈sparse 19 2 48 13, Good (t) := by
  exact passTags 2 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw20 : ∀t∈sparse 20 2 48 13, Good (t) := by
  exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw21 : ∀t∈sparse 21 2 48 13, Good (t) := by
  exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw22 : ∀t∈sparse 22 2 48 13, Good (t) := by
  exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw23 : ∀t∈sparse 23 2 48 13, Good (t) := by
  exact passTags 2 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw24 : ∀t∈sparse 24 2 48 13, Good (t) := by
  exact passTags 2 0x0 (by decide +kernel)

private theorem rangeChecked (w : ℕ) (width : 6 ≤ w ∧ w ≤ 24) : ∀t∈sparse w 2 48 13, Good t := by
  obtain ⟨_,_⟩ := width
  interval_cases w
  · exact sw6
  · exact sw7
  · exact sw8
  · exact sw9
  · exact sw10
  · exact sw11
  · exact sw12
  · exact sw13
  · exact sw14
  · exact sw15
  · exact sw16
  · exact sw17
  · exact sw18
  · exact sw19
  · exact sw20
  · exact sw21
  · exact sw22
  · exact sw23
  · exact sw24

theorem classify_hard (c : List ℕ) (mass : c.sum=48) (parts : ∀k∈c,2 ≤ k)
    (width : 6 ≤ c.length) (hard : ∀ o : List ℕ,o.Perm c → 14 ≤ bound o) :
    ∃q : List ℕ,q.Perm c ∧ fourteen q := by
  let q := c.mergeSort (fun a b=>decide (a ≤ b))
  have perm : q.Perm c := List.mergeSort_perm _ _
  have order : q.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) c
  have small (a : ℕ) (ha : a∈q) : 2 ≤ a := parts a (perm.mem_iff.mp ha)
  have bad := hard q.reverse ((List.reverse_perm q).trans perm)
  have known : q∈sparse q.length 2 48 13 :=
    (perm.sum_eq.trans mass) ▸ sparse_mem q 2 order small 13 (by omega)
  have lower := under c 2 parts
  rcases rangeChecked q.length (show 6 ≤ q.length ∧ q.length ≤ 24 by rw [perm.length_eq]; exact ⟨width,by omega⟩) q known with listed|⟨o,op,upper⟩
  · exact ⟨q,perm,listed⟩
  · have lower := hard o (op.trans perm)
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



open ToroidalSide35Empty


/-- A group of states with a common remaining column order. -/
structure GroupEntry where
  height : ℕ
  width : ℕ
  order : List ℕ
  codes : List ℕ
  below : ℕ
  cut : ℕ

private def entryOk (get : ℕ → GroupEntry) (i : ℕ) : Bool :=
  let g := get i
  match g.order with
  | [] => g.codes.all (fun q => chosenTerminal g.width (state g.height q))
  | a::tail =>
    let b := get g.below
    decide (g.below < i ∧ b.height=g.height ∧ b.width=g.width ∧ b.order=tail ∧ curve 48 g.cut tail ≤ 13)
    && g.codes.all (fun q=>needed g.height a g.cut b.codes (state g.height q) (weight (q%32)))

private theorem entry_sound (get : ℕ → GroupEntry) (count : ℕ)
    (checks : ∀ i < count, entryOk get i=true) (i : ℕ) (hi : i < count) :
    Gate (get i).height (get i).width (get i).order (get i).codes := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have check := checks i hi
    cases eq : (get i).order with
    | nil => exact gateEnd (by simpa [entryOk,eq] using check)
    | cons a tail =>
      simp only [entryOk,eq] at check
      obtain ⟨pre,verified⟩ := Bool.and_eq_true_iff.mp check
      obtain ⟨below,height,width,order,curve⟩ := of_decide_eq_true pre
      have prev := ih _ below (lt_trans below hi)
      rw [height,width,order] at prev
      exact gateStep _ prev curve verified

private theorem from_block {f : ℕ → Bool} {b blocks : ℕ} (hb : 0 < b)
    (valid : ∀ k < blocks, ((List.range b).all (fun j=>f (b*k+j)))=true)
    (i : ℕ) (hi : i < b*blocks) : f i=true := by
  have hk : i/b < blocks := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.mul_comm] using hi)
  have yes := List.all_eq_true.mp (valid (i/b) hk) (i%b) (List.mem_range.mpr (Nat.mod_lt i hb))
  simpa only [Nat.div_add_mod] using yes



private def nodes0 : List GroupEntry := [
⟨3,6,[],[1107456,1181184,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216],0,0⟩,
⟨3,7,[],[1107456,1181184,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216],0,0⟩,
⟨3,8,[],[1107456,1181184,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216],0,0⟩,
⟨3,9,[],[1107456,1181184,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216],0,0⟩,
⟨3,10,[],[1107456,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216],0,0⟩,
⟨3,11,[],[1107456,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216],0,0⟩,
⟨3,12,[],[1107456,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216],0,0⟩,
⟨4,6,[],[1107456,1181184,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216,185353728,188966400,189040128,192579072,196191744,196265472,199804416,199878144,203417088,203490816,369600000,369673728,373212672,373286400,376825344,376899072,380438016,380511744,553846272,553920000,557458944,557532672,557606400,561071616,738092544],0,0⟩,
⟨4,7,[],[1107456,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216,185353728,188966400,189040128,192579072,196191744,196265472,199804416,203417088,369600000,369673728,373212672,373286400,376825344,376899072,380438016,380511744,553846272,553920000,557458944,557532672,561071616],0,0⟩,
⟨4,8,[],[1107456,4720128,4793856,8332800,8406528,11945472,12019200,15558144,15631872,19170816,19244544,22783488,22857216,185353728,188966400,189040128,192579072,196191744,196265472,199804416,203417088,369600000,369673728,373212672,373286400,376825344,376899072,553846272,553920000,557458944],0,0⟩,
⟨3,6,[2],[1030657,1104385,4643328,4717069,8256000,8329741,11868672,11942413,15481344,15555085,19094029,19167757,22706701,22780429],0,13⟩,
⟨3,6,[3],[955393,1029121,4568064,4641805,8180736,8254477,11793408,11867149,15406093,15479821,19018765,19092493,22631424,22705167],0,13⟩,
⟨3,6,[4],[953857,1027585,4566541,4640264,8179213,8252936,11791885,15404557,19017229,22629901],0,13⟩,
⟨3,6,[5],[878593,952321,4491277,4565000,8103949,8177672,11716621,11790344,15329293,18941965],0,13⟩,
⟨3,6,[6],[803329,877057,950785,4416013,4489736,8028685,8102408,11641357,15254029,18866701],0,13⟩,
⟨3,6,[7],[801793,875521,4414477,4488200,8027149,8100872,11639821,15252493],0,13⟩]

private def nodes1 : List GroupEntry := [
⟨3,6,[9],[724993,798721,4337669,4411400],0,13⟩,
⟨3,6,[10],[649729,723457,4262413,7875085,11487757],0,13⟩,
⟨3,6,[12],[572944,646675,720385,4185605,7798277,11410952],0,13⟩,
⟨3,6,[13],[571408,645139,4184069],0,13⟩,
⟨3,6,[14],[496129,4108813,4182536,7721485,11334157],0,13⟩,
⟨3,7,[2],[1030657,1104385,4643328,4717069,8256000,8329741,11868672,11942413,15481344,15555085,19094029,19167757,22706701,22780429],1,13⟩,
⟨3,7,[3],[955393,1029121,4568064,4641805,8180736,8254477,11793408,11867149,15406093,15479821,19018765,19092493,22631424,22705167],1,13⟩,
⟨3,7,[4],[953857,4566541,4640264,8179213,8252936,11791885,15404557,19017229,22629901],1,13⟩,
⟨3,7,[5],[878593,952321,4491277,4565000,8103949,8177672,11716621,11790344,15329293],1,13⟩,
⟨3,7,[6],[803329,877057,950785,4416013,4489736,8028685,8102408,11641357,15254029,18866701],1,13⟩,
⟨3,7,[7],[801793,4414477,8027149,11639821,15252493],1,13⟩,
⟨3,7,[8],[726529,800257,873985,4339213,4412936,7951885,11564557,15177229],1,13⟩,
⟨3,7,[10],[649729,4262413,7875085,11487757],1,13⟩,
⟨3,8,[2],[1030657,1104385,4643328,4717069,8256000,8329741,11868672,11942413,15481344,15555085,19094029,19167757,22780429],2,13⟩,
⟨3,8,[3],[955393,1029121,4568064,4641805,8180736,8254477,11793408,11867149,15406093,15479821,19018765,19092493,22631424,22705167],2,13⟩,
⟨3,8,[4],[953857,4566541,4640264,8179213,8252936,11791885,15404557,19017229,22629901],2,13⟩]

private def nodes2 : List GroupEntry := [
⟨3,8,[5],[878593,952321,4491277,4565000,8103949,8177672,11716621,11790344,15329293],2,13⟩,
⟨3,9,[3],[955393,1029121,4568064,4641805,8180736,8254477,11793408,11867149,15406093,15479821,19018765,19092493,22631424,22705167],3,13⟩,
⟨3,9,[4],[953857,4566541,4640264,8179213,8252936,11791885,15404557,19017229,22629901],3,13⟩,
⟨3,9,[5],[878593,4491277,4565000,8103949,8177672,11716621],3,13⟩,
⟨3,10,[4],[953857,4566541,4640264,8179213,8252936,11791885,15404557,19017229,22629901],4,13⟩,
⟨3,11,[4],[953857,4566541,4640264,8179213,8252936,11791885,15404557,19017229,22629901],5,13⟩,
⟨3,12,[4],[953857,4566541,4640264,8179213,8252936,11791885,15404557,19017229,22629901],6,13⟩,
⟨4,6,[6],[803330,877058,4416002,4489730,4563462,8028674,8102402,11641358,11715074,15254030,15327755,18866702,18940422,185049603,188662286,192274950,195887630,195961353,369295886,372908558,376521230,376594951,553542158,557228558],7,13⟩,
⟨4,6,[8],[726530,800258,4339202,4412934,7951886,8025617,11564558,11638290,15177230,15250950,18863622,184972803,188585486,192198147,195810830,369219086,372831758],7,13⟩,
⟨4,7,[6],[803330,877058,4416002,4489730,4563462,8028674,8102402,11641358,11715074,15254030,15327755,18866702,18940422,185049603,188662286,192274950,195887630,369295886,372908558,376521230,553542158],8,13⟩,
⟨4,7,[9],[724994,4337666,7950347,11563014,15175686,184971267,188583948,192196611,195809287,369217540,372830212],8,13⟩,
⟨4,8,[6],[803330,877058,4416002,4489730,4563462,8028674,8102402,11641358,11715074,15254030,15327755,18866702,18940422,185049603,188662286,192274950,195887630,369295886,372908558,376521230,553542158],9,13⟩,
⟨3,6,[2,2],[953857,4566528,8179200,8252941,11791872,11865613,15404544,15478285,19017229,19090957,22629888,22703629],10,14⟩,
⟨3,6,[3,3],[803329,877057,950785,4416000,4489741,4563461,8028672,8102413,11641344,11715085,15254016,15327757,18866688,18940429],11,14⟩,
⟨3,6,[4,4],[800257,4412941,8025613,11638277,15250949,18863621],12,15⟩,
⟨3,6,[5,2],[801793,4414477,4488200,8027149,8100872,11639821,11713544,15252493,18865165],10,14⟩]

private def nodes3 : List GroupEntry := [
⟨3,6,[5,3],[726529,800257,4339213,4412936,7951885,8025608,11564557,11638280,15177229,15250952],11,14⟩,
⟨3,6,[5,4],[724993,4337677,7950349,11563013],12,15⟩,
⟨3,6,[5,5],[649729,723457,797185,4262413,4336141,7875085,7948813,11487757,11561485,15100429],13,15⟩,
⟨3,6,[5,10],[494593,4107269],17,17⟩,
⟨3,6,[6,2],[800257,873985,4412933,4486664,8025608],10,14⟩,
⟨3,6,[6,3],[724993,4337677,4411400,7950349,11563021,15175693],11,14⟩,
⟨3,6,[6,4],[723457,4336141,7948813],12,15⟩,
⟨3,6,[6,5],[648193,721921,4260877,7873549,11486221],13,15⟩,
⟨3,6,[6,6],[572929,646669,4185613,7798285],14,15⟩,
⟨3,6,[6,9],[494605,4107279],16,17⟩,
⟨3,6,[7,2],[724993,4337677,4411400,7950349,8024072,11563021,15175693],10,14⟩,
⟨3,6,[7,4],[648193,721936,4260877,7873549,11486213,15098885],12,15⟩,
⟨3,6,[7,5],[572929,646672,720385,4185613,7798285,11410957],13,15⟩,
⟨3,6,[7,7],[496129,569857,4108813,4182541,7721485,7795213,11334157],15,16⟩,
⟨3,6,[7,14],[264193,3876877],20,19⟩,
⟨3,6,[8,2],[649729,723457,797185,4262413,4336136,7875085,11487757,15100429],10,14⟩]

private def nodes4 : List GroupEntry := [
⟨3,6,[8,3],[574465,648193,721921,4187149,4260872,7799821,11412493],11,14⟩,
⟨3,6,[8,5],[571393,4184077,7796749,11409421],13,15⟩,
⟨3,6,[8,7],[494593,568336,4107277,7719949],15,16⟩,
⟨3,6,[8,12],[265729,339469,3878413],18,18⟩,
⟨3,6,[8,13],[264205,337933,3876877],19,19⟩,
⟨3,6,[8,14],[188929,262657,3801613,3875341],20,19⟩,
⟨3,6,[9,3],[572929,646657,4185613,4259336,7798285,11410957],11,14⟩,
⟨3,6,[9,9],[416269],16,17⟩,
⟨3,6,[10,10],[265729,339469,3878413],17,17⟩,
⟨3,6,[10,12],[188929,262657,3801613],18,18⟩,
⟨3,6,[11,4],[494593,4107277,7719949,11332613],12,15⟩,
⟨3,6,[11,6],[344065,417793,491536,3956749],14,15⟩,
⟨3,6,[12,4],[493057,4105733],12,15⟩,
⟨3,6,[12,5],[417793,491539,4030477,7643149],13,15⟩,
⟨3,6,[12,12],[185857,259599,3798533],18,18⟩,
⟨3,7,[2,2],[953857,4566528,4640269,8179200,8252941,11791872,11865613,15404544,15478285,19017229,19090957,22629888,22703629],21,14⟩]

private def nodes5 : List GroupEntry := [
⟨3,7,[3,3],[803329,877057,950785,4416000,4489741,4563461,8028672,8102413,11641344,11715085,15254016,15327757],22,14⟩,
⟨3,7,[4,4],[800257,4412941,8025613,11638277,15250949,18863621],23,15⟩,
⟨3,7,[5,2],[801793,4414477,4488200,8027149,8100872,11639821,11713544,15252493],21,14⟩,
⟨3,7,[5,3],[726529,800257,4339213,4412936,7951885,8025608,11564557,11638280],22,14⟩,
⟨3,7,[5,4],[724993,4337677,7950349,11563013,15175685],23,15⟩,
⟨3,7,[5,5],[649729,723457,4262413,4336141,7875085,7948813,11487757,11561485],24,15⟩,
⟨3,7,[5,10],[494593,4107269],28,17⟩,
⟨3,7,[6,2],[800257,873985,4412933,4486664,8025608],21,14⟩,
⟨3,7,[6,3],[724993,4337677,4411400,7950349,11563021,15175693],22,14⟩,
⟨3,7,[6,4],[723457,4336141,7948813],23,15⟩,
⟨3,7,[6,5],[648193,721921,4260877,7873549,11486221],24,15⟩,
⟨3,7,[7,2],[724993,4337677,4411400,7950349,8024072,11563021],21,14⟩,
⟨3,7,[7,4],[648193,4260877,7873549,11486213,15098885],23,15⟩,
⟨3,7,[7,7],[496129,4108813,7721485,11334157],26,16⟩,
⟨3,7,[7,8],[420865,494593,4033549,4107277,7646221],27,16⟩,
⟨3,7,[8,3],[574465,648193,721921,4187149,4260872,7799821,11412493],22,14⟩]

private def nodes6 : List GroupEntry := [
⟨3,7,[8,5],[571393,4184077,7796749,11409421],24,15⟩,
⟨3,7,[8,8],[419329,493069,4032013,7644677],27,16⟩,
⟨3,7,[10,3],[497665,571393,645121,4110349,4184072,7723021],22,14⟩,
⟨3,7,[10,6],[419329,493069,4032013,7644685],25,15⟩,
⟨3,7,[11,6],[344065,417793,491536,3956749],25,15⟩,
⟨3,8,[3,3],[803329,877057,950785,4416000,4489741,4563461,8028672,8102413,11641344,11715085,15254016,15327757],30,14⟩,
⟨3,8,[4,2],[877057,4489741,4563464,8102413,8176136,11715085,15327757],29,14⟩,
⟨3,8,[4,4],[800257,4412941,8025613,11638277,15250949,18863621],31,15⟩,
⟨3,8,[5,3],[726529,800257,4339213,4412936,7951885,8025608,11564557,11638280,15250952],30,14⟩,
⟨3,8,[5,5],[649729,723457,4262413,4336141,7875085,7948813,11487757,11561485],32,15⟩,
⟨3,8,[6,2],[800257,873985,4412933,4486664,8025608],29,14⟩,
⟨3,8,[6,3],[724993,4337677,4411400,7950349,11563021,15175693],30,14⟩,
⟨3,8,[6,5],[648193,4260877,7873549,11486221],32,15⟩,
⟨3,9,[3,3],[803329,877057,950785,4416000,4489741,4563461,8028672,8102413,11641344,11715085,15254016,15327757],33,14⟩,
⟨3,9,[4,4],[800257,4412941,8025613,11638277,15250949],34,15⟩,
⟨3,9,[5,5],[649729,4262413,4336141,7875085,7948813,11487757],35,15⟩]

private def nodes7 : List GroupEntry := [
⟨3,10,[4,4],[800257,4412941,8025613,11638277,15250949],36,15⟩,
⟨3,11,[4,4],[800257,4412941,8025613,11638277,15250949],37,15⟩,
⟨3,12,[4,4],[800257,4412941,8025613,11638277,15250949],38,15⟩,
⟨4,6,[6,6],[572930,646658,4185602,4259342,7798274,7872006,11410946,11484678,15097346,184819203,188431875],39,15⟩,
⟨4,6,[8,6],[496130,4108802,7721474,11334146,184742403,188355075],39,15⟩,
⟨4,6,[8,8],[419330,493058,4032002,4105734,7644674,7718406,11331078,184665603,188278275],40,16⟩,
⟨4,7,[6,6],[572930,646658,4185602,4259342,7798274,7872006,11410946,11484678,184819203,188431875,192044547,369065475],41,15⟩,
⟨4,7,[9,9],[416258,4028930,7641602,184662531,188275203],42,17⟩,
⟨4,8,[6,6],[572930,646658,4185602,4259342,7798274,7872006,11410946,11484678,184819203,188431875,192044547,369065475],43,15⟩,
⟨3,6,[4,4,4],[646657,4259333,7872005,11484677],46,17⟩,
⟨3,6,[5,5,2],[572929,646657,4185613,4259341,7798285,7872013,11410957,11484685],47,16⟩,
⟨3,6,[5,5,4],[569857,4182533],49,17⟩,
⟨3,6,[5,5,5],[494593,4107277,7719949,11332621],50,17⟩,
⟨3,6,[6,3,3],[572929,646657,720400,4185613,4259336,7798285],45,15⟩,
⟨3,6,[6,5,3],[496129,569857,4108813,4182536,7721485,11334157],48,16⟩,
⟨3,6,[6,5,5],[419329,493057,4032013],50,17⟩]

private def nodes8 : List GroupEntry := [
⟨3,6,[6,6,2],[569869,643600,4182541],52,17⟩,
⟨3,6,[6,6,3],[494593,4107277,7719941,11332613],53,17⟩,
⟨3,6,[6,6,4],[493072,4105738,7718410],54,18⟩,
⟨3,6,[6,6,5],[417793,491533,4030477,7643149],55,18⟩,
⟨3,6,[6,6,6],[342541,416269,3955213,7567885],56,18⟩,
⟨3,6,[6,12,12],[29185,102925],78,25⟩,
⟨3,6,[7,5,2],[496129,569857,4108813,4182541,7721485,7795213,11334157,11407885],47,16⟩,
⟨3,6,[7,5,5],[417793,491521,4030477,7643149],50,17⟩,
⟨3,6,[7,5,10],[262669,3875341],51,20⟩,
⟨3,6,[7,6,3],[493057],53,17⟩,
⟨3,6,[7,6,5],[416257],55,18⟩,
⟨3,6,[7,7,2],[493057,4105741,7718413],58,17⟩,
⟨3,6,[7,7,4],[416257,4028933,7641605],59,18⟩,
⟨3,6,[7,7,5],[340993,414735,3953669,7566341],60,18⟩,
⟨3,6,[7,7,7],[264193,337933,3876877,3950605,7563277],61,19⟩,
⟨3,6,[7,7,14],[105985],62,23⟩]

private def nodes9 : List GroupEntry := [
⟨3,6,[7,8,13],[105985],68,23⟩,
⟨3,6,[7,8,14],[30721,104449],69,23⟩,
⟨3,6,[7,10,12],[30721,104461],73,23⟩,
⟨3,6,[8,2,2],[646657,4259333,7872008,11484680],44,15⟩,
⟨3,6,[8,3,3],[496129,569857,4108813,4182536,7721485,11334157],45,15⟩,
⟨3,6,[8,4,4],[493057,4105733,7718405,11331077],46,17⟩,
⟨3,6,[8,5,2],[494593,4107277,7719949,11332621],47,16⟩,
⟨3,6,[8,5,3],[419329,493057,4032013],48,16⟩,
⟨3,6,[8,5,5],[342529,416269,3955213],50,17⟩,
⟨3,6,[8,6,2],[493069,4105741],52,17⟩,
⟨3,6,[8,6,3],[417793,4030477,7643141],53,17⟩,
⟨3,6,[8,6,4],[416272,4028938,7641610],54,18⟩,
⟨3,6,[8,6,5],[341005,414733,3953677],55,18⟩,
⟨3,6,[8,6,6],[265741,339469,3878413],56,18⟩,
⟨3,6,[8,6,9],[261136],57,20⟩,
⟨3,6,[8,7,4],[340993,414733,3953677],59,18⟩]

private def nodes10 : List GroupEntry := [
⟨3,6,[8,7,7],[188929,262657,3801613,3875341],61,19⟩,
⟨3,6,[8,8,2],[342529,416269,3955213],63,17⟩,
⟨3,6,[8,8,3],[267265,341005,414733,3879949,3953677],64,17⟩,
⟨3,6,[8,8,5],[264193,337921,3876877],65,19⟩,
⟨3,6,[8,8,7],[261133,3873797],66,20⟩,
⟨3,6,[8,8,12],[32257,105997],67,22⟩,
⟨3,6,[8,8,13],[30721,104461],68,23⟩,
⟨3,6,[8,10,10],[32257,105997],72,22⟩,
⟨3,6,[8,12,4],[259600,3872266],76,21⟩,
⟨3,6,[8,12,5],[184321,258061,3797005],77,21⟩,
⟨3,6,[8,12,12],[26113,99853],78,25⟩,
⟨3,6,[9,6,3],[416257,4028941],53,17⟩,
⟨3,6,[9,7,2],[416257,4028941,7641613],58,17⟩,
⟨3,6,[9,9,3],[264193,337936,3876877],70,18⟩,
⟨3,6,[9,9,9],[181261],71,22⟩,
⟨3,6,[9,10,10],[30721,104461],72,22⟩]

private def nodes11 : List GroupEntry := [
⟨3,6,[9,11,4],[185857,259585,3798541],74,20⟩,
⟨3,6,[10,2,2],[569857,4182533,7795208,11407880],44,15⟩,
⟨3,6,[10,3,3],[419329,493057,4032013],45,15⟩,
⟨3,6,[10,5,2],[417793,4030477,7643149],47,16⟩,
⟨3,6,[10,5,3],[342529,416272,3955213,4028936,7567885],48,16⟩,
⟨3,6,[10,6,2],[416269,4028941,7641610],52,17⟩,
⟨3,6,[10,10,10],[29185,102925],72,22⟩,
⟨3,6,[10,11,6],[33793,107533,181263],75,20⟩,
⟨3,7,[4,4,4],[646657,4259333,7872005,11484677,15097349],81,17⟩,
⟨3,7,[5,5,2],[572929,646657,4185613,4259341,7798285,7872013,11410957,11484685],82,16⟩,
⟨3,7,[5,5,4],[569857,4182533],84,17⟩,
⟨3,7,[5,5,5],[494593,568321,4107277,7719949,11332621],85,17⟩,
⟨3,7,[5,5,10],[339469,3952141],86,20⟩,
⟨3,7,[6,3,3],[572929,646657,720400,4185613,4259336,7798285,11410957],80,15⟩,
⟨3,7,[6,5,3],[496129,569857,4108813,7721485,11334157],83,16⟩,
⟨3,7,[6,6,2],[569869,643600,4182541],87,17⟩]

private def nodes12 : List GroupEntry := [
⟨3,7,[6,6,3],[494593,4107277,7719941,11332613],88,17⟩,
⟨3,7,[6,6,4],[493072,4105738,7718410],89,18⟩,
⟨3,7,[6,6,5],[417793,491533,4030477,7643149],90,18⟩,
⟨3,7,[7,2,2],[648193,4260877,4334600,7873549,7947272,11486221],79,15⟩,
⟨3,7,[7,5,2],[496129,569857,4108813,4182541,7721485,7795213,11334157,11407885],82,16⟩,
⟨3,7,[7,5,4],[493057,4105733],84,17⟩,
⟨3,7,[7,5,5],[417793,491521,4030477,7643149],85,17⟩,
⟨3,7,[7,6,3],[493057,4105741],88,17⟩,
⟨3,7,[7,7,2],[493057,4105741,7718413],91,17⟩,
⟨3,7,[7,7,4],[416257,4028933,7641605],92,18⟩,
⟨3,7,[7,7,7],[264193,3876877],93,19⟩,
⟨3,7,[7,7,8],[188929,262669,3801613,3875341],94,19⟩,
⟨3,7,[7,8,8],[187393,261133,3800077],97,20⟩,
⟨3,7,[7,10,6],[187393,261133,3800077],99,20⟩,
⟨3,7,[7,11,6],[112129,185869,259599],100,20⟩,
⟨3,7,[8,2,2],[646657,4259333,7872008,11484680],79,15⟩]

private def nodes13 : List GroupEntry := [
⟨3,7,[8,4,4],[493057,4105733,7718405,11331077],81,17⟩,
⟨3,7,[8,6,2],[493069,4105741],87,17⟩,
⟨3,7,[8,8,3],[267265,341005,414733,3879949,3953677],95,17⟩,
⟨3,7,[8,8,5],[264193,337921,3876877],96,19⟩,
⟨3,7,[10,10,3],[113665,187393,261133,3800077],98,18⟩,
⟨3,8,[4,4,4],[646657,4259333,7872005,11484677],103,17⟩,
⟨3,8,[5,5,5],[494593,568321,4107277,4181000,7719949],105,17⟩,
⟨3,8,[6,3,3],[572929,646657,720400,4185613,4259336,7798285,11410957],101,15⟩,
⟨3,8,[6,5,3],[496129,569857,4108813,4182536,7721485,11334157],104,16⟩,
⟨3,8,[6,6,2],[569869,4182541],106,17⟩,
⟨3,8,[6,6,3],[494593,4107277,7719941,11332613],107,17⟩,
⟨3,8,[6,6,5],[417793,4030477,7643149],108,18⟩,
⟨3,8,[7,4,2],[571393,4184077,7796749,11409413],102,16⟩,
⟨3,9,[4,4,4],[646657,4259333,7872005],110,17⟩,
⟨3,9,[5,5,5],[494593,4107277,7719949],111,17⟩,
⟨3,9,[6,3,3],[572929,646657,720400,4185613,4259336,7798285,11410957],109,15⟩]

private def nodes14 : List GroupEntry := [
⟨3,10,[4,4,4],[646657,4259333,7872005],112,17⟩,
⟨3,11,[4,4,4],[646657,4259333,7872005],113,17⟩,
⟨3,12,[4,4,4],[646657,4259333,7872005],114,17⟩,
⟨4,6,[8,6,6],[265730,339458,413186,3878402,3952142],115,18⟩,
⟨4,6,[8,8,6],[188930,262658,3801602,3875330],116,19⟩,
⟨4,6,[8,8,8],[185858,259586,3798530,3872262],117,20⟩,
⟨4,7,[6,6,6],[342530,416258,3955202,4028942,7567874,7641614,184588814],118,18⟩,
⟨4,7,[6,9,9],[259586,3872258],119,22⟩,
⟨4,8,[6,6,6],[342530,416258,3955202,4028942,7567874,7641614,184588814],120,18⟩,
⟨3,6,[5,5,5,5],[339457],124,20⟩,
⟨3,6,[6,6,6,3],[264193],129,20⟩,
⟨3,6,[6,6,6,5],[261121],131,21⟩,
⟨3,6,[6,6,6,6],[185857],132,21⟩,
⟨3,6,[6,6,12,12],[19969],133,29⟩,
⟨3,6,[6,8,12,12],[16897],170,31⟩,
⟨3,6,[6,10,10,10],[19969],182,29⟩]

private def nodes15 : List GroupEntry := [
⟨3,6,[7,5,5,5],[262657],124,20⟩,
⟨3,6,[7,6,6,5],[185857,259597],131,21⟩,
⟨3,6,[7,6,6,6],[110593,184333],132,21⟩,
⟨3,6,[7,7,5,5],[185857,259597],135,21⟩,
⟨3,6,[7,7,7,2],[261133],139,21⟩,
⟨3,6,[7,7,7,4],[184321],140,22⟩,
⟨3,6,[7,7,7,5],[109057,182785],141,22⟩,
⟨3,6,[7,7,7,7],[105985,179713],142,23⟩,
⟨3,6,[7,7,7,14],[21505],143,28⟩,
⟨3,6,[7,7,8,13],[21505],144,28⟩,
⟨3,6,[7,7,8,14],[19969],145,28⟩,
⟨3,6,[7,7,10,12],[19969],146,28⟩,
⟨3,6,[7,8,8,12],[21505],165,27⟩,
⟨3,6,[7,8,8,13],[19969],166,28⟩,
⟨3,6,[7,8,10,10],[21505],167,27⟩,
⟨3,6,[7,9,10,10],[19969],175,28⟩]

private def nodes16 : List GroupEntry := [
⟨3,6,[7,10,10,10],[18433],182,29⟩,
⟨3,6,[8,5,5,5],[261121],124,20⟩,
⟨3,6,[8,6,6,3],[261121],129,20⟩,
⟨3,6,[8,6,6,5],[184321],131,21⟩,
⟨3,6,[8,6,6,6],[109057,182797],132,21⟩,
⟨3,6,[8,7,5,10],[29185,102913],136,24⟩,
⟨3,6,[8,7,6,5],[182797],138,22⟩,
⟨3,6,[8,7,7,2],[259600],139,21⟩,
⟨3,6,[8,7,7,7],[30721,104449],142,23⟩,
⟨3,6,[8,8,4,4],[259585],149,21⟩,
⟨3,6,[8,8,5,2],[261121],150,20⟩,
⟨3,6,[8,8,5,5],[109057,182797],152,21⟩,
⟨3,6,[8,8,6,2],[259600],153,21⟩,
⟨3,6,[8,8,6,3],[184321],154,21⟩,
⟨3,6,[8,8,6,4],[182785],155,22⟩,
⟨3,6,[8,8,6,5],[107521,181261],156,22⟩]

private def nodes17 : List GroupEntry := [
⟨3,6,[8,8,6,9],[101389],158,25⟩,
⟨3,6,[8,8,7,4],[107521,181261],159,22⟩,
⟨3,6,[8,8,7,7],[29185,102913],160,23⟩,
⟨3,6,[8,8,8,2],[109057,182797],161,21⟩,
⟨3,6,[8,8,8,3],[33793,107521,181261],162,21⟩,
⟨3,6,[8,8,8,5],[30721,104461],163,23⟩,
⟨3,6,[8,8,8,7],[101377],164,25⟩,
⟨3,6,[8,8,12,4],[99841],168,26⟩,
⟨3,6,[8,8,12,5],[24577,98317],169,26⟩,
⟨3,6,[8,8,12,12],[13825],170,31⟩,
⟨3,6,[8,9,11,4],[26113,99853],176,25⟩,
⟨3,6,[8,10,10,10],[16897],182,29⟩,
⟨3,6,[8,10,11,6],[21505],183,26⟩,
⟨3,6,[9,5,5,5],[185857,259585],124,20⟩,
⟨3,6,[9,6,6,3],[185857,259585],129,20⟩,
⟨3,6,[9,6,6,5],[182785],131,21⟩]

private def nodes18 : List GroupEntry := [
⟨3,6,[9,6,6,6],[107521,181261],132,21⟩,
⟨3,6,[9,7,7,5],[105985,179725],141,22⟩,
⟨3,6,[9,7,7,7],[29185,102913],142,23⟩,
⟨3,6,[9,8,6,3],[182785],154,21⟩,
⟨3,6,[9,8,6,5],[105985,179725],156,22⟩,
⟨3,6,[9,8,6,6],[30721,104461],157,22⟩,
⟨3,6,[9,8,8,2],[107521,181261],161,21⟩,
⟨3,6,[9,9,9,3],[29185,102925],173,23⟩,
⟨3,6,[9,9,9,9],[19969],174,28⟩,
⟨3,6,[10,5,5,4],[259600],123,20⟩,
⟨3,6,[10,5,5,5],[184321],124,20⟩,
⟨3,6,[10,6,5,3],[185857,259600],126,19⟩,
⟨3,6,[10,6,5,5],[109057,182797],127,20⟩,
⟨3,6,[10,6,6,2],[259597],128,20⟩,
⟨3,6,[10,6,6,3],[184321],129,20⟩,
⟨3,6,[10,6,6,4],[182785],130,21⟩]

private def nodes19 : List GroupEntry := [
⟨3,6,[10,6,6,5],[107521,181249],131,21⟩,
⟨3,6,[10,7,5,2],[185857,259585],134,19⟩,
⟨3,6,[10,7,5,5],[107521,181249],135,21⟩,
⟨3,6,[10,7,6,3],[182797],137,21⟩,
⟨3,6,[10,7,7,2],[182785],139,21⟩,
⟨3,6,[10,7,7,4],[179713],140,22⟩,
⟨3,6,[10,8,3,3],[185857,259600],148,19⟩,
⟨3,6,[10,8,5,3],[109057,182797],151,20⟩,
⟨3,6,[10,8,6,2],[182797],153,21⟩,
⟨3,6,[10,8,6,3],[107521,181249],154,21⟩,
⟨3,6,[10,8,6,4],[179713],155,22⟩,
⟨3,6,[10,9,6,3],[179728],171,22⟩,
⟨3,6,[10,9,7,2],[179713],172,22⟩,
⟨3,6,[10,10,2,2],[259585],177,20⟩,
⟨3,6,[10,10,3,3],[109057,182797],178,20⟩,
⟨3,6,[10,10,5,2],[107521,181249],179,21⟩]

private def nodes20 : List GroupEntry := [
⟨3,6,[10,10,5,3],[32257,105985,179728],180,21⟩,
⟨3,6,[10,10,6,2],[179713],181,22⟩,
⟨3,6,[11,5,5,5],[182785],124,20⟩,
⟨3,6,[12,4,4,4],[259585],121,19⟩,
⟨3,6,[12,5,5,2],[185857,259585],122,18⟩,
⟨3,6,[12,6,3,3],[185857,259597],125,18⟩,
⟨3,6,[12,8,2,2],[259585],147,19⟩,
⟨3,7,[4,4,4,4],[493057,4105741,7718413,11331085],184,19⟩,
⟨3,7,[5,5,5,4],[414736],186,20⟩,
⟨3,7,[5,5,5,5],[339457,413197,3952141,7564813],187,20⟩,
⟨3,7,[6,5,5,5],[264193,337921,3876877],187,20⟩,
⟨3,7,[6,5,5,10],[182797,3795469],188,23⟩,
⟨3,7,[6,6,3,3],[342529,416269,489997,3955213,4028941,7567885],189,18⟩,
⟨3,7,[6,6,5,3],[265729,339469,3878413],190,19⟩,
⟨3,7,[6,6,6,2],[339469,413197,3952141],191,20⟩,
⟨3,7,[6,6,6,3],[264193,337921,3876877],192,20⟩]

private def nodes21 : List GroupEntry := [
⟨3,7,[6,6,6,4],[336385],193,21⟩,
⟨3,7,[6,6,6,5],[261121,3873797],194,21⟩,
⟨3,7,[6,7,11,6],[29185,102927],206,24⟩,
⟨3,7,[7,5,5,5],[262657,3875341],187,20⟩,
⟨3,7,[7,6,6,5],[185857,259597,3798541],194,21⟩,
⟨3,7,[7,7,2,2],[416257,4028941,7641613],195,18⟩,
⟨3,7,[7,7,5,2],[264193,337921,3876877,3950605,7563277],196,19⟩,
⟨3,7,[7,7,5,5],[185857,259597,3798541],198,21⟩,
⟨3,7,[7,7,7,2],[261133,3873805],200,21⟩,
⟨3,7,[7,7,7,4],[184321,258049,3797005],201,22⟩,
⟨3,7,[7,7,7,7],[105985],202,23⟩,
⟨3,7,[7,7,7,8],[30721,104449],203,23⟩,
⟨3,7,[7,7,8,8],[29185,102925],204,24⟩,
⟨3,7,[7,7,10,6],[29185,102925],205,24⟩,
⟨3,7,[8,4,4,4],[339457,413185,3952141],184,19⟩,
⟨3,7,[8,5,5,2],[265729,339469,413185,3878413,3952141],185,18⟩]

private def nodes22 : List GroupEntry := [
⟨3,7,[8,6,6,3],[261121,3873797],192,20⟩,
⟨3,7,[8,6,6,4],[259600,3872261],193,21⟩,
⟨3,7,[8,7,5,4],[259600,3872266],197,21⟩,
⟨3,7,[8,7,6,3],[259600,3872266],199,21⟩,
⟨3,7,[8,7,7,2],[259600,3872261],200,21⟩,
⟨3,7,[8,8,2,2],[339469,413185,3952141],207,19⟩,
⟨3,7,[8,8,4,4],[259585,3872261],208,21⟩,
⟨3,7,[8,8,6,2],[259600,3872266],209,21⟩,
⟨3,7,[8,8,8,3],[33793,107521,181261],210,21⟩,
⟨3,7,[8,8,8,5],[30721,104461],211,23⟩,
⟨3,7,[8,10,10,3],[27649,101389],212,23⟩,
⟨3,8,[4,4,4,4],[493057,4105741,7718413,11331085],213,19⟩,
⟨3,8,[5,5,5,5],[339457,413197,3952141,4025869,7564813],214,20⟩,
⟨3,8,[6,6,3,3],[342529,416269,489997,3955213,4028941,7567885],215,18⟩,
⟨3,8,[6,6,5,3],[265729,339469,3878413,3952141],216,19⟩,
⟨3,8,[6,6,6,2],[339469,3952141],217,20⟩]

private def nodes23 : List GroupEntry := [
⟨3,8,[6,6,6,3],[264193,337921,3876877],218,20⟩,
⟨3,8,[6,6,6,5],[261121,3873797],219,21⟩,
⟨3,8,[7,7,4,2],[339457,3952133,7564805],220,19⟩,
⟨3,9,[4,4,4,4],[493057,4105741,7718413],221,19⟩,
⟨3,9,[5,5,5,5],[339457,3952141,7564813],222,20⟩,
⟨3,9,[6,6,3,3],[342529,416269,489997,3955213,4028941,7567885],223,18⟩,
⟨3,10,[4,4,4,4],[493057,4105741,7718413],224,19⟩,
⟨3,11,[4,4,4,4],[493057,4105741,7718413],225,19⟩,
⟨3,12,[4,4,4,4],[493057,4105741,7718413],226,19⟩,
⟨4,6,[8,8,6,6],[32258,105986,179726],227,22⟩,
⟨4,6,[8,8,8,6],[29186,102914],228,23⟩,
⟨4,6,[8,8,8,8],[26114,99842],229,25⟩,
⟨4,7,[6,6,6,6],[185858,259586,3798530,3872262],230,21⟩,
⟨4,7,[6,6,9,9],[102914],231,26⟩,
⟨4,8,[6,6,6,6],[185858,259586,3798530,3872262],232,21⟩,
⟨3,6,[5,6,8,12,12],[9217],238,36⟩]

private def nodes24 : List GroupEntry := [
⟨3,6,[5,8,8,12,12],[6145],281,38⟩,
⟨3,6,[5,8,10,10,10],[9217],283,35⟩,
⟨3,6,[6,6,6,6,6],[29185],236,25⟩,
⟨3,6,[6,6,6,12,12],[10753],237,34⟩,
⟨3,6,[6,6,10,10,10],[10753],239,34⟩,
⟨3,6,[6,7,7,8,14],[10753],250,33⟩,
⟨3,6,[6,7,7,10,12],[10753],251,33⟩,
⟨3,6,[6,7,8,8,13],[10753],253,33⟩,
⟨3,6,[6,7,9,10,10],[10753],255,33⟩,
⟨3,6,[6,7,10,10,10],[9217],256,35⟩,
⟨3,6,[6,9,9,9,9],[10753],296,35⟩,
⟨3,6,[7,6,6,6,6],[27649],236,25⟩,
⟨3,6,[7,7,6,6,6],[26113],242,25⟩,
⟨3,6,[7,7,7,7,4],[26113],245,26⟩,
⟨3,6,[7,7,7,7,5],[24577],246,26⟩,
⟨3,6,[7,7,7,7,7],[21505],247,28⟩]

private def nodes25 : List GroupEntry := [
⟨3,6,[7,7,7,7,14],[10753],248,33⟩,
⟨3,6,[7,7,7,8,13],[10753],249,33⟩,
⟨3,6,[7,7,8,8,12],[10753],252,32⟩,
⟨3,6,[7,7,8,10,10],[10753],254,32⟩,
⟨3,6,[7,8,10,10,10],[6145],283,35⟩,
⟨3,6,[7,8,10,11,6],[10753],284,32⟩,
⟨3,6,[8,6,6,6,6],[26113],236,25⟩,
⟨3,6,[8,7,6,6,6],[24577],242,25⟩,
⟨3,6,[8,7,7,7,5],[23041],246,26⟩,
⟨3,6,[8,7,7,7,7],[19969],247,28⟩,
⟨3,6,[8,8,6,6,5],[24577],259,26⟩,
⟨3,6,[8,8,6,6,6],[23041],260,26⟩,
⟨3,6,[8,8,7,5,10],[16897],261,29⟩,
⟨3,6,[8,8,7,7,7],[18433],264,28⟩,
⟨3,6,[8,8,8,5,5],[23041],267,26⟩,
⟨3,6,[8,8,8,6,3],[24577],269,26⟩]

private def nodes26 : List GroupEntry := [
⟨3,6,[8,8,8,6,5],[21505],271,27⟩,
⟨3,6,[8,8,8,6,9],[15361],272,31⟩,
⟨3,6,[8,8,8,7,4],[21505],273,27⟩,
⟨3,6,[8,8,8,7,7],[16897],274,28⟩,
⟨3,6,[8,8,8,8,2],[23041],275,26⟩,
⟨3,6,[8,8,8,8,3],[21505],276,26⟩,
⟨3,6,[8,8,8,8,5],[18433],277,28⟩,
⟨3,6,[8,8,8,8,7],[15361],278,31⟩,
⟨3,6,[8,8,8,12,4],[13825],279,32⟩,
⟨3,6,[8,8,8,12,5],[12289],280,32⟩,
⟨3,6,[8,8,9,11,4],[13825],282,31⟩,
⟨3,6,[8,8,10,10,10],[4609],283,35⟩,
⟨3,6,[9,6,6,6,6],[24577],236,25⟩,
⟨3,6,[9,7,7,7,7],[18433],247,28⟩,
⟨3,6,[9,8,6,6,6],[21505],260,26⟩,
⟨3,6,[9,8,7,7,7],[16897],264,28⟩]

private def nodes27 : List GroupEntry := [
⟨3,6,[9,8,8,7,4],[19969],273,27⟩,
⟨3,6,[9,8,8,7,7],[15361],274,28⟩,
⟨3,6,[9,8,8,8,2],[21505],275,26⟩,
⟨3,6,[9,8,8,8,3],[19969],276,26⟩,
⟨3,6,[9,9,6,6,6],[19969],288,27⟩,
⟨3,6,[9,9,7,7,7],[15361],290,29⟩,
⟨3,6,[9,9,8,6,6],[16897],293,28⟩,
⟨3,6,[9,9,8,8,2],[19969],294,27⟩,
⟨3,6,[9,9,9,9,3],[15361],295,29⟩,
⟨3,6,[10,6,6,6,3],[27649],234,23⟩,
⟨3,6,[10,6,6,6,5],[24577],235,25⟩,
⟨3,6,[10,6,6,6,6],[23041],236,25⟩,
⟨3,6,[10,7,6,6,6],[21505],242,25⟩,
⟨3,6,[10,7,7,5,5],[23041],243,25⟩,
⟨3,6,[10,7,7,7,2],[24577],244,25⟩,
⟨3,6,[10,7,7,7,5],[19969],246,26⟩]

private def nodes28 : List GroupEntry := [
⟨3,6,[10,7,7,7,7],[16897],247,28⟩,
⟨3,6,[10,8,6,6,3],[24577],258,25⟩,
⟨3,6,[10,8,6,6,5],[21505],259,26⟩,
⟨3,6,[10,8,6,6,6],[19969],260,26⟩,
⟨3,6,[10,8,7,6,5],[19969],262,27⟩,
⟨3,6,[10,8,8,5,5],[19969],267,26⟩,
⟨3,6,[10,8,8,8,2],[19969],275,26⟩,
⟨3,6,[10,9,6,6,5],[19969],287,27⟩,
⟨3,6,[10,9,6,6,6],[18433],288,27⟩,
⟨3,6,[10,9,7,7,5],[16897],289,28⟩,
⟨3,6,[10,9,8,6,5],[16897],292,28⟩,
⟨3,6,[10,10,5,5,5],[21505],298,26⟩,
⟨3,6,[10,10,6,5,5],[19969],300,26⟩,
⟨3,6,[10,10,6,6,3],[21505],302,26⟩,
⟨3,6,[10,10,6,6,4],[19969],303,27⟩,
⟨3,6,[10,10,6,6,5],[18433],304,27⟩]

private def nodes29 : List GroupEntry := [
⟨3,6,[10,10,7,5,5],[18433],306,27⟩,
⟨3,6,[10,10,7,6,3],[19969],307,27⟩,
⟨3,6,[10,10,7,7,2],[19969],308,27⟩,
⟨3,6,[10,10,7,7,4],[16897],309,29⟩,
⟨3,6,[10,10,8,5,3],[19969],311,26⟩,
⟨3,6,[10,10,8,6,2],[19969],312,27⟩,
⟨3,6,[10,10,8,6,3],[18433],313,27⟩,
⟨3,6,[10,10,8,6,4],[16897],314,29⟩,
⟨3,6,[10,10,9,6,3],[16897],315,29⟩,
⟨3,6,[10,10,9,7,2],[16897],316,29⟩,
⟨3,6,[10,10,10,3,3],[19969],318,26⟩,
⟨3,6,[10,10,10,5,2],[18433],319,27⟩,
⟨3,6,[10,10,10,5,3],[16897],320,27⟩,
⟨3,6,[10,10,10,6,2],[16897],321,29⟩,
⟨3,6,[11,6,6,6,6],[21505],236,25⟩,
⟨3,6,[11,7,6,6,6],[19969],242,25⟩]

private def nodes30 : List GroupEntry := [
⟨3,6,[11,7,7,7,5],[18433],246,26⟩,
⟨3,6,[11,8,6,6,6],[18433],260,26⟩,
⟨3,6,[11,8,8,6,4],[18433],270,27⟩,
⟨3,6,[11,8,8,8,2],[18433],275,26⟩,
⟨3,6,[11,8,8,8,7],[10753],278,31⟩,
⟨3,6,[11,9,8,6,3],[18433],291,27⟩,
⟨3,6,[11,10,5,5,5],[19969],298,26⟩,
⟨3,6,[11,10,6,6,3],[19969],302,26⟩,
⟨3,6,[11,11,5,5,5],[18433],322,27⟩,
⟨3,6,[12,5,5,5,5],[26113],233,23⟩,
⟨3,6,[12,6,6,6,3],[24577],234,23⟩,
⟨3,6,[12,6,6,6,5],[21505],235,25⟩,
⟨3,6,[12,7,5,5,5],[23041],240,24⟩,
⟨3,6,[12,7,6,6,5],[19969],241,25⟩,
⟨3,6,[12,7,7,5,5],[19969],243,25⟩,
⟨3,6,[12,8,5,5,5],[21505],257,25⟩]

private def nodes31 : List GroupEntry := [
⟨3,6,[12,8,7,7,2],[19969],263,26⟩,
⟨3,6,[12,8,8,4,4],[19969],265,26⟩,
⟨3,6,[12,8,8,5,2],[21505],266,25⟩,
⟨3,6,[12,8,8,6,2],[19969],268,26⟩,
⟨3,6,[12,9,5,5,5],[19969],285,25⟩,
⟨3,6,[12,9,6,6,3],[19969],286,25⟩,
⟨3,6,[12,10,5,5,4],[19969],297,26⟩,
⟨3,6,[12,10,6,5,3],[19969],299,25⟩,
⟨3,6,[12,10,6,6,2],[19969],301,26⟩,
⟨3,6,[12,10,7,5,2],[19969],305,25⟩,
⟨3,6,[12,10,8,3,3],[19969],310,25⟩,
⟨3,6,[12,10,10,2,2],[19969],317,26⟩,
⟨3,6,[12,12,4,4,4],[19969],323,26⟩,
⟨3,6,[12,12,5,5,2],[19969],324,25⟩,
⟨3,6,[12,12,6,3,3],[19969],325,25⟩,
⟨3,6,[12,12,8,2,2],[19969],326,26⟩]

private def nodes32 : List GroupEntry := [
⟨3,6,[14,5,5,5,5],[23041],233,23⟩,
⟨3,7,[5,5,5,5,4],[259597],328,23⟩,
⟨3,7,[5,5,5,5,5],[184321],329,23⟩,
⟨3,7,[6,5,5,5,5],[182785],329,23⟩,
⟨3,7,[6,6,5,5,10],[26113,99841],331,27⟩,
⟨3,7,[6,6,6,3,3],[185857,259597],332,21⟩,
⟨3,7,[6,6,6,5,3],[109057,182797],333,22⟩,
⟨3,7,[6,6,6,6,2],[182797],334,23⟩,
⟨3,7,[6,6,6,6,3],[107521,181261],335,23⟩,
⟨3,7,[6,6,6,6,4],[179725],336,25⟩,
⟨3,7,[6,6,6,6,5],[104449],337,25⟩,
⟨3,7,[6,6,7,11,6],[19969],338,28⟩,
⟨3,7,[6,7,7,8,8],[19969],348,29⟩,
⟨3,7,[6,7,7,10,6],[19969],349,29⟩,
⟨3,7,[6,8,10,10,3],[18433],362,28⟩,
⟨3,7,[7,5,5,5,5],[181249],329,23⟩]

private def nodes33 : List GroupEntry := [
⟨3,7,[7,6,5,5,5],[105985,179725],330,23⟩,
⟨3,7,[7,6,6,6,3],[105985,179725],335,23⟩,
⟨3,7,[7,6,6,6,5],[102913],337,25⟩,
⟨3,7,[7,7,5,5,5],[104449],339,24⟩,
⟨3,7,[7,7,7,5,2],[105985,179713],342,23⟩,
⟨3,7,[7,7,7,5,5],[27649,101389],343,25⟩,
⟨3,7,[7,7,7,7,2],[102913],344,25⟩,
⟨3,7,[7,7,7,7,4],[26113,99853],345,26⟩,
⟨3,7,[7,7,7,7,7],[21505],346,28⟩,
⟨3,7,[7,7,7,7,8],[19969],347,28⟩,
⟨3,7,[7,7,7,8,8],[18433],348,29⟩,
⟨3,7,[8,4,4,4,4],[259585],327,21⟩,
⟨3,7,[8,5,5,5,5],[105985,179725],329,23⟩,
⟨3,7,[8,6,6,6,2],[105985,179725],334,23⟩,
⟨3,7,[8,7,6,6,5],[26113,99853],340,25⟩,
⟨3,7,[8,7,7,7,2],[101377],344,25⟩]

private def nodes34 : List GroupEntry := [
⟨3,7,[8,8,4,4,4],[105985,179725],350,23⟩,
⟨3,7,[8,8,5,5,2],[32257,105985,179725],351,22⟩,
⟨3,7,[8,8,6,6,3],[101377],352,25⟩,
⟨3,7,[8,8,6,6,4],[99841],353,26⟩,
⟨3,7,[8,8,7,5,4],[99841],354,26⟩,
⟨3,7,[8,8,7,6,3],[99841],355,26⟩,
⟨3,7,[8,8,7,7,2],[99841],356,26⟩,
⟨3,7,[8,8,8,2,2],[105985,179725],357,23⟩,
⟨3,7,[8,8,8,4,4],[99841],358,26⟩,
⟨3,7,[8,8,8,6,2],[99841],359,26⟩,
⟨3,7,[8,8,8,8,3],[21505],360,26⟩,
⟨3,7,[8,8,8,8,5],[18433],361,28⟩,
⟨3,7,[10,6,6,3,3],[32257,105985,179725],332,21⟩,
⟨3,7,[10,7,7,2,2],[179713],341,22⟩,
⟨3,8,[4,4,4,4,4],[339457,413185,3952141],363,21⟩,
⟨3,8,[5,5,5,5,5],[184321,258061,3797005,3870733],364,23⟩]

private def nodes35 : List GroupEntry := [
⟨3,8,[6,6,6,3,3],[185857,259597,3798541],365,21⟩,
⟨3,8,[6,6,6,5,3],[109057,182797,3795469],366,22⟩,
⟨3,8,[6,6,6,6,2],[182797,3795469],367,23⟩,
⟨3,8,[6,6,6,6,3],[107521,181261],368,23⟩,
⟨3,8,[6,6,6,6,5],[104449],369,25⟩,
⟨3,8,[7,5,5,5,5],[181249,3793933],364,23⟩,
⟨3,8,[7,7,7,4,2],[181249,3793925],370,23⟩,
⟨3,8,[8,4,4,4,4],[259585,3872261],363,21⟩,
⟨3,9,[4,4,4,4,4],[339457,3952141,7564813],371,21⟩,
⟨3,9,[5,5,5,5,5],[184321,3797005],372,23⟩,
⟨3,9,[6,6,6,3,3],[185857,259597,3798541],373,21⟩,
⟨3,10,[4,4,4,4,4],[339457,3952141,7564813],374,21⟩,
⟨3,11,[4,4,4,4,4],[339457,3952141,7564813],375,21⟩,
⟨3,12,[4,4,4,4,4],[339457,3952141,7564813],376,21⟩,
⟨4,6,[8,8,8,6,6],[19970],377,27⟩,
⟨4,6,[8,8,8,8,6],[16898],378,28⟩]

private def nodes36 : List GroupEntry := [
⟨4,6,[8,8,8,8,8],[13826],379,31⟩,
⟨4,6,[9,8,8,6,6],[18434],377,27⟩,
⟨4,6,[10,8,8,6,6],[16898],377,27⟩,
⟨4,7,[6,6,6,6,6],[29186,102914],380,25⟩,
⟨4,7,[6,6,6,9,9],[19970],381,30⟩,
⟨4,7,[8,6,6,6,6],[26114,99842],380,25⟩,
⟨4,8,[6,6,6,6,6],[29186,102914],382,25⟩,
⟨3,6,[2,8,8,10,10,10],[1537],427,43⟩,
⟨3,6,[3,5,8,8,12,12],[1537],384,43⟩,
⟨3,6,[3,7,8,10,10,10],[1537],404,42⟩,
⟨3,6,[5,5,6,8,12,12],[1537],383,41⟩,
⟨3,6,[5,5,8,10,10,10],[1537],385,40⟩,
⟨3,6,[5,6,7,10,10,10],[1537],393,41⟩,
⟨3,6,[6,6,6,6,12,12],[1537],387,39⟩,
⟨3,6,[6,6,6,10,10,10],[1537],388,39⟩,
⟨3,6,[6,6,7,7,8,14],[1537],389,38⟩]

private def nodes37 : List GroupEntry := [
⟨3,6,[6,6,7,7,10,12],[1537],390,38⟩,
⟨3,6,[6,6,7,8,8,13],[1537],391,38⟩,
⟨3,6,[6,6,7,9,10,10],[1537],392,38⟩,
⟨3,6,[6,6,9,9,9,9],[1537],394,41⟩,
⟨3,6,[6,7,7,7,7,14],[1537],400,39⟩,
⟨3,6,[6,7,7,7,8,13],[1537],401,39⟩,
⟨3,6,[6,7,7,8,8,12],[1537],402,38⟩,
⟨3,6,[6,7,7,8,10,10],[1537],403,38⟩,
⟨3,6,[6,7,8,10,11,6],[1537],405,38⟩,
⟨3,6,[6,11,8,8,8,7],[1537],484,41⟩,
⟨3,6,[7,8,8,8,12,5],[1537],425,39⟩,
⟨3,6,[8,8,8,8,12,4],[1537],424,39⟩,
⟨3,6,[8,8,8,9,11,4],[1537],426,38⟩,
⟨3,6,[9,8,8,8,6,9],[1537],417,38⟩,
⟨3,6,[9,8,8,8,8,7],[1537],423,38⟩,
⟨3,6,[9,9,8,8,7,7],[1537],433,35⟩]

private def nodes38 : List GroupEntry := [
⟨3,6,[9,9,9,7,7,7],[1537],437,36⟩,
⟨3,6,[9,9,9,9,9,3],[1537],440,36⟩,
⟨3,6,[10,8,8,7,5,10],[1537],412,35⟩,
⟨3,6,[10,8,8,8,7,7],[1537],419,34⟩,
⟨3,6,[10,9,8,7,7,7],[1537],431,35⟩,
⟨3,6,[10,9,9,8,6,6],[1537],438,35⟩,
⟨3,6,[10,10,7,7,7,7],[1537],448,36⟩,
⟨3,6,[10,10,9,7,7,5],[1537],457,36⟩,
⟨3,6,[10,10,9,8,6,5],[1537],458,36⟩,
⟨3,6,[10,10,10,7,7,4],[1537],467,37⟩,
⟨3,6,[10,10,10,8,6,4],[1537],471,37⟩,
⟨3,6,[10,10,10,9,6,3],[1537],472,37⟩,
⟨3,6,[10,10,10,9,7,2],[1537],473,37⟩,
⟨3,6,[10,10,10,10,5,3],[1537],476,35⟩,
⟨3,6,[10,10,10,10,6,2],[1537],477,37⟩,
⟨3,6,[11,8,8,7,7,7],[1537],413,34⟩]

private def nodes39 : List GroupEntry := [
⟨3,6,[11,8,8,8,8,5],[1537],422,34⟩,
⟨3,6,[11,9,7,7,7,7],[1537],429,35⟩,
⟨3,6,[11,10,9,6,6,6],[1537],456,35⟩,
⟨3,6,[11,10,10,6,6,5],[1537],463,35⟩,
⟨3,6,[11,10,10,7,5,5],[1537],464,35⟩,
⟨3,6,[11,10,10,8,6,3],[1537],470,35⟩,
⟨3,6,[11,10,10,10,5,2],[1537],475,35⟩,
⟨3,6,[11,11,7,7,7,5],[1537],480,35⟩,
⟨3,6,[11,11,8,6,6,6],[1537],481,35⟩,
⟨3,6,[11,11,8,8,6,4],[1537],482,36⟩,
⟨3,6,[11,11,8,8,8,2],[1537],483,35⟩,
⟨3,6,[11,11,9,8,6,3],[1537],485,36⟩,
⟨3,6,[11,11,11,5,5,5],[1537],488,36⟩,
⟨3,6,[12,8,7,7,7,7],[1537],409,34⟩,
⟨3,6,[12,9,8,8,7,4],[1537],432,34⟩,
⟨3,6,[12,9,8,8,8,3],[1537],435,33⟩]

private def nodes40 : List GroupEntry := [
⟨3,6,[12,9,9,6,6,6],[1537],436,34⟩,
⟨3,6,[12,9,9,8,8,2],[1537],439,34⟩,
⟨3,6,[12,10,7,7,7,5],[1537],447,34⟩,
⟨3,6,[12,10,8,6,6,6],[1537],451,34⟩,
⟨3,6,[12,10,8,7,6,5],[1537],452,35⟩,
⟨3,6,[12,10,8,8,5,5],[1537],453,34⟩,
⟨3,6,[12,10,8,8,8,2],[1537],454,34⟩,
⟨3,6,[12,10,9,6,6,5],[1537],455,35⟩,
⟨3,6,[12,10,10,6,5,5],[1537],460,34⟩,
⟨3,6,[12,10,10,6,6,4],[1537],462,35⟩,
⟨3,6,[12,10,10,7,6,3],[1537],465,35⟩,
⟨3,6,[12,10,10,7,7,2],[1537],466,35⟩,
⟨3,6,[12,10,10,8,5,3],[1537],468,34⟩,
⟨3,6,[12,10,10,8,6,2],[1537],469,35⟩,
⟨3,6,[12,10,10,10,3,3],[1537],474,34⟩,
⟨3,6,[12,11,7,6,6,6],[1537],479,33⟩]

private def nodes41 : List GroupEntry := [
⟨3,6,[12,11,10,5,5,5],[1537],486,35⟩,
⟨3,6,[12,11,10,6,6,3],[1537],487,35⟩,
⟨3,6,[12,12,7,6,6,5],[1537],493,34⟩,
⟨3,6,[12,12,7,7,5,5],[1537],494,34⟩,
⟨3,6,[12,12,8,7,7,2],[1537],496,35⟩,
⟨3,6,[12,12,8,8,4,4],[1537],497,35⟩,
⟨3,6,[12,12,8,8,6,2],[1537],499,35⟩,
⟨3,6,[12,12,9,5,5,5],[1537],500,34⟩,
⟨3,6,[12,12,9,6,6,3],[1537],501,34⟩,
⟨3,6,[12,12,10,5,5,4],[1537],502,35⟩,
⟨3,6,[12,12,10,6,5,3],[1537],503,34⟩,
⟨3,6,[12,12,10,6,6,2],[1537],504,35⟩,
⟨3,6,[12,12,10,7,5,2],[1537],505,34⟩,
⟨3,6,[12,12,10,8,3,3],[1537],506,34⟩,
⟨3,6,[12,12,10,10,2,2],[1537],507,35⟩,
⟨3,6,[12,12,12,4,4,4],[1537],508,35⟩]

private def nodes42 : List GroupEntry := [
⟨3,6,[12,12,12,5,5,2],[1537],509,34⟩,
⟨3,6,[12,12,12,6,3,3],[1537],510,34⟩,
⟨3,6,[12,12,12,8,2,2],[1537],511,35⟩,
⟨3,6,[13,7,7,7,7,7],[1537],399,33⟩,
⟨3,6,[13,8,8,8,6,5],[1537],416,33⟩,
⟨3,6,[13,8,8,8,7,4],[1537],418,33⟩,
⟨3,6,[13,8,8,8,8,3],[1537],421,32⟩,
⟨3,6,[13,9,8,6,6,6],[1537],430,33⟩,
⟨3,6,[13,9,8,8,8,2],[1537],434,33⟩,
⟨3,6,[13,10,7,6,6,6],[1537],444,32⟩,
⟨3,6,[13,10,8,6,6,5],[1537],450,34⟩,
⟨3,6,[13,10,10,5,5,5],[1537],459,34⟩,
⟨3,6,[13,10,10,6,6,3],[1537],461,34⟩,
⟨3,6,[13,11,6,6,6,6],[1537],478,33⟩,
⟨3,6,[13,12,6,6,6,5],[1537],491,34⟩,
⟨3,6,[13,12,8,5,5,5],[1537],495,34⟩]

private def nodes43 : List GroupEntry := [
⟨3,6,[13,12,8,8,5,2],[1537],498,34⟩,
⟨3,6,[14,8,7,7,7,5],[1537],408,32⟩,
⟨3,6,[14,8,8,6,6,6],[1537],411,32⟩,
⟨3,6,[14,8,8,8,5,5],[1537],414,32⟩,
⟨3,6,[14,8,8,8,8,2],[1537],420,32⟩,
⟨3,6,[14,10,6,6,6,6],[1537],443,32⟩,
⟨3,6,[14,10,7,7,5,5],[1537],445,32⟩,
⟨3,6,[14,12,7,5,5,5],[1537],492,33⟩,
⟨3,6,[14,14,5,5,5,5],[1537],512,33⟩,
⟨3,6,[15,7,7,7,7,5],[1537],398,31⟩,
⟨3,6,[15,8,7,6,6,6],[1537],407,31⟩,
⟨3,6,[15,8,8,6,6,5],[1537],410,32⟩,
⟨3,6,[15,8,8,8,6,3],[1537],415,32⟩,
⟨3,6,[15,9,6,6,6,6],[1537],428,31⟩,
⟨3,6,[15,10,6,6,6,5],[1537],442,32⟩,
⟨3,6,[15,10,7,7,7,2],[1537],446,32⟩]

private def nodes44 : List GroupEntry := [
⟨3,6,[15,10,8,6,6,3],[1537],449,32⟩,
⟨3,6,[15,12,6,6,6,3],[1537],490,31⟩,
⟨3,6,[16,7,7,6,6,6],[1537],396,30⟩,
⟨3,6,[16,7,7,7,7,4],[1537],397,31⟩,
⟨3,6,[16,8,6,6,6,6],[1537],406,31⟩,
⟨3,6,[16,12,5,5,5,5],[1537],489,31⟩,
⟨3,6,[17,7,6,6,6,6],[1537],395,30⟩,
⟨3,6,[17,10,6,6,6,3],[1537],441,30⟩,
⟨3,6,[18,6,6,6,6,6],[1537],386,29⟩,
⟨3,7,[3,7,7,7,7,8],[15361],537,33⟩,
⟨3,7,[3,7,7,7,8,8],[13825],538,35⟩,
⟨3,7,[6,6,6,5,5,10],[16897],516,31⟩,
⟨3,7,[6,6,6,6,6,3],[24577],520,27⟩,
⟨3,7,[6,6,6,6,6,5],[21505],522,29⟩,
⟨3,7,[6,6,6,7,11,6],[10753],523,33⟩,
⟨3,7,[6,6,7,7,8,8],[10753],524,34⟩]

private def nodes45 : List GroupEntry := [
⟨3,7,[6,6,7,7,10,6],[10753],525,34⟩,
⟨3,7,[6,6,8,10,10,3],[9217],526,33⟩,
⟨3,7,[6,7,7,7,7,8],[10753],537,33⟩,
⟨3,7,[6,8,8,8,8,5],[9217],555,34⟩,
⟨3,7,[7,6,6,6,6,5],[19969],522,29⟩,
⟨3,7,[7,7,5,5,5,5],[23041],527,28⟩,
⟨3,7,[7,7,7,5,5,5],[19969],531,29⟩,
⟨3,7,[7,7,7,7,5,5],[16897],533,30⟩,
⟨3,7,[7,7,7,7,7,2],[18433],534,30⟩,
⟨3,7,[7,7,7,7,7,4],[15361],535,31⟩,
⟨3,7,[7,7,7,7,7,7],[10753],536,33⟩,
⟨3,7,[7,7,7,7,7,8],[9217],537,33⟩,
⟨3,7,[8,7,6,6,6,5],[16897],530,30⟩,
⟨3,7,[8,7,7,7,7,2],[16897],534,30⟩,
⟨3,7,[8,7,7,7,7,4],[13825],535,31⟩,
⟨3,7,[8,8,5,5,5,5],[19969],540,28⟩]

private def nodes46 : List GroupEntry := [
⟨3,7,[8,8,7,6,6,5],[13825],542,31⟩,
⟨3,7,[8,8,7,7,7,2],[15361],543,31⟩,
⟨3,7,[8,8,8,4,4,4],[19969],544,28⟩,
⟨3,7,[8,8,8,5,5,2],[19969],545,27⟩,
⟨3,7,[8,8,8,6,6,3],[15361],546,31⟩,
⟨3,7,[8,8,8,6,6,4],[13825],547,32⟩,
⟨3,7,[8,8,8,7,5,4],[13825],548,32⟩,
⟨3,7,[8,8,8,7,6,3],[13825],549,32⟩,
⟨3,7,[8,8,8,7,7,2],[13825],550,32⟩,
⟨3,7,[8,8,8,8,2,2],[19969],551,28⟩,
⟨3,7,[8,8,8,8,4,4],[13825],552,32⟩,
⟨3,7,[8,8,8,8,6,2],[13825],553,32⟩,
⟨3,7,[8,8,8,8,8,3],[9217],554,32⟩,
⟨3,7,[9,6,6,6,6,3],[19969],520,27⟩,
⟨3,7,[9,6,6,6,6,5],[16897],522,29⟩,
⟨3,7,[10,5,5,5,5,5],[21505],514,26⟩]

private def nodes47 : List GroupEntry := [
⟨3,7,[10,6,5,5,5,5],[19969],515,27⟩,
⟨3,7,[10,6,6,6,5,3],[19969],518,26⟩,
⟨3,7,[10,6,6,6,6,2],[19969],519,27⟩,
⟨3,7,[10,6,6,6,6,3],[18433],520,27⟩,
⟨3,7,[10,6,6,6,6,4],[16897],521,29⟩,
⟨3,7,[10,7,5,5,5,5],[18433],527,28⟩,
⟨3,7,[10,7,6,5,5,5],[16897],528,28⟩,
⟨3,7,[10,7,6,6,6,3],[16897],529,28⟩,
⟨3,7,[10,7,7,7,5,2],[16897],532,28⟩,
⟨3,7,[10,8,5,5,5,5],[16897],540,28⟩,
⟨3,7,[10,8,6,6,6,2],[16897],541,28⟩,
⟨3,7,[10,10,6,6,3,3],[16897],556,27⟩,
⟨3,7,[10,10,7,7,2,2],[16897],557,29⟩,
⟨3,7,[11,5,5,5,5,5],[19969],514,26⟩,
⟨3,7,[12,5,5,5,5,4],[19969],513,26⟩,
⟨3,7,[12,6,6,6,3,3],[19969],517,25⟩]

private def nodes48 : List GroupEntry := [
⟨3,7,[12,8,4,4,4,4],[19969],539,26⟩,
⟨3,8,[4,4,4,4,4,4],[259585],558,23⟩,
⟨3,8,[5,5,5,5,5,5],[102913],559,26⟩,
⟨3,8,[6,5,5,5,5,5],[27649,101377],559,26⟩,
⟨3,8,[6,6,6,6,3,3],[29185,102925],560,25⟩,
⟨3,8,[6,6,6,6,5,3],[26113,99841],561,26⟩,
⟨3,8,[6,6,6,6,6,2],[26113,99841],562,27⟩,
⟨3,8,[6,6,6,6,6,3],[24577,98317],563,27⟩,
⟨3,8,[6,6,6,6,6,5],[21505],564,29⟩,
⟨3,8,[7,7,5,5,5,5],[23041,96769],565,28⟩,
⟨3,8,[7,7,7,7,4,2],[23041,96769],566,28⟩,
⟨3,8,[8,4,4,4,4,4],[105985,179725],558,23⟩,
⟨3,8,[8,8,4,4,4,4],[99841],567,26⟩,
⟨3,9,[4,4,4,4,4,4],[259585,3872261],568,23⟩,
⟨3,9,[5,5,5,5,5,5],[102913],569,26⟩,
⟨3,9,[6,6,6,6,3,3],[29185,102925],570,25⟩]

private def nodes49 : List GroupEntry := [
⟨3,10,[4,4,4,4,4,4],[259585,3872261],571,23⟩,
⟨3,11,[4,4,4,4,4,4],[259585,3872261],572,23⟩,
⟨3,12,[4,4,4,4,4,4],[259585,3872261],573,23⟩,
⟨4,6,[8,8,8,8,8,8],[1538],576,38⟩,
⟨4,6,[10,8,8,8,8,6],[1538],575,34⟩,
⟨4,6,[10,10,8,8,6,6],[1538],578,35⟩,
⟨4,6,[11,9,8,8,6,6],[1538],577,34⟩,
⟨4,6,[12,8,8,8,6,6],[1538],574,33⟩,
⟨4,7,[6,6,6,6,6,6],[19970],579,29⟩,
⟨4,7,[6,6,6,6,9,9],[10754],580,35⟩,
⟨4,7,[8,6,6,6,6,6],[16898],579,29⟩,
⟨4,7,[8,8,6,6,6,6],[13826],581,31⟩,
⟨4,8,[6,6,6,6,6,6],[19970],582,29⟩,
⟨3,7,[5,6,6,8,10,10,3],[1537],721,38⟩,
⟨3,7,[5,6,8,8,8,8,5],[1537],723,39⟩,
⟨3,7,[5,7,7,7,7,7,8],[1537],731,39⟩]

private def nodes50 : List GroupEntry := [
⟨3,7,[5,8,8,8,8,8,3],[1537],748,39⟩,
⟨3,7,[6,6,6,6,7,11,6],[1537],718,38⟩,
⟨3,7,[6,6,6,7,7,8,8],[1537],719,39⟩,
⟨3,7,[6,6,6,7,7,10,6],[1537],720,39⟩,
⟨3,7,[6,6,7,7,7,7,8],[1537],722,38⟩,
⟨3,7,[6,7,7,7,7,7,7],[1537],730,39⟩,
⟨3,7,[8,3,7,7,7,8,8],[1537],714,38⟩,
⟨3,7,[8,8,7,7,7,7,4],[1537],734,38⟩,
⟨3,7,[8,8,8,7,6,6,5],[1537],736,38⟩,
⟨3,7,[8,8,8,8,6,6,4],[1537],741,39⟩,
⟨3,7,[8,8,8,8,7,5,4],[1537],742,39⟩,
⟨3,7,[8,8,8,8,7,6,3],[1537],743,39⟩,
⟨3,7,[8,8,8,8,7,7,2],[1537],744,39⟩,
⟨3,7,[8,8,8,8,8,4,4],[1537],746,39⟩,
⟨3,7,[8,8,8,8,8,6,2],[1537],747,39⟩,
⟨3,7,[9,3,7,7,7,7,8],[1537],713,36⟩]

private def nodes51 : List GroupEntry := [
⟨3,7,[9,7,7,7,7,7,4],[1537],729,37⟩,
⟨3,7,[9,8,8,7,7,7,2],[1537],737,38⟩,
⟨3,7,[9,8,8,8,6,6,3],[1537],740,38⟩,
⟨3,7,[10,6,6,6,5,5,10],[1537],715,36⟩,
⟨3,7,[10,7,7,7,7,5,5],[1537],727,36⟩,
⟨3,7,[10,8,7,6,6,6,5],[1537],732,37⟩,
⟨3,7,[10,8,7,7,7,7,2],[1537],733,37⟩,
⟨3,7,[10,9,6,6,6,6,5],[1537],750,36⟩,
⟨3,7,[10,10,6,6,6,6,4],[1537],756,37⟩,
⟨3,7,[10,10,7,6,5,5,5],[1537],758,36⟩,
⟨3,7,[10,10,7,6,6,6,3],[1537],759,36⟩,
⟨3,7,[10,10,7,7,7,5,2],[1537],760,36⟩,
⟨3,7,[10,10,8,5,5,5,5],[1537],761,36⟩,
⟨3,7,[10,10,8,6,6,6,2],[1537],762,36⟩,
⟨3,7,[10,10,10,6,6,3,3],[1537],763,35⟩,
⟨3,7,[10,10,10,7,7,2,2],[1537],764,37⟩]

private def nodes52 : List GroupEntry := [
⟨3,7,[11,7,7,7,7,7,2],[1537],728,36⟩,
⟨3,7,[11,10,6,6,6,6,3],[1537],755,35⟩,
⟨3,7,[11,10,7,5,5,5,5],[1537],757,36⟩,
⟨3,7,[12,7,6,6,6,6,5],[1537],724,35⟩,
⟨3,7,[12,7,7,7,5,5,5],[1537],726,35⟩,
⟨3,7,[12,8,8,5,5,5,5],[1537],735,34⟩,
⟨3,7,[12,8,8,8,4,4,4],[1537],738,34⟩,
⟨3,7,[12,8,8,8,5,5,2],[1537],739,33⟩,
⟨3,7,[12,8,8,8,8,2,2],[1537],745,34⟩,
⟨3,7,[12,9,6,6,6,6,3],[1537],749,34⟩,
⟨3,7,[12,10,6,5,5,5,5],[1537],752,35⟩,
⟨3,7,[12,10,6,6,6,5,3],[1537],753,34⟩,
⟨3,7,[12,10,6,6,6,6,2],[1537],754,35⟩,
⟨3,7,[12,11,5,5,5,5,5],[1537],765,35⟩,
⟨3,7,[12,12,5,5,5,5,4],[1537],766,35⟩,
⟨3,7,[12,12,6,6,6,3,3],[1537],767,34⟩]

private def nodes53 : List GroupEntry := [
⟨3,7,[12,12,8,4,4,4,4],[1537],768,35⟩,
⟨3,7,[13,6,6,6,6,6,5],[1537],717,34⟩,
⟨3,7,[13,10,5,5,5,5,5],[1537],751,34⟩,
⟨3,7,[14,7,7,5,5,5,5],[1537],725,33⟩,
⟨3,7,[15,6,6,6,6,6,3],[1537],716,31⟩,
⟨3,8,[5,5,5,5,5,5,5],[21505],770,30⟩,
⟨3,8,[6,5,5,5,5,5,5],[19969],770,30⟩,
⟨3,8,[6,6,6,6,6,3,3],[19969],772,29⟩,
⟨3,8,[6,6,6,6,6,5,3],[16897],773,30⟩,
⟨3,8,[6,6,6,6,6,6,2],[16897],774,31⟩,
⟨3,8,[6,6,6,6,6,6,3],[15361],775,31⟩,
⟨3,8,[6,6,6,6,6,6,5],[12289],776,34⟩,
⟨3,8,[7,5,5,5,5,5,5],[18433],770,30⟩,
⟨3,8,[7,6,5,5,5,5,5],[16897],771,30⟩,
⟨3,8,[7,7,7,5,5,5,5],[12289],777,33⟩,
⟨3,8,[7,7,7,7,7,4,2],[12289],778,33⟩]

private def nodes54 : List GroupEntry := [
⟨3,8,[8,5,5,5,5,5,5],[16897],770,30⟩,
⟨3,8,[8,8,4,4,4,4,4],[19969],779,28⟩,
⟨3,8,[8,8,8,4,4,4,4],[13825],780,32⟩,
⟨3,8,[12,4,4,4,4,4,4],[19969],769,26⟩,
⟨3,9,[4,4,4,4,4,4,4],[179713],781,26⟩,
⟨3,9,[5,5,5,5,5,5,5],[21505],782,30⟩,
⟨3,9,[6,6,6,6,6,3,3],[19969],783,29⟩,
⟨3,9,[8,4,4,4,4,4,4],[99841],781,26⟩,
⟨3,10,[4,4,4,4,4,4,4],[179713,3792397],784,26⟩,
⟨3,11,[4,4,4,4,4,4,4],[179713,3792397],785,26⟩,
⟨3,12,[4,4,4,4,4,4,4],[179713,3792397],786,26⟩,
⟨4,7,[6,6,6,6,6,9,9],[1538],793,41⟩,
⟨4,7,[8,8,8,6,6,6,6],[1538],795,38⟩,
⟨4,7,[10,8,6,6,6,6,6],[1538],794,35⟩,
⟨4,7,[12,6,6,6,6,6,6],[1538],792,34⟩,
⟨4,8,[6,6,6,6,6,6,6],[10754],796,34⟩]

private def nodes55 : List GroupEntry := [
⟨3,8,[7,6,6,6,6,6,6,5],[1537],859,39⟩,
⟨3,8,[7,7,7,7,5,5,5,5],[1537],862,39⟩,
⟨3,8,[7,7,7,7,7,7,4,2],[1537],863,39⟩,
⟨3,8,[8,8,8,8,4,4,4,4],[1537],866,39⟩,
⟨3,8,[9,6,6,6,6,6,6,3],[1537],858,36⟩,
⟨3,8,[10,6,6,6,6,6,5,3],[1537],856,35⟩,
⟨3,8,[10,6,6,6,6,6,6,2],[1537],857,36⟩,
⟨3,8,[10,7,6,5,5,5,5,5],[1537],861,36⟩,
⟨3,8,[10,8,5,5,5,5,5,5],[1537],864,37⟩,
⟨3,8,[11,7,5,5,5,5,5,5],[1537],860,36⟩,
⟨3,8,[12,6,5,5,5,5,5,5],[1537],854,35⟩,
⟨3,8,[12,6,6,6,6,6,3,3],[1537],855,34⟩,
⟨3,8,[12,8,8,4,4,4,4,4],[1537],865,34⟩,
⟨3,8,[12,12,4,4,4,4,4,4],[1537],867,35⟩,
⟨3,8,[13,5,5,5,5,5,5,5],[1537],853,34⟩,
⟨3,9,[5,5,5,5,5,5,5,5],[13825],869,34⟩]

private def nodes56 : List GroupEntry := [
⟨3,9,[6,5,5,5,5,5,5,5],[12289],869,34⟩,
⟨3,9,[6,6,6,6,6,6,3,3],[10753],870,34⟩,
⟨3,9,[8,4,4,4,4,4,4,4],[19969],868,29⟩,
⟨3,9,[8,8,4,4,4,4,4,4],[13825],871,32⟩,
⟨3,10,[4,4,4,4,4,4,4,4],[99841],872,29⟩,
⟨3,11,[4,4,4,4,4,4,4,4],[99841],873,29⟩,
⟨3,12,[4,4,4,4,4,4,4,4],[99841],874,29⟩,
⟨4,8,[6,6,6,6,6,6,6,6],[1538],879,39⟩,
⟨3,9,[6,6,6,6,6,6,6,3,3],[1537],897,39⟩,
⟨3,9,[7,6,5,5,5,5,5,5,5],[1537],896,39⟩,
⟨3,9,[8,5,5,5,5,5,5,5,5],[1537],895,39⟩,
⟨3,9,[8,8,8,4,4,4,4,4,4],[1537],899,39⟩,
⟨3,9,[12,8,4,4,4,4,4,4,4],[1537],898,35⟩,
⟨3,10,[4,4,4,4,4,4,4,4,4],[19969],900,32⟩,
⟨3,10,[8,4,4,4,4,4,4,4,4],[13825],900,32⟩,
⟨3,11,[4,4,4,4,4,4,4,4,4],[19969],901,32⟩]

private def nodes57 : List GroupEntry := [
⟨3,12,[4,4,4,4,4,4,4,4,4],[19969],902,32⟩,
⟨3,10,[8,8,4,4,4,4,4,4,4,4],[1537],910,39⟩,
⟨3,10,[12,4,4,4,4,4,4,4,4,4],[1537],909,35⟩,
⟨3,11,[4,4,4,4,4,4,4,4,4,4],[13825],911,35⟩,
⟨3,12,[4,4,4,4,4,4,4,4,4,4],[13825],912,35⟩,
⟨3,11,[8,4,4,4,4,4,4,4,4,4,4],[1537],915,39⟩,
⟨3,12,[4,4,4,4,4,4,4,4,4,4,4],[7681],916,39⟩,
⟨3,12,[4,4,4,4,4,4,4,4,4,4,4,4],[1537],918,43⟩]

private def allNodes : List (List GroupEntry) := [nodes0,nodes1,nodes2,nodes3,nodes4,nodes5,nodes6,nodes7,nodes8,nodes9,nodes10,nodes11,nodes12,nodes13,nodes14,nodes15,nodes16,nodes17,nodes18,nodes19,nodes20,nodes21,nodes22,nodes23,nodes24,nodes25,nodes26,nodes27,nodes28,nodes29,nodes30,nodes31,nodes32,nodes33,nodes34,nodes35,nodes36,nodes37,nodes38,nodes39,nodes40,nodes41,nodes42,nodes43,nodes44,nodes45,nodes46,nodes47,nodes48,nodes49,nodes50,nodes51,nodes52,nodes53,nodes54,nodes55,nodes56,nodes57]

private def getNode (i : ℕ) : GroupEntry := ((allNodes.getD (i/16) []).getD (i%16) ⟨0,0,[],[],0,0⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify0 : ((List.range 8).all (fun j=>entryOk getNode (8*0+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify1 : ((List.range 8).all (fun j=>entryOk getNode (8*1+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify2 : ((List.range 8).all (fun j=>entryOk getNode (8*2+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify3 : ((List.range 8).all (fun j=>entryOk getNode (8*3+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify4 : ((List.range 8).all (fun j=>entryOk getNode (8*4+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify5 : ((List.range 8).all (fun j=>entryOk getNode (8*5+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify6 : ((List.range 8).all (fun j=>entryOk getNode (8*6+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify7 : ((List.range 8).all (fun j=>entryOk getNode (8*7+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify8 : ((List.range 8).all (fun j=>entryOk getNode (8*8+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify9 : ((List.range 8).all (fun j=>entryOk getNode (8*9+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify10 : ((List.range 8).all (fun j=>entryOk getNode (8*10+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify11 : ((List.range 8).all (fun j=>entryOk getNode (8*11+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify12 : ((List.range 8).all (fun j=>entryOk getNode (8*12+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify13 : ((List.range 8).all (fun j=>entryOk getNode (8*13+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify14 : ((List.range 8).all (fun j=>entryOk getNode (8*14+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify15 : ((List.range 8).all (fun j=>entryOk getNode (8*15+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify16 : ((List.range 8).all (fun j=>entryOk getNode (8*16+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify17 : ((List.range 8).all (fun j=>entryOk getNode (8*17+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify18 : ((List.range 8).all (fun j=>entryOk getNode (8*18+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify19 : ((List.range 8).all (fun j=>entryOk getNode (8*19+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify20 : ((List.range 8).all (fun j=>entryOk getNode (8*20+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify21 : ((List.range 8).all (fun j=>entryOk getNode (8*21+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify22 : ((List.range 8).all (fun j=>entryOk getNode (8*22+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify23 : ((List.range 8).all (fun j=>entryOk getNode (8*23+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify24 : ((List.range 8).all (fun j=>entryOk getNode (8*24+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify25 : ((List.range 8).all (fun j=>entryOk getNode (8*25+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify26 : ((List.range 8).all (fun j=>entryOk getNode (8*26+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify27 : ((List.range 8).all (fun j=>entryOk getNode (8*27+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify28 : ((List.range 8).all (fun j=>entryOk getNode (8*28+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify29 : ((List.range 8).all (fun j=>entryOk getNode (8*29+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify30 : ((List.range 8).all (fun j=>entryOk getNode (8*30+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify31 : ((List.range 8).all (fun j=>entryOk getNode (8*31+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify32 : ((List.range 8).all (fun j=>entryOk getNode (8*32+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify33 : ((List.range 8).all (fun j=>entryOk getNode (8*33+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify34 : ((List.range 8).all (fun j=>entryOk getNode (8*34+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify35 : ((List.range 8).all (fun j=>entryOk getNode (8*35+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify36 : ((List.range 8).all (fun j=>entryOk getNode (8*36+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify37 : ((List.range 8).all (fun j=>entryOk getNode (8*37+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify38 : ((List.range 8).all (fun j=>entryOk getNode (8*38+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify39 : ((List.range 8).all (fun j=>entryOk getNode (8*39+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify40 : ((List.range 8).all (fun j=>entryOk getNode (8*40+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify41 : ((List.range 8).all (fun j=>entryOk getNode (8*41+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify42 : ((List.range 8).all (fun j=>entryOk getNode (8*42+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify43 : ((List.range 8).all (fun j=>entryOk getNode (8*43+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify44 : ((List.range 8).all (fun j=>entryOk getNode (8*44+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify45 : ((List.range 8).all (fun j=>entryOk getNode (8*45+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify46 : ((List.range 8).all (fun j=>entryOk getNode (8*46+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify47 : ((List.range 8).all (fun j=>entryOk getNode (8*47+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify48 : ((List.range 8).all (fun j=>entryOk getNode (8*48+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify49 : ((List.range 8).all (fun j=>entryOk getNode (8*49+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify50 : ((List.range 8).all (fun j=>entryOk getNode (8*50+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify51 : ((List.range 8).all (fun j=>entryOk getNode (8*51+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify52 : ((List.range 8).all (fun j=>entryOk getNode (8*52+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify53 : ((List.range 8).all (fun j=>entryOk getNode (8*53+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify54 : ((List.range 8).all (fun j=>entryOk getNode (8*54+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify55 : ((List.range 8).all (fun j=>entryOk getNode (8*55+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify56 : ((List.range 8).all (fun j=>entryOk getNode (8*56+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify57 : ((List.range 8).all (fun j=>entryOk getNode (8*57+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify58 : ((List.range 8).all (fun j=>entryOk getNode (8*58+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify59 : ((List.range 8).all (fun j=>entryOk getNode (8*59+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify60 : ((List.range 8).all (fun j=>entryOk getNode (8*60+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify61 : ((List.range 8).all (fun j=>entryOk getNode (8*61+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify62 : ((List.range 8).all (fun j=>entryOk getNode (8*62+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify63 : ((List.range 8).all (fun j=>entryOk getNode (8*63+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify64 : ((List.range 8).all (fun j=>entryOk getNode (8*64+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify65 : ((List.range 8).all (fun j=>entryOk getNode (8*65+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify66 : ((List.range 8).all (fun j=>entryOk getNode (8*66+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify67 : ((List.range 8).all (fun j=>entryOk getNode (8*67+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify68 : ((List.range 8).all (fun j=>entryOk getNode (8*68+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify69 : ((List.range 8).all (fun j=>entryOk getNode (8*69+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify70 : ((List.range 8).all (fun j=>entryOk getNode (8*70+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify71 : ((List.range 8).all (fun j=>entryOk getNode (8*71+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify72 : ((List.range 8).all (fun j=>entryOk getNode (8*72+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify73 : ((List.range 8).all (fun j=>entryOk getNode (8*73+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify74 : ((List.range 8).all (fun j=>entryOk getNode (8*74+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify75 : ((List.range 8).all (fun j=>entryOk getNode (8*75+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify76 : ((List.range 8).all (fun j=>entryOk getNode (8*76+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify77 : ((List.range 8).all (fun j=>entryOk getNode (8*77+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify78 : ((List.range 8).all (fun j=>entryOk getNode (8*78+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify79 : ((List.range 8).all (fun j=>entryOk getNode (8*79+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify80 : ((List.range 8).all (fun j=>entryOk getNode (8*80+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify81 : ((List.range 8).all (fun j=>entryOk getNode (8*81+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify82 : ((List.range 8).all (fun j=>entryOk getNode (8*82+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify83 : ((List.range 8).all (fun j=>entryOk getNode (8*83+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify84 : ((List.range 8).all (fun j=>entryOk getNode (8*84+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify85 : ((List.range 8).all (fun j=>entryOk getNode (8*85+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify86 : ((List.range 8).all (fun j=>entryOk getNode (8*86+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify87 : ((List.range 8).all (fun j=>entryOk getNode (8*87+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify88 : ((List.range 8).all (fun j=>entryOk getNode (8*88+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify89 : ((List.range 8).all (fun j=>entryOk getNode (8*89+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify90 : ((List.range 8).all (fun j=>entryOk getNode (8*90+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify91 : ((List.range 8).all (fun j=>entryOk getNode (8*91+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify92 : ((List.range 8).all (fun j=>entryOk getNode (8*92+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify93 : ((List.range 8).all (fun j=>entryOk getNode (8*93+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify94 : ((List.range 8).all (fun j=>entryOk getNode (8*94+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify95 : ((List.range 8).all (fun j=>entryOk getNode (8*95+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify96 : ((List.range 8).all (fun j=>entryOk getNode (8*96+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify97 : ((List.range 8).all (fun j=>entryOk getNode (8*97+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify98 : ((List.range 8).all (fun j=>entryOk getNode (8*98+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify99 : ((List.range 8).all (fun j=>entryOk getNode (8*99+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify100 : ((List.range 8).all (fun j=>entryOk getNode (8*100+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify101 : ((List.range 8).all (fun j=>entryOk getNode (8*101+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify102 : ((List.range 8).all (fun j=>entryOk getNode (8*102+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify103 : ((List.range 8).all (fun j=>entryOk getNode (8*103+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify104 : ((List.range 8).all (fun j=>entryOk getNode (8*104+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify105 : ((List.range 8).all (fun j=>entryOk getNode (8*105+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify106 : ((List.range 8).all (fun j=>entryOk getNode (8*106+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify107 : ((List.range 8).all (fun j=>entryOk getNode (8*107+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify108 : ((List.range 8).all (fun j=>entryOk getNode (8*108+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify109 : ((List.range 8).all (fun j=>entryOk getNode (8*109+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify110 : ((List.range 8).all (fun j=>entryOk getNode (8*110+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify111 : ((List.range 8).all (fun j=>entryOk getNode (8*111+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify112 : ((List.range 8).all (fun j=>entryOk getNode (8*112+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify113 : ((List.range 8).all (fun j=>entryOk getNode (8*113+j)))=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verify114 : ((List.range 8).all (fun j=>entryOk getNode (8*114+j)))=true := by decide +kernel

private theorem verified (i : ℕ) (hi : i<920) : Gate (getNode i).height (getNode i).width (getNode i).order (getNode i).codes := by
  apply entry_sound getNode 920 _ i hi
  intro j hj
  apply from_block (b:=8) (blocks:=115) (by decide) _ j (by omega)
  intro k hk
  interval_cases k
  · exact verify0
  · exact verify1
  · exact verify2
  · exact verify3
  · exact verify4
  · exact verify5
  · exact verify6
  · exact verify7
  · exact verify8
  · exact verify9
  · exact verify10
  · exact verify11
  · exact verify12
  · exact verify13
  · exact verify14
  · exact verify15
  · exact verify16
  · exact verify17
  · exact verify18
  · exact verify19
  · exact verify20
  · exact verify21
  · exact verify22
  · exact verify23
  · exact verify24
  · exact verify25
  · exact verify26
  · exact verify27
  · exact verify28
  · exact verify29
  · exact verify30
  · exact verify31
  · exact verify32
  · exact verify33
  · exact verify34
  · exact verify35
  · exact verify36
  · exact verify37
  · exact verify38
  · exact verify39
  · exact verify40
  · exact verify41
  · exact verify42
  · exact verify43
  · exact verify44
  · exact verify45
  · exact verify46
  · exact verify47
  · exact verify48
  · exact verify49
  · exact verify50
  · exact verify51
  · exact verify52
  · exact verify53
  · exact verify54
  · exact verify55
  · exact verify56
  · exact verify57
  · exact verify58
  · exact verify59
  · exact verify60
  · exact verify61
  · exact verify62
  · exact verify63
  · exact verify64
  · exact verify65
  · exact verify66
  · exact verify67
  · exact verify68
  · exact verify69
  · exact verify70
  · exact verify71
  · exact verify72
  · exact verify73
  · exact verify74
  · exact verify75
  · exact verify76
  · exact verify77
  · exact verify78
  · exact verify79
  · exact verify80
  · exact verify81
  · exact verify82
  · exact verify83
  · exact verify84
  · exact verify85
  · exact verify86
  · exact verify87
  · exact verify88
  · exact verify89
  · exact verify90
  · exact verify91
  · exact verify92
  · exact verify93
  · exact verify94
  · exact verify95
  · exact verify96
  · exact verify97
  · exact verify98
  · exact verify99
  · exact verify100
  · exact verify101
  · exact verify102
  · exact verify103
  · exact verify104
  · exact verify105
  · exact verify106
  · exact verify107
  · exact verify108
  · exact verify109
  · exact verify110
  · exact verify111
  · exact verify112
  · exact verify113
  · exact verify114

theorem start183 : Starts [2,2,8,12,12,12] := gateStart (verified 674 (by decide)) (by decide) (by decide)

theorem start184 : Starts [2,2,10,10,12,12] := gateStart (verified 670 (by decide)) (by decide) (by decide)

theorem start185 : Starts [2,5,5,12,12,12] := gateStart (verified 672 (by decide)) (by decide) (by decide)

theorem start186 : Starts [2,5,7,10,12,12] := gateStart (verified 668 (by decide)) (by decide) (by decide)

theorem start187 : Starts [2,5,8,8,12,13] := gateStart (verified 688 (by decide)) (by decide) (by decide)

theorem start188 : Starts [2,5,10,10,10,11] := gateStart (verified 630 (by decide)) (by decide) (by decide)

theorem start189 : Starts [2,6,6,10,12,12] := gateStart (verified 667 (by decide)) (by decide) (by decide)

theorem start190 : Starts [2,6,8,8,12,12] := gateStart (verified 662 (by decide)) (by decide) (by decide)

theorem start191 : Starts [2,6,8,10,10,12] := gateStart (verified 653 (by decide)) (by decide) (by decide)

theorem start192 : Starts [2,6,10,10,10,10] := gateStart (verified 622 (by decide)) (by decide) (by decide)

theorem start193 : Starts [2,7,7,7,10,15] := gateStart (verified 703 (by decide)) (by decide) (by decide)

theorem start194 : Starts [2,7,7,8,12,12] := gateStart (verified 660 (by decide)) (by decide) (by decide)

theorem start195 : Starts [2,7,7,10,10,12] := gateStart (verified 651 (by decide)) (by decide) (by decide)

theorem start196 : Starts [2,7,9,10,10,10] := gateStart (verified 620 (by decide)) (by decide) (by decide)

theorem start197 : Starts [2,8,8,8,8,14] := gateStart (verified 692 (by decide)) (by decide) (by decide)

theorem start198 : Starts [2,8,8,8,9,13] := gateStart (verified 680 (by decide)) (by decide) (by decide)

theorem start199 : Starts [2,8,8,8,10,12] := gateStart (verified 646 (by decide)) (by decide) (by decide)

theorem start200 : Starts [2,8,8,8,11,11] := gateStart (verified 634 (by decide)) (by decide) (by decide)

theorem start201 : Starts [2,8,8,9,9,12] := gateStart (verified 641 (by decide)) (by decide) (by decide)

theorem start202 : Starts [2,8,8,10,10,10] := gateStart (verified 583 (by decide)) (by decide) (by decide)

theorem start203 : Starts [3,3,6,12,12,12] := gateStart (verified 673 (by decide)) (by decide) (by decide)

theorem start204 : Starts [3,3,8,10,12,12] := gateStart (verified 669 (by decide)) (by decide) (by decide)

theorem start205 : Starts [3,3,10,10,10,12] := gateStart (verified 654 (by decide)) (by decide) (by decide)

theorem start206 : Starts [3,5,6,10,12,12] := gateStart (verified 666 (by decide)) (by decide) (by decide)

theorem start207 : Starts [3,5,8,8,12,12] := gateStart (verified 584 (by decide)) (by decide) (by decide)

theorem start208 : Starts [3,5,8,10,10,12] := gateStart (verified 652 (by decide)) (by decide) (by decide)

theorem start209 : Starts [3,5,10,10,10,10] := gateStart (verified 621 (by decide)) (by decide) (by decide)

theorem start210 : Starts [3,6,6,6,10,17] := gateStart (verified 711 (by decide)) (by decide) (by decide)

theorem start211 : Starts [3,6,6,6,12,15] := gateStart (verified 705 (by decide)) (by decide) (by decide)

theorem start212 : Starts [3,6,6,8,10,15] := gateStart (verified 704 (by decide)) (by decide) (by decide)

theorem start213 : Starts [3,6,6,9,12,12] := gateStart (verified 664 (by decide)) (by decide) (by decide)

theorem start214 : Starts [3,6,6,10,10,13] := gateStart (verified 684 (by decide)) (by decide) (by decide)

theorem start215 : Starts [3,6,6,10,11,12] := gateStart (verified 657 (by decide)) (by decide) (by decide)

theorem start216 : Starts [3,6,7,10,10,12] := gateStart (verified 650 (by decide)) (by decide) (by decide)

theorem start217 : Starts [3,6,8,8,8,15] := gateStart (verified 700 (by decide)) (by decide) (by decide)

theorem start218 : Starts [3,6,8,9,11,11] := gateStart (verified 635 (by decide)) (by decide) (by decide)

theorem start219 : Starts [3,6,8,10,10,11] := gateStart (verified 629 (by decide)) (by decide) (by decide)

theorem start220 : Starts [3,6,9,10,10,10] := gateStart (verified 619 (by decide)) (by decide) (by decide)

theorem start221 : Starts [3,7,8,10,10,10] := gateStart (verified 585 (by decide)) (by decide) (by decide)

theorem start222 : Starts [3,8,8,8,8,13] := gateStart (verified 678 (by decide)) (by decide) (by decide)

theorem start223 : Starts [3,8,8,8,9,12] := gateStart (verified 639 (by decide)) (by decide) (by decide)

theorem start224 : Starts [3,9,9,9,9,9] := gateStart (verified 609 (by decide)) (by decide) (by decide)

theorem start225 : Starts [4,4,4,12,12,12] := gateStart (verified 671 (by decide)) (by decide) (by decide)

theorem start226 : Starts [4,4,8,8,12,12] := gateStart (verified 661 (by decide)) (by decide) (by decide)

theorem start227 : Starts [4,5,5,10,12,12] := gateStart (verified 665 (by decide)) (by decide) (by decide)

theorem start228 : Starts [4,6,6,10,10,12] := gateStart (verified 649 (by decide)) (by decide) (by decide)

theorem start229 : Starts [4,6,8,8,11,11] := gateStart (verified 633 (by decide)) (by decide) (by decide)

theorem start230 : Starts [4,6,8,10,10,10] := gateStart (verified 618 (by decide)) (by decide) (by decide)

theorem start231 : Starts [4,7,7,7,7,16] := gateStart (verified 707 (by decide)) (by decide) (by decide)

theorem start232 : Starts [4,7,7,10,10,10] := gateStart (verified 617 (by decide)) (by decide) (by decide)

theorem start233 : Starts [4,7,8,8,8,13] := gateStart (verified 677 (by decide)) (by decide) (by decide)

theorem start234 : Starts [4,7,8,8,9,12] := gateStart (verified 638 (by decide)) (by decide) (by decide)

theorem start235 : Starts [4,8,8,8,8,12] := gateStart (verified 603 (by decide)) (by decide) (by decide)

theorem start236 : Starts [4,8,8,8,9,11] := gateStart (verified 604 (by decide)) (by decide) (by decide)

theorem start237 : Starts [5,5,5,5,12,16] := gateStart (verified 709 (by decide)) (by decide) (by decide)

theorem start238 : Starts [5,5,5,5,14,14] := gateStart (verified 696 (by decide)) (by decide) (by decide)

theorem start239 : Starts [5,5,5,7,12,14] := gateStart (verified 695 (by decide)) (by decide) (by decide)

theorem start240 : Starts [5,5,5,8,12,13] := gateStart (verified 687 (by decide)) (by decide) (by decide)

theorem start241 : Starts [5,5,5,9,12,12] := gateStart (verified 663 (by decide)) (by decide) (by decide)

theorem start242 : Starts [5,5,5,10,10,13] := gateStart (verified 683 (by decide)) (by decide) (by decide)

theorem start243 : Starts [5,5,5,10,11,12] := gateStart (verified 656 (by decide)) (by decide) (by decide)

theorem start244 : Starts [5,5,5,11,11,11] := gateStart (verified 636 (by decide)) (by decide) (by decide)

theorem start245 : Starts [5,5,6,8,12,12] := gateStart (verified 586 (by decide)) (by decide) (by decide)

theorem start246 : Starts [5,5,6,10,10,12] := gateStart (verified 648 (by decide)) (by decide) (by decide)

theorem start247 : Starts [5,5,7,7,10,14] := gateStart (verified 694 (by decide)) (by decide) (by decide)

theorem start248 : Starts [5,5,7,7,12,12] := gateStart (verified 659 (by decide)) (by decide) (by decide)

theorem start249 : Starts [5,5,7,10,10,11] := gateStart (verified 628 (by decide)) (by decide) (by decide)

theorem start250 : Starts [5,5,8,8,8,14] := gateStart (verified 691 (by decide)) (by decide) (by decide)

theorem start251 : Starts [5,5,8,8,10,12] := gateStart (verified 645 (by decide)) (by decide) (by decide)

theorem start252 : Starts [5,5,8,10,10,10] := gateStart (verified 587 (by decide)) (by decide) (by decide)

theorem start253 : Starts [5,6,6,6,10,15] := gateStart (verified 702 (by decide)) (by decide) (by decide)

theorem start254 : Starts [5,6,6,6,12,13] := gateStart (verified 686 (by decide)) (by decide) (by decide)

theorem start255 : Starts [5,6,6,7,12,12] := gateStart (verified 658 (by decide)) (by decide) (by decide)

theorem start256 : Starts [5,6,6,8,8,15] := gateStart (verified 699 (by decide)) (by decide) (by decide)

theorem start257 : Starts [5,6,6,8,10,13] := gateStart (verified 682 (by decide)) (by decide) (by decide)

theorem start258 : Starts [5,6,6,9,10,12] := gateStart (verified 647 (by decide)) (by decide) (by decide)

theorem start259 : Starts [5,6,6,10,10,11] := gateStart (verified 627 (by decide)) (by decide) (by decide)

theorem start260 : Starts [5,6,7,8,10,12] := gateStart (verified 644 (by decide)) (by decide) (by decide)

theorem start261 : Starts [5,6,7,10,10,10] := gateStart (verified 588 (by decide)) (by decide) (by decide)

theorem start262 : Starts [5,6,8,8,8,13] := gateStart (verified 676 (by decide)) (by decide) (by decide)

theorem start263 : Starts [5,6,8,9,10,10] := gateStart (verified 616 (by decide)) (by decide) (by decide)

theorem start264 : Starts [5,7,7,7,7,15] := gateStart (verified 697 (by decide)) (by decide) (by decide)

theorem start265 : Starts [5,7,7,7,8,14] := gateStart (verified 689 (by decide)) (by decide) (by decide)

theorem start266 : Starts [5,7,7,7,10,12] := gateStart (verified 642 (by decide)) (by decide) (by decide)

theorem start267 : Starts [5,7,7,7,11,11] := gateStart (verified 631 (by decide)) (by decide) (by decide)

theorem start268 : Starts [5,7,7,9,10,10] := gateStart (verified 615 (by decide)) (by decide) (by decide)

theorem start269 : Starts [5,7,8,8,8,12] := gateStart (verified 602 (by decide)) (by decide) (by decide)

theorem start270 : Starts [5,7,8,8,10,10] := gateStart (verified 610 (by decide)) (by decide) (by decide)

theorem start271 : Starts [5,8,8,8,8,11] := gateStart (verified 624 (by decide)) (by decide) (by decide)

theorem start272 : Starts [6,6,6,6,6,18] := gateStart (verified 712 (by decide)) (by decide) (by decide)

theorem start273 : Starts [6,6,6,6,7,17] := gateStart (verified 710 (by decide)) (by decide) (by decide)

theorem start274 : Starts [6,6,6,6,8,16] := gateStart (verified 708 (by decide)) (by decide) (by decide)

theorem start275 : Starts [6,6,6,6,9,15] := gateStart (verified 701 (by decide)) (by decide) (by decide)

theorem start276 : Starts [6,6,6,6,10,14] := gateStart (verified 693 (by decide)) (by decide) (by decide)

theorem start277 : Starts [6,6,6,6,11,13] := gateStart (verified 685 (by decide)) (by decide) (by decide)

theorem start278 : Starts [6,6,6,6,12,12] := gateStart (verified 589 (by decide)) (by decide) (by decide)

theorem start279 : Starts [6,6,6,7,7,16] := gateStart (verified 706 (by decide)) (by decide) (by decide)

theorem start280 : Starts [6,6,6,7,8,15] := gateStart (verified 698 (by decide)) (by decide) (by decide)

theorem start281 : Starts [6,6,6,7,10,13] := gateStart (verified 681 (by decide)) (by decide) (by decide)

theorem start282 : Starts [6,6,6,7,11,12] := gateStart (verified 655 (by decide)) (by decide) (by decide)

theorem start283 : Starts [6,6,6,8,8,14] := gateStart (verified 690 (by decide)) (by decide) (by decide)

theorem start284 : Starts [6,6,6,8,9,13] := gateStart (verified 679 (by decide)) (by decide) (by decide)

theorem start285 : Starts [6,6,6,8,10,12] := gateStart (verified 643 (by decide)) (by decide) (by decide)

theorem start286 : Starts [6,6,6,8,11,11] := gateStart (verified 632 (by decide)) (by decide) (by decide)

theorem start287 : Starts [6,6,6,9,9,12] := gateStart (verified 640 (by decide)) (by decide) (by decide)

theorem start288 : Starts [6,6,6,9,10,11] := gateStart (verified 626 (by decide)) (by decide) (by decide)

theorem start289 : Starts [6,6,6,10,10,10] := gateStart (verified 590 (by decide)) (by decide) (by decide)

theorem start290 : Starts [6,6,7,7,8,14] := gateStart (verified 591 (by decide)) (by decide) (by decide)

theorem start291 : Starts [6,6,7,7,10,12] := gateStart (verified 592 (by decide)) (by decide) (by decide)

theorem start292 : Starts [6,6,7,8,8,13] := gateStart (verified 593 (by decide)) (by decide) (by decide)

theorem start293 : Starts [6,6,7,8,10,11] := gateStart (verified 600 (by decide)) (by decide) (by decide)

theorem start294 : Starts [6,6,7,9,10,10] := gateStart (verified 594 (by decide)) (by decide) (by decide)

theorem start295 : Starts [6,6,8,8,8,12] := gateStart (verified 791 (by decide)) (by decide) (by decide)

theorem start296 : Starts [6,6,8,8,9,11] := gateStart (verified 790 (by decide)) (by decide) (by decide)

theorem start297 : Starts [6,6,8,8,10,10] := gateStart (verified 789 (by decide)) (by decide) (by decide)

theorem start298 : Starts [6,6,8,9,9,10] := gateStart (verified 613 (by decide)) (by decide) (by decide)

theorem start299 : Starts [6,6,9,9,9,9] := gateStart (verified 595 (by decide)) (by decide) (by decide)

theorem start300 : Starts [6,7,7,7,7,14] := gateStart (verified 596 (by decide)) (by decide) (by decide)

theorem start301 : Starts [6,7,7,7,8,13] := gateStart (verified 597 (by decide)) (by decide) (by decide)

theorem start302 : Starts [6,7,7,8,8,12] := gateStart (verified 598 (by decide)) (by decide) (by decide)

theorem start303 : Starts [6,7,7,8,10,10] := gateStart (verified 599 (by decide)) (by decide) (by decide)

theorem start304 : Starts [6,7,8,8,8,11] := gateStart (verified 601 (by decide)) (by decide) (by decide)

theorem start305 : Starts [6,8,8,8,8,10] := gateStart (verified 788 (by decide)) (by decide) (by decide)

theorem start306 : Starts [6,8,8,8,9,9] := gateStart (verified 605 (by decide)) (by decide) (by decide)

theorem start307 : Starts [7,7,7,7,7,13] := gateStart (verified 675 (by decide)) (by decide) (by decide)

theorem start308 : Starts [7,7,7,7,8,12] := gateStart (verified 637 (by decide)) (by decide) (by decide)

theorem start309 : Starts [7,7,7,7,9,11] := gateStart (verified 625 (by decide)) (by decide) (by decide)

theorem start310 : Starts [7,7,7,7,10,10] := gateStart (verified 614 (by decide)) (by decide) (by decide)

theorem start311 : Starts [7,7,7,8,8,11] := gateStart (verified 623 (by decide)) (by decide) (by decide)

theorem start312 : Starts [7,7,7,8,9,10] := gateStart (verified 612 (by decide)) (by decide) (by decide)

theorem start313 : Starts [7,7,7,9,9,9] := gateStart (verified 608 (by decide)) (by decide) (by decide)

theorem start314 : Starts [7,7,8,8,8,10] := gateStart (verified 611 (by decide)) (by decide) (by decide)

theorem start315 : Starts [7,7,8,8,9,9] := gateStart (verified 607 (by decide)) (by decide) (by decide)

theorem start316 : Starts [7,8,8,8,8,9] := gateStart (verified 606 (by decide)) (by decide) (by decide)

theorem start317 : Starts [8,8,8,8,8,8] := gateStart (verified 787 (by decide)) (by decide) (by decide)

theorem start318 : Starts [2,2,7,7,10,10,10] := gateStart (verified 831 (by decide)) (by decide) (by decide)

theorem start319 : Starts [2,2,8,8,8,8,12] := gateStart (verified 840 (by decide)) (by decide) (by decide)

theorem start320 : Starts [2,5,5,8,8,8,12] := gateStart (verified 839 (by decide)) (by decide) (by decide)

theorem start321 : Starts [2,5,7,7,7,10,10] := gateStart (verified 827 (by decide)) (by decide) (by decide)

theorem start322 : Starts [2,6,6,6,6,10,12] := gateStart (verified 844 (by decide)) (by decide) (by decide)

theorem start323 : Starts [2,6,6,6,8,10,10] := gateStart (verified 829 (by decide)) (by decide) (by decide)

theorem start324 : Starts [2,6,8,8,8,8,8] := gateStart (verified 814 (by decide)) (by decide) (by decide)

theorem start325 : Starts [2,7,7,7,7,7,11] := gateStart (verified 832 (by decide)) (by decide) (by decide)

theorem start326 : Starts [2,7,7,7,7,8,10] := gateStart (verified 822 (by decide)) (by decide) (by decide)

theorem start327 : Starts [2,7,7,7,8,8,9] := gateStart (verified 817 (by decide)) (by decide) (by decide)

theorem start328 : Starts [2,7,7,8,8,8,8] := gateStart (verified 812 (by decide)) (by decide) (by decide)

theorem start329 : Starts [3,3,6,6,6,12,12] := gateStart (verified 847 (by decide)) (by decide) (by decide)

theorem start330 : Starts [3,3,6,6,10,10,10] := gateStart (verified 830 (by decide)) (by decide) (by decide)

theorem start331 : Starts [3,5,6,6,6,10,12] := gateStart (verified 843 (by decide)) (by decide) (by decide)

theorem start332 : Starts [3,5,6,6,8,10,10] := gateStart (verified 797 (by decide)) (by decide) (by decide)

theorem start333 : Starts [3,5,8,8,8,8,8] := gateStart (verified 800 (by decide)) (by decide) (by decide)

theorem start334 : Starts [3,6,6,6,6,6,15] := gateStart (verified 852 (by decide)) (by decide) (by decide)

theorem start335 : Starts [3,6,6,6,6,9,12] := gateStart (verified 841 (by decide)) (by decide) (by decide)

theorem start336 : Starts [3,6,6,6,6,10,11] := gateStart (verified 833 (by decide)) (by decide) (by decide)

theorem start337 : Starts [3,6,6,6,7,10,10] := gateStart (verified 826 (by decide)) (by decide) (by decide)

theorem start338 : Starts [3,6,6,8,8,8,9] := gateStart (verified 818 (by decide)) (by decide) (by decide)

theorem start339 : Starts [3,6,7,8,8,8,8] := gateStart (verified 811 (by decide)) (by decide) (by decide)

theorem start340 : Starts [3,7,7,7,7,8,9] := gateStart (verified 815 (by decide)) (by decide) (by decide)

theorem start341 : Starts [3,7,7,7,8,8,8] := gateStart (verified 806 (by decide)) (by decide) (by decide)

theorem start342 : Starts [4,4,4,4,8,12,12] := gateStart (verified 848 (by decide)) (by decide) (by decide)

theorem start343 : Starts [4,4,4,8,8,8,12] := gateStart (verified 838 (by decide)) (by decide) (by decide)

theorem start344 : Starts [4,4,8,8,8,8,8] := gateStart (verified 813 (by decide)) (by decide) (by decide)

theorem start345 : Starts [4,5,5,5,5,12,12] := gateStart (verified 846 (by decide)) (by decide) (by decide)

theorem start346 : Starts [4,5,7,8,8,8,8] := gateStart (verified 810 (by decide)) (by decide) (by decide)

theorem start347 : Starts [4,6,6,6,6,10,10] := gateStart (verified 824 (by decide)) (by decide) (by decide)

theorem start348 : Starts [4,6,6,8,8,8,8] := gateStart (verified 809 (by decide)) (by decide) (by decide)

theorem start349 : Starts [4,7,7,7,7,7,9] := gateStart (verified 816 (by decide)) (by decide) (by decide)

theorem start350 : Starts [4,7,7,7,7,8,8] := gateStart (verified 807 (by decide)) (by decide) (by decide)

theorem start351 : Starts [5,5,5,5,5,10,13] := gateStart (verified 850 (by decide)) (by decide) (by decide)

theorem start352 : Starts [5,5,5,5,5,11,12] := gateStart (verified 845 (by decide)) (by decide) (by decide)

theorem start353 : Starts [5,5,5,5,6,10,12] := gateStart (verified 842 (by decide)) (by decide) (by decide)

theorem start354 : Starts [5,5,5,5,7,7,14] := gateStart (verified 851 (by decide)) (by decide) (by decide)

theorem start355 : Starts [5,5,5,5,7,10,11] := gateStart (verified 834 (by decide)) (by decide) (by decide)

theorem start356 : Starts [5,5,5,5,8,8,12] := gateStart (verified 837 (by decide)) (by decide) (by decide)

theorem start357 : Starts [5,5,5,5,8,10,10] := gateStart (verified 828 (by decide)) (by decide) (by decide)

theorem start358 : Starts [5,5,5,6,7,10,10] := gateStart (verified 825 (by decide)) (by decide) (by decide)

theorem start359 : Starts [5,5,5,7,7,7,12] := gateStart (verified 836 (by decide)) (by decide) (by decide)

theorem start360 : Starts [5,5,6,6,6,10,10] := gateStart (verified 819 (by decide)) (by decide) (by decide)

theorem start361 : Starts [5,5,6,8,8,8,8] := gateStart (verified 798 (by decide)) (by decide) (by decide)

theorem start362 : Starts [5,5,7,7,7,7,10] := gateStart (verified 820 (by decide)) (by decide) (by decide)

theorem start363 : Starts [5,6,6,6,6,6,13] := gateStart (verified 849 (by decide)) (by decide) (by decide)

theorem start364 : Starts [5,6,6,6,6,7,12] := gateStart (verified 835 (by decide)) (by decide) (by decide)

theorem start365 : Starts [5,6,6,6,6,9,10] := gateStart (verified 823 (by decide)) (by decide) (by decide)

theorem start366 : Starts [5,6,6,6,7,8,10] := gateStart (verified 821 (by decide)) (by decide) (by decide)

theorem start367 : Starts [5,6,6,7,8,8,8] := gateStart (verified 808 (by decide)) (by decide) (by decide)

theorem start368 : Starts [5,7,7,7,7,7,8] := gateStart (verified 799 (by decide)) (by decide) (by decide)

theorem start369 : Starts [6,6,6,6,6,6,12] := gateStart (verified 878 (by decide)) (by decide) (by decide)

theorem start370 : Starts [6,6,6,6,6,7,11] := gateStart (verified 801 (by decide)) (by decide) (by decide)

theorem start371 : Starts [6,6,6,6,6,8,10] := gateStart (verified 877 (by decide)) (by decide) (by decide)

theorem start372 : Starts [6,6,6,6,6,9,9] := gateStart (verified 875 (by decide)) (by decide) (by decide)

theorem start373 : Starts [6,6,6,6,7,7,10] := gateStart (verified 803 (by decide)) (by decide) (by decide)

theorem start374 : Starts [6,6,6,6,8,8,8] := gateStart (verified 876 (by decide)) (by decide) (by decide)

theorem start375 : Starts [6,6,6,7,7,8,8] := gateStart (verified 802 (by decide)) (by decide) (by decide)

theorem start376 : Starts [6,6,7,7,7,7,8] := gateStart (verified 804 (by decide)) (by decide) (by decide)

theorem start377 : Starts [6,7,7,7,7,7,7] := gateStart (verified 805 (by decide)) (by decide) (by decide)

theorem start378 : Starts [2,4,7,7,7,7,7,7] := gateStart (verified 882 (by decide)) (by decide) (by decide)

theorem start379 : Starts [2,6,6,6,6,6,6,10] := gateStart (verified 886 (by decide)) (by decide) (by decide)

theorem start380 : Starts [3,3,6,6,6,6,6,12] := gateStart (verified 891 (by decide)) (by decide) (by decide)

theorem start381 : Starts [3,5,6,6,6,6,6,10] := gateStart (verified 885 (by decide)) (by decide) (by decide)

theorem start382 : Starts [3,6,6,6,6,6,6,9] := gateStart (verified 884 (by decide)) (by decide) (by decide)

theorem start383 : Starts [4,4,4,4,4,4,12,12] := gateStart (verified 893 (by decide)) (by decide) (by decide)

theorem start384 : Starts [4,4,4,4,4,8,8,12] := gateStart (verified 892 (by decide)) (by decide) (by decide)

theorem start385 : Starts [4,4,4,4,8,8,8,8] := gateStart (verified 883 (by decide)) (by decide) (by decide)

theorem start386 : Starts [5,5,5,5,5,5,5,13] := gateStart (verified 894 (by decide)) (by decide) (by decide)

theorem start387 : Starts [5,5,5,5,5,5,6,12] := gateStart (verified 890 (by decide)) (by decide) (by decide)

theorem start388 : Starts [5,5,5,5,5,5,7,11] := gateStart (verified 889 (by decide)) (by decide) (by decide)

theorem start389 : Starts [5,5,5,5,5,5,8,10] := gateStart (verified 888 (by decide)) (by decide) (by decide)

theorem start390 : Starts [5,5,5,5,5,6,7,10] := gateStart (verified 887 (by decide)) (by decide) (by decide)

theorem start391 : Starts [5,5,5,5,7,7,7,7] := gateStart (verified 881 (by decide)) (by decide) (by decide)

theorem start392 : Starts [5,6,6,6,6,6,6,7] := gateStart (verified 880 (by decide)) (by decide) (by decide)

theorem start393 : Starts [6,6,6,6,6,6,6,6] := gateStart (verified 903 (by decide)) (by decide) (by decide)

theorem start394 : Starts [3,3,6,6,6,6,6,6,6] := gateStart (verified 904 (by decide)) (by decide) (by decide)

theorem start395 : Starts [4,4,4,4,4,4,4,8,12] := gateStart (verified 908 (by decide)) (by decide) (by decide)

theorem start396 : Starts [4,4,4,4,4,4,8,8,8] := gateStart (verified 907 (by decide)) (by decide) (by decide)

theorem start397 : Starts [5,5,5,5,5,5,5,5,8] := gateStart (verified 906 (by decide)) (by decide) (by decide)

theorem start398 : Starts [5,5,5,5,5,5,5,6,7] := gateStart (verified 905 (by decide)) (by decide) (by decide)

theorem start399 : Starts [4,4,4,4,4,4,4,4,4,12] := gateStart (verified 914 (by decide)) (by decide) (by decide)

theorem start400 : Starts [4,4,4,4,4,4,4,4,8,8] := gateStart (verified 913 (by decide)) (by decide) (by decide)

theorem start401 : Starts [4,4,4,4,4,4,4,4,4,4,8] := gateStart (verified 917 (by decide)) (by decide) (by decide)

theorem start402 : Starts [4,4,4,4,4,4,4,4,4,4,4,4] := gateStart (verified 919 (by decide)) (by decide) (by decide)
end ToroidalSide48Histogram


namespace ToroidalSide48Histogram


def col6_2 : List (List ℕ) := [[2,2,8,12,12,12],[2,2,10,10,12,12],[2,5,5,12,12,12],[2,5,7,10,12,12],[2,5,8,8,12,13],[2,5,10,10,10,11],[2,6,6,10,12,12],[2,6,8,8,12,12],[2,6,8,10,10,12],[2,6,10,10,10,10],[2,7,7,7,10,15],[2,7,7,8,12,12],[2,7,7,10,10,12],[2,7,9,10,10,10],[2,8,8,8,8,14],[2,8,8,8,9,13],[2,8,8,8,10,12],[2,8,8,8,11,11],[2,8,8,9,9,12],[2,8,8,10,10,10]]

theorem start6_2 {c : List ℕ} (mem : c∈col6_2) : Starts c := by
  simp only [col6_2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start183
  · exact start184
  · exact start185
  · exact start186
  · exact start187
  · exact start188
  · exact start189
  · exact start190
  · exact start191
  · exact start192
  · exact start193
  · exact start194
  · exact start195
  · exact start196
  · exact start197
  · exact start198
  · exact start199
  · exact start200
  · exact start201
  · exact start202


def col6_3 : List (List ℕ) := [[3,3,6,12,12,12],[3,3,8,10,12,12],[3,3,10,10,10,12],[3,5,6,10,12,12],[3,5,8,8,12,12],[3,5,8,10,10,12],[3,5,10,10,10,10],[3,6,6,6,10,17],[3,6,6,6,12,15],[3,6,6,8,10,15],[3,6,6,9,12,12],[3,6,6,10,10,13],[3,6,6,10,11,12],[3,6,7,10,10,12],[3,6,8,8,8,15],[3,6,8,9,11,11],[3,6,8,10,10,11],[3,6,9,10,10,10],[3,7,8,10,10,10],[3,8,8,8,8,13],[3,8,8,8,9,12],[3,9,9,9,9,9]]

theorem start6_3 {c : List ℕ} (mem : c∈col6_3) : Starts c := by
  simp only [col6_3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start203
  · exact start204
  · exact start205
  · exact start206
  · exact start207
  · exact start208
  · exact start209
  · exact start210
  · exact start211
  · exact start212
  · exact start213
  · exact start214
  · exact start215
  · exact start216
  · exact start217
  · exact start218
  · exact start219
  · exact start220
  · exact start221
  · exact start222
  · exact start223
  · exact start224


def col6_4 : List (List ℕ) := [[4,4,4,12,12,12],[4,4,8,8,12,12],[4,5,5,10,12,12],[4,6,6,10,10,12],[4,6,8,8,11,11],[4,6,8,10,10,10],[4,7,7,7,7,16],[4,7,7,10,10,10],[4,7,8,8,8,13],[4,7,8,8,9,12],[4,8,8,8,8,12],[4,8,8,8,9,11]]

theorem start6_4 {c : List ℕ} (mem : c∈col6_4) : Starts c := by
  simp only [col6_4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start225
  · exact start226
  · exact start227
  · exact start228
  · exact start229
  · exact start230
  · exact start231
  · exact start232
  · exact start233
  · exact start234
  · exact start235
  · exact start236


def col6_5 : List (List ℕ) := [[5,5,5,5,12,16],[5,5,5,5,14,14],[5,5,5,7,12,14],[5,5,5,8,12,13],[5,5,5,9,12,12],[5,5,5,10,10,13],[5,5,5,10,11,12],[5,5,5,11,11,11],[5,5,6,8,12,12],[5,5,6,10,10,12],[5,5,7,7,10,14],[5,5,7,7,12,12],[5,5,7,10,10,11],[5,5,8,8,8,14],[5,5,8,8,10,12],[5,5,8,10,10,10],[5,6,6,6,10,15],[5,6,6,6,12,13],[5,6,6,7,12,12],[5,6,6,8,8,15],[5,6,6,8,10,13],[5,6,6,9,10,12],[5,6,6,10,10,11],[5,6,7,8,10,12],[5,6,7,10,10,10],[5,6,8,8,8,13],[5,6,8,9,10,10],[5,7,7,7,7,15],[5,7,7,7,8,14],[5,7,7,7,10,12],[5,7,7,7,11,11],[5,7,7,9,10,10],[5,7,8,8,8,12],[5,7,8,8,10,10],[5,8,8,8,8,11]]

theorem start6_5 {c : List ℕ} (mem : c∈col6_5) : Starts c := by
  simp only [col6_5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start237
  · exact start238
  · exact start239
  · exact start240
  · exact start241
  · exact start242
  · exact start243
  · exact start244
  · exact start245
  · exact start246
  · exact start247
  · exact start248
  · exact start249
  · exact start250
  · exact start251
  · exact start252
  · exact start253
  · exact start254
  · exact start255
  · exact start256
  · exact start257
  · exact start258
  · exact start259
  · exact start260
  · exact start261
  · exact start262
  · exact start263
  · exact start264
  · exact start265
  · exact start266
  · exact start267
  · exact start268
  · exact start269
  · exact start270
  · exact start271


def col6_6 : List (List ℕ) := [[6,6,6,6,6,18],[6,6,6,6,7,17],[6,6,6,6,8,16],[6,6,6,6,9,15],[6,6,6,6,10,14],[6,6,6,6,11,13],[6,6,6,6,12,12],[6,6,6,7,7,16],[6,6,6,7,8,15],[6,6,6,7,10,13],[6,6,6,7,11,12],[6,6,6,8,8,14],[6,6,6,8,9,13],[6,6,6,8,10,12],[6,6,6,8,11,11],[6,6,6,9,9,12],[6,6,6,9,10,11],[6,6,6,10,10,10],[6,6,7,7,8,14],[6,6,7,7,10,12],[6,6,7,8,8,13],[6,6,7,8,10,11],[6,6,7,9,10,10],[6,6,8,8,8,12],[6,6,8,8,9,11],[6,6,8,8,10,10],[6,6,8,9,9,10],[6,6,9,9,9,9],[6,7,7,7,7,14],[6,7,7,7,8,13],[6,7,7,8,8,12],[6,7,7,8,10,10],[6,7,8,8,8,11],[6,8,8,8,8,10],[6,8,8,8,9,9]]

theorem start6_6 {c : List ℕ} (mem : c∈col6_6) : Starts c := by
  simp only [col6_6,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start272
  · exact start273
  · exact start274
  · exact start275
  · exact start276
  · exact start277
  · exact start278
  · exact start279
  · exact start280
  · exact start281
  · exact start282
  · exact start283
  · exact start284
  · exact start285
  · exact start286
  · exact start287
  · exact start288
  · exact start289
  · exact start290
  · exact start291
  · exact start292
  · exact start293
  · exact start294
  · exact start295
  · exact start296
  · exact start297
  · exact start298
  · exact start299
  · exact start300
  · exact start301
  · exact start302
  · exact start303
  · exact start304
  · exact start305
  · exact start306


def col6_7 : List (List ℕ) := [[7,7,7,7,7,13],[7,7,7,7,8,12],[7,7,7,7,9,11],[7,7,7,7,10,10],[7,7,7,8,8,11],[7,7,7,8,9,10],[7,7,7,9,9,9],[7,7,8,8,8,10],[7,7,8,8,9,9],[7,8,8,8,8,9]]

theorem start6_7 {c : List ℕ} (mem : c∈col6_7) : Starts c := by
  simp only [col6_7,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start307
  · exact start308
  · exact start309
  · exact start310
  · exact start311
  · exact start312
  · exact start313
  · exact start314
  · exact start315
  · exact start316


def col6_8 : List (List ℕ) := [[8,8,8,8,8,8]]

theorem start6_8 {c : List ℕ} (mem : c∈col6_8) : Starts c := by
  simp only [col6_8,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact start317

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram


def col7_2 : List (List ℕ) := [[2,2,7,7,10,10,10],[2,2,8,8,8,8,12],[2,5,5,8,8,8,12],[2,5,7,7,7,10,10],[2,6,6,6,6,10,12],[2,6,6,6,8,10,10],[2,6,8,8,8,8,8],[2,7,7,7,7,7,11],[2,7,7,7,7,8,10],[2,7,7,7,8,8,9],[2,7,7,8,8,8,8]]

theorem start7_2 {c : List ℕ} (mem : c∈col7_2) : Starts c := by
  simp only [col7_2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start318
  · exact start319
  · exact start320
  · exact start321
  · exact start322
  · exact start323
  · exact start324
  · exact start325
  · exact start326
  · exact start327
  · exact start328


def col7_3 : List (List ℕ) := [[3,3,6,6,6,12,12],[3,3,6,6,10,10,10],[3,5,6,6,6,10,12],[3,5,6,6,8,10,10],[3,5,8,8,8,8,8],[3,6,6,6,6,6,15],[3,6,6,6,6,9,12],[3,6,6,6,6,10,11],[3,6,6,6,7,10,10],[3,6,6,8,8,8,9],[3,6,7,8,8,8,8],[3,7,7,7,7,8,9],[3,7,7,7,8,8,8]]

theorem start7_3 {c : List ℕ} (mem : c∈col7_3) : Starts c := by
  simp only [col7_3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start329
  · exact start330
  · exact start331
  · exact start332
  · exact start333
  · exact start334
  · exact start335
  · exact start336
  · exact start337
  · exact start338
  · exact start339
  · exact start340
  · exact start341


def col7_4 : List (List ℕ) := [[4,4,4,4,8,12,12],[4,4,4,8,8,8,12],[4,4,8,8,8,8,8],[4,5,5,5,5,12,12],[4,5,7,8,8,8,8],[4,6,6,6,6,10,10],[4,6,6,8,8,8,8],[4,7,7,7,7,7,9],[4,7,7,7,7,8,8]]

theorem start7_4 {c : List ℕ} (mem : c∈col7_4) : Starts c := by
  simp only [col7_4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start342
  · exact start343
  · exact start344
  · exact start345
  · exact start346
  · exact start347
  · exact start348
  · exact start349
  · exact start350


def col7_5 : List (List ℕ) := [[5,5,5,5,5,10,13],[5,5,5,5,5,11,12],[5,5,5,5,6,10,12],[5,5,5,5,7,7,14],[5,5,5,5,7,10,11],[5,5,5,5,8,8,12],[5,5,5,5,8,10,10],[5,5,5,6,7,10,10],[5,5,5,7,7,7,12],[5,5,6,6,6,10,10],[5,5,6,8,8,8,8],[5,5,7,7,7,7,10],[5,6,6,6,6,6,13],[5,6,6,6,6,7,12],[5,6,6,6,6,9,10],[5,6,6,6,7,8,10],[5,6,6,7,8,8,8],[5,7,7,7,7,7,8]]

theorem start7_5 {c : List ℕ} (mem : c∈col7_5) : Starts c := by
  simp only [col7_5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start351
  · exact start352
  · exact start353
  · exact start354
  · exact start355
  · exact start356
  · exact start357
  · exact start358
  · exact start359
  · exact start360
  · exact start361
  · exact start362
  · exact start363
  · exact start364
  · exact start365
  · exact start366
  · exact start367
  · exact start368


def col7_6 : List (List ℕ) := [[6,6,6,6,6,6,12],[6,6,6,6,6,7,11],[6,6,6,6,6,8,10],[6,6,6,6,6,9,9],[6,6,6,6,7,7,10],[6,6,6,6,8,8,8],[6,6,6,7,7,8,8],[6,6,7,7,7,7,8],[6,7,7,7,7,7,7]]

theorem start7_6 {c : List ℕ} (mem : c∈col7_6) : Starts c := by
  simp only [col7_6,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start369
  · exact start370
  · exact start371
  · exact start372
  · exact start373
  · exact start374
  · exact start375
  · exact start376
  · exact start377

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram


def col8_2 : List (List ℕ) := [[2,4,7,7,7,7,7,7],[2,6,6,6,6,6,6,10]]

theorem start8_2 {c : List ℕ} (mem : c∈col8_2) : Starts c := by
  simp only [col8_2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact start378
  · exact start379


def col8_3 : List (List ℕ) := [[3,3,6,6,6,6,6,12],[3,5,6,6,6,6,6,10],[3,6,6,6,6,6,6,9]]

theorem start8_3 {c : List ℕ} (mem : c∈col8_3) : Starts c := by
  simp only [col8_3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact start380
  · exact start381
  · exact start382


def col8_4 : List (List ℕ) := [[4,4,4,4,4,4,12,12],[4,4,4,4,4,8,8,12],[4,4,4,4,8,8,8,8]]

theorem start8_4 {c : List ℕ} (mem : c∈col8_4) : Starts c := by
  simp only [col8_4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact start383
  · exact start384
  · exact start385


def col8_5 : List (List ℕ) := [[5,5,5,5,5,5,5,13],[5,5,5,5,5,5,6,12],[5,5,5,5,5,5,7,11],[5,5,5,5,5,5,8,10],[5,5,5,5,5,6,7,10],[5,5,5,5,7,7,7,7],[5,6,6,6,6,6,6,7]]

theorem start8_5 {c : List ℕ} (mem : c∈col8_5) : Starts c := by
  simp only [col8_5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact start386
  · exact start387
  · exact start388
  · exact start389
  · exact start390
  · exact start391
  · exact start392


def col8_6 : List (List ℕ) := [[6,6,6,6,6,6,6,6]]

theorem start8_6 {c : List ℕ} (mem : c∈col8_6) : Starts c := by
  simp only [col8_6,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact start393

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram


def col9_3 : List (List ℕ) := [[3,3,6,6,6,6,6,6,6]]

theorem start9_3 {c : List ℕ} (mem : c∈col9_3) : Starts c := by
  simp only [col9_3,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact start394


def col9_4 : List (List ℕ) := [[4,4,4,4,4,4,4,8,12],[4,4,4,4,4,4,8,8,8]]

theorem start9_4 {c : List ℕ} (mem : c∈col9_4) : Starts c := by
  simp only [col9_4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact start395
  · exact start396


def col9_5 : List (List ℕ) := [[5,5,5,5,5,5,5,5,8],[5,5,5,5,5,5,5,6,7]]

theorem start9_5 {c : List ℕ} (mem : c∈col9_5) : Starts c := by
  simp only [col9_5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact start397
  · exact start398

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram


def col10_4 : List (List ℕ) := [[4,4,4,4,4,4,4,4,4,12],[4,4,4,4,4,4,4,4,8,8]]

theorem start10_4 {c : List ℕ} (mem : c∈col10_4) : Starts c := by
  simp only [col10_4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact start399
  · exact start400

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram


def col11_4 : List (List ℕ) := [[4,4,4,4,4,4,4,4,4,4,8]]

theorem start11_4 {c : List ℕ} (mem : c∈col11_4) : Starts c := by
  simp only [col11_4,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact start401

end ToroidalSide48Histogram

namespace ToroidalSide48Histogram


def col12_4 : List (List ℕ) := [[4,4,4,4,4,4,4,4,4,4,4,4]]

theorem start12_4 {c : List ℕ} (mem : c∈col12_4) : Starts c := by
  simp only [col12_4,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst c
  exact start402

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
private theorem listedPart (c : List ℕ) (mem : fourteen c) (width : 6 ≤ c.length) : Starts c := by
  unfold fourteen fourteenLists at mem
  split at mem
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
  · exact start6_2 mem
  · exact start6_3 mem
  · exact start6_4 mem
  · exact start6_5 mem
  · exact start6_6 mem
  · exact start6_7 mem
  · exact start6_8 mem
  · exact start7_2 mem
  · exact start7_3 mem
  · exact start7_4 mem
  · exact start7_5 mem
  · exact start7_6 mem
  · exact start8_2 mem
  · exact start8_3 mem
  · exact start8_4 mem
  · exact start8_5 mem
  · exact start8_6 mem
  · exact start9_3 mem
  · exact start9_4 mem
  · exact start9_5 mem
  · exact start10_4 mem
  · exact start11_4 mem
  · exact start12_4 mem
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

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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

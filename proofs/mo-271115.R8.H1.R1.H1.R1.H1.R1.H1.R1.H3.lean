import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1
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
import Mathlib.Algebra.Order.BigOperators.Group.List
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



namespace ToroidalSmallColumns
open Finset
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

variable {I : Type*} [DecidableEq I]

/-- Starting row coordinates of a column, translated by its chosen offset. -/
def row (R : I → Finset K) (s : Finset I) (v : I → K) (y : K) :=
  s.filter (fun i => y-v i∈R i)

omit [DecidableEq I] in
theorem row_sum (R : I → Finset K) (s : Finset I) (v : I → K) :
    (∑ y, (row R s v y).card) = ∑ i∈s, (R i).card := by
  classical
  simp only [row,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change (∑ y : K, (fun z => if z∈R i then 1 else 0) ((Equiv.subRight (v i)) y)) = _
  rw [(Equiv.subRight (v i)).sum_comp (fun z => if z∈R i then (1:ℕ) else 0)]
  simp
end ToroidalSmallColumns



namespace ToroidalReservedPairs
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

theorem reserve (d : K) (m : ℕ) (bound : 3*m ≤ Fintype.card K) :
    ∃ Z : Finset K, Z.card=m ∧ ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w) := by
  classical
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨Z,cz,sep⟩ := ih (by omega)
    let bad := Z.biUnion (fun z => {z,z+d,z-d})
    have bc : bad.card ≤ 3*m := by
      calc
        _ ≤ ∑ z∈Z, ({z,z+d,z-d} : Finset K).card := card_biUnion_le
        _ ≤ ∑ _∈Z, 3 := sum_le_sum (fun z _ => by
          have := card_insert_le z ({z+d,z-d}:Finset K)
          have := card_insert_le (z+d) ({z-d}:Finset K)
          simp only [card_singleton] at *; omega)
        _ = _ := by simp [cz,Nat.mul_comm]
    obtain ⟨x,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show bad.card < (univ : Finset K).card by rw [card_univ]; omega)
    have clean (z) (hz : z∈Z) : x≠z ∧ x≠z+d ∧ x≠z-d := by
      have h : x∉({z,z+d,z-d} : Finset K) := fun h => free (mem_biUnion.mpr ⟨z,hz,h⟩)
      simpa using h
    have dis (z) (hz : z∈Z) : Disjoint (edge d x) (edge d z) := by
      apply disjoint_left.mpr
      intro y hy h
      have ex := clean z hz
      simp only [edge,mem_insert,mem_singleton] at hy h
      rcases hy with rfl|rfl <;> rcases h with h|h
      · exact ex.1 h
      · exact ex.2.1 h
      · exact ex.2.2 (eq_sub_of_add_eq h)
      · exact ex.1 (add_right_cancel h)
    refine ⟨insert x Z,by rw [card_insert_of_notMem (fun hx => (clean x hx).1 rfl),cz],?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with ha'|ha'
    · subst a
      exact dis _ ((mem_insert.mp hb).resolve_left (Ne.symm ne))
    · rcases mem_insert.mp hb with hb'|hb'
      · subst b; exact (dis _ ha').symm
      · exact sep _ ha' _ hb' ne

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card<free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card≤2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne
end ToroidalReservedPairs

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

/-- A permutation of the size list lifts to a permutation of the corresponding
physical columns, even if different columns have the same size. -/
theorem of_size_order (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) :
    ∃ v : I → K, (univ.filter (fun y => (row R s v y).card = 0)).card ≤ curve (Fintype.card K) (Fintype.card K) sizes := by
  classical
  let size := fun i => (R i).card
  have lift : Relation.Comp (fun sizes xs => sizes = List.map size xs) List.Perm sizes s.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  obtain ⟨v,bound⟩ := ordered R cols (perm.nodup_iff.mpr s.nodup_toList) univ
  have same : cols.toFinset=s := (List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset
  rw [same,card_univ] at bound
  have rows : emptyIn R univ s v = univ.filter (fun y => (row R s v y).card = 0) := by
    ext y
    simp [emptyIn,row,Finset.filter_eq_empty_iff]
  rw [rows] at bound
  exact ⟨v,ord ▸ bound⟩

/-- A list may omit empty columns. -/
theorem of_support_order [Fintype I] (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (support : ∀ i, (R i).Nonempty → i∈s)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) :
    ∃ v : I → K, (univ.filter (fun y => (row R univ v y).card = 0)).card ≤ curve (Fintype.card K) (Fintype.card K) sizes := by
  obtain ⟨v,bound⟩ := of_size_order R s sizes order
  have same (y : K) : row R univ v y = row R s v y := by
    ext i
    simp only [row,mem_filter,mem_univ,true_and]
    exact ⟨fun hy => ⟨support i ⟨y-v i,hy⟩,hy⟩, And.right⟩
  exact ⟨v,by simpa only [same] using bound⟩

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

/-- The marks beyond the first one in occupied rows count the empty rows. -/
private theorem excess {n : ℕ} (t : Fin n → ℕ) (mass : (∑ i,t i) = n) :
    (∑ y ∈ univ.filter (fun i => 2 ≤ t i), (t y-1)) = (univ.filter (fun i => t i=0)).card := by
  have each (i : Fin n) :
      (if 2 ≤ t i then t i-1 else 0) + 1 = t i+(if t i=0 then 1 else 0) := by
    split <;> split <;> omega
  have counts := sum_congr (s₁:=(univ : Finset (Fin n))) rfl (fun i _ => each i)
  rw [sum_filter,card_filter]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mass] at counts
  norm_cast at counts
  omega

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

/-- Order the multiple rows and count their marks beyond the first in each row. -/
theorem summarize {n : ℕ} (t : Fin n → ℕ) (mt : (∑ y,t y) = n) :
    let active := univ.filter (fun y => 2 ≤ t y)
    ∃ sizes : List ℕ, sizes.Perm (active.toList.map t) ∧ (∀ k∈sizes, 2 ≤ k) ∧
      sizes.Pairwise (·≥·) ∧ (sizes.map (·-1)).sum = (univ.filter (fun i => t i=0)).card := by
  classical
  let E := (univ.filter (fun i => t i=0)).card
  let active := univ.filter (fun y => 2 ≤ t y)
  let original := active.toList.map t
  let sizes := original.mergeSort (fun a b => decide (a ≥ b))
  have sorted : sizes.Pairwise (·≥·) := List.pairwise_mergeSort' (·≥·) original
  have reord : sizes.Perm original := List.mergeSort_perm _ _
  have sp (k : ℕ) (hk : k ∈ sizes) : 2 ≤ k := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (reord.mem_iff.mp hk)
    exact (mem_filter.mp (Finset.mem_toList.mp hi)).2
  have ce : (sizes.map (·-1)).sum=E := by
    calc
      _ = (original.map (·-1)).sum := (reord.map (·-1)).sum_eq
      _ = (active.toList.map (fun i => t i-1)).sum := by simp [original,List.map_map,Function.comp_def]
      _ = ∑ i∈active, (t i-1) := sum_list _ _
      _ = E := excess t mt
  exact ⟨sizes,reord,sp,sorted,ce⟩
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

/-- The empty-row reward minus the penalty on specified other rows attains its
mean for at least one actual column rotation. Both sides use natural numbers. -/
theorem choose_score (A E M : Finset K) (b : ℕ) :
    ∃ t : K, A.card*E.card + (Fintype.card K)*b*hits M A t ≤
      (Fintype.card K)*hits E A t + A.card*b*M.card := by
  classical
  by_contra! all
  have strict := sum_lt_sum_of_nonempty (s := (univ : Finset K)) univ_nonempty (fun t _ => all t)
  simp only [sum_add_distrib,←mul_sum,sum_hits,sum_const,card_univ,nsmul_eq_mul] at strict
  simp only [Nat.cast_id] at strict
  exact (Nat.lt_irrefl _) (by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,
    Nat.add_comm] using strict)

/-- Row loads when the specified column is temporarily absent. -/
def base (A : K → Finset K) (v : K → K) (c y : K) : ℕ :=
  ((row A univ v y).erase c).card

/-- Updating a column's offset adds one precisely at its new marked rows. -/
theorem row_update (A : K → Finset K) (v : K → K) (c t y : K) :
    (row A univ (Function.update v c t) y).card =
      base A v c y + if y-t∈A c then 1 else 0 := by
  classical
  let R := (row A univ v y).erase c
  have other (d : K) (ne : d≠c) :
      d∈row A univ (Function.update v c t) y ↔ d∈R := by
    simp [R,row,ne]
  have self : c∈row A univ (Function.update v c t) y ↔ y-t∈A c := by simp [row]
  change _=R.card+_
  by_cases hit : y-t∈A c
  · have eq : row A univ (Function.update v c t) y = insert c R := by
      ext d
      by_cases dc : d=c
      · subst d; simp [self,hit]
      · simp [dc,other d dc]
    rw [eq,card_insert_of_notMem (show c∉R by simp [R]),if_pos hit]
  · have eq : row A univ (Function.update v c t) y = R := by
      ext d
      by_cases dc : d=c
      · subst d; simp [R,self,hit]
      · exact other d dc
    rw [eq,if_neg hit,Nat.add_zero]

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

/-- At an empty-row optimum, every replacement offset hits at most as many
temporarily empty rows as the original offset. -/
theorem optimal_hits (A : K → Finset K) (v : K → K) (c t : K)
    (optimal : ∀ w : K → K,
      (level (fun y => (row A univ v y).card) 0).card ≤
      (level (fun y => (row A univ w y).card) 0).card) :
    hits (level (base A v c) 0) (A c) t ≤ hits (level (base A v c) 0) (A c) (v c) := by
  classical
  have newer (u : K) : (fun y => (row A univ (Function.update v c u) y).card) =
      added (base A v c) (A c) u := funext (row_update A v c u)
  have orig : (fun y => (row A univ v y).card)=added (base A v c) (A c) (v c) := by
    simpa using newer (v c)
  have opt := optimal (Function.update v c t)
  rw [orig,newer] at opt
  have e := zero_transition (base A v c) (A c) t
  have f := zero_transition (base A v c) (A c) (v c)
  omega

end ToroidalSide40Reshift

namespace ToroidalSide40Incidence
open Finset ToroidalSmallColumns ToroidalSide40Reshift
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

def load (A : K → Finset K) (v : K → K) (y : K) := (row A univ v y).card

/-- Number of original rows of size k containing the marked column. -/
def inc (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :=
  ((level (load A v) k).filter (fun y => c∈row A univ v y)).card

/-- The marks at the old offset join base rows of size k to give precisely
the old rows of size k+1 incident with the column. -/
theorem original_hits (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :
    hits (level (base A v c) k) (A c) (v c) = inc A v c (k+1) := by
  classical
  apply congrArg Finset.card
  ext y
  simp only [level,mem_filter,mem_univ,true_and]
  have mark : c∈row A univ v y ↔ y-v c∈A c := by simp [row]
  by_cases yes : c∈row A univ v y
  · have drop := card_erase_of_mem yes
    have pos := card_pos.mpr ⟨c,yes⟩
    simp only [yes,mark.mp yes,and_true,base,load,drop]
    omega
  · have absent : y-v c∉A c := fun h => yes (mark.mpr h)
    simp [yes,absent]

theorem inc_zero (A : K → Finset K) (v : K → K) (c : K) : inc A v c 0=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have z := (mem_filter.mp (mem_filter.mp hy).1).2
  have pos := card_pos.mpr ⟨c,(mem_filter.mp hy).2⟩
  change (row A univ v y).card=0 at z
  omega

theorem inc_le (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :
    inc A v c k ≤ (level (load A v) k).card := card_filter_le _ _

theorem base_count (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :
    (level (base A v c) k).card=(level (load A v) k).card-inc A v c k+inc A v c (k+1) := by
  have orig : load A v=added (base A v c) (A c) (v c) := by
    funext y
    simpa [load,added] using row_update A v c (v c) y
  cases k with
  | zero =>
    have h := zero_transition (base A v c) (A c) (v c)
    rw [←orig,original_hits] at h
    rw [inc_zero]
    omega
  | succ k =>
    have h := succ_transition (base A v c) (A c) (v c) k
    rw [←orig,original_hits,original_hits] at h
    have le := inc_le A v c (k+1)
    omega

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

omit [AddCommGroup K] [DecidableEq K] in
/-- The same grouping without a marked column. -/
theorem card_levels (r : K → ℕ) (I : Finset ℕ) :
    (∑ k∈I,(level r k).card)=(univ.filter (fun y => r y∈I)).card := by
  apply sum_card_fiberwise_eq_card_filter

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

/-- Counting physical incidences on one load level by columns or by rows. -/
theorem column_sum (A : K → Finset K) (v : K → K) (C : Finset K)
    (inside : ∀ y, row A univ v y ⊆ C) (k : ℕ) :
    (∑ c∈C, inc A v c k)=k*(level (load A v) k).card := by
  classical
  unfold inc
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ y∈level (load A v) k, k := by
      apply sum_congr rfl
      intro y hy
      rw [←card_filter]
      have eq : C.filter (fun c => c∈row A univ v y) = row A univ v y := by
        ext c
        exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨inside y h,h⟩⟩
      rw [eq]
      exact (mem_filter.mp hy).2
    _ = _ := by simp [Nat.mul_comm]

/-- The mean and optimality imply the arithmetic lower bound on singleton
incidences needed by the finite column certificate. -/
theorem singleton_capacity (A : K → Finset K) (v : K → K) (c : K)
    (opt : ∀ w : K → K, (level (load A v) 0).card ≤ (level (load A w) 0).card) :
    (A c).card*(level (load A v) 0).card ≤
      (Fintype.card K - (A c).card)*inc A v c 1 := by
  classical
  let E := level (base A v c) 0
  let s := (A c).card
  let f := (level (load A v) 0).card
  let u := inc A v c 1
  have cap : s ≤ Fintype.card K := card_le_univ _
  have es : E.card=f+u := by simpa [E,f,u,inc_zero] using base_count A v c 0
  have at_old : hits E (A c) (v c)=u := original_hits A v c 0
  have each (t : K) : hits E (A c) t ≤ u := (optimal_hits A v c t opt).trans at_old.le
  have b : (∑ t : K,hits E (A c) t)≤∑ _t : K,u := sum_le_sum (fun t _ => each t)
  rw [sum_hits,es] at b
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at b
  change (f+u)*s ≤ Fintype.card K*u at b
  change s*f≤(Fintype.card K-s)*u
  have eq := Nat.sub_add_cancel cap
  have prod := congrArg (fun x => x*u) eq
  simp only [Nat.add_mul] at prod
  nlinarith only [b,prod]

end ToroidalSide40Incidence

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
variable {I : Type*} [DecidableEq I]

def five (d : K) := Function.Injective (fun k : Fin 5 => k.val • d)
theorem diff_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun z => z.1-z.2)

theorem member {F A : Finset K} {d : K} : d∈diff F A ↔ ∃ f∈F, ∃ a∈A, f-a=d := by
  constructor
  · rintro h
    obtain ⟨⟨f,a⟩,mem,eq⟩ := mem_image.mp h
    exact ⟨f,(mem_product.mp mem).1,a,(mem_product.mp mem).2,eq⟩
  · rintro ⟨f,hf,a,ha,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨hf,ha⟩ : (f,a)∈F×ˢA)

theorem avoid {F A : Finset K} {u : K} (hu : u∉diff F A) : Disjoint F (shift A u) := by
  apply disjoint_left.mpr
  intro z hz hza
  obtain ⟨a,ha,eq⟩ := mem_map.mp hza
  change a+u=z at eq
  apply hu
  exact member.mpr ⟨z,hz,a,ha,by rw [←eq]; abel⟩

theorem any_shift (F A : Finset K) (bound : (diff F A).card < Fintype.card K) : ∃ u, Disjoint F (shift A u) := by
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card (by simpa using bound : (diff F A).card < (univ : Finset K).card)
  exact ⟨u,avoid hu⟩

def linked (F : Finset K) (d : K) := ∃ x∈F, x+d∈F

private theorem walk {S : Finset K} {d : K} (stable : ∀ x∈S, x+d∈S) {x : K}
    (hx : x∈S) (t : ℕ) : x+t • d∈S := by
  induction t with
  | zero => simpa using hx
  | succ t ih => simpa only [succ_nsmul,←add_assoc] using stable _ ih

theorem link_of_boundary {F A : Finset K} {d : K}
    (boundary : ∃ x∈diff F A, x+d∉diff F A) :
    ∃ u, Disjoint F (shift A u) ∧ ∃ x∈F, x+d∈shift A u := by
  obtain ⟨z,hz,free⟩ := boundary
  obtain ⟨x,hx,a,ha,eq⟩ := member.mp hz
  refine ⟨z+d,avoid free,x,hx,mem_map.mpr ⟨a,ha,?_⟩⟩
  change a+(z+d)=x+d
  rw [←eq]; abel

/-- The first two pairs use a relative shift that forces their union to contain
one prescribed difference having at least five distinct multiples. -/
theorem link_two (A B : Finset K) (a : A.card=2) (b : B.card=2) (d : K) (big : five d) :
    ∃ u, Disjoint A (shift B u) ∧ ∃ x∈A, x+d∈shift B u := by
  apply link_of_boundary
  by_contra! stable
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  have st := walk stable (member.mpr ⟨x,hx,y,hy,rfl⟩)
  let f (k : Fin 5) : diff A B := ⟨x-y+k.val • d,st k.val⟩
  have fi : Function.Injective f := by
    intro u v eq
    exact big (add_left_cancel (congrArg Subtype.val eq))
  have bound := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_fin,Fintype.card_coe] at bound
  have size := diff_le A B
  rw [a,b] at size
  omega

theorem diff_union (F T C : Finset K) : diff (F∪T) C=diff F C∪diff T C := by

  ext z
  simp only [member,mem_union]
  constructor
  · rintro ⟨x,fx,y,cy,h⟩
    rcases fx with f|t
    · exact Or.inl ⟨x,f,y,cy,h⟩
    · exact Or.inr ⟨x,t,y,cy,h⟩
  · rintro (⟨x,fx,y,cy,h⟩|⟨x,tx,y,cy,h⟩)
    · exact ⟨x,Or.inl fx,y,cy,h⟩
    · exact ⟨x,Or.inr tx,y,cy,h⟩

theorem add_forbidden (F T C : Finset K) : (diff (F∪T) C).card ≤ (diff F C).card + (diff T C).card := by
  rw [diff_union]; exact card_union_le _ _

theorem already_linked (F C : Finset K) (a b d : K) (ha : a∈C) (hb : b∈C) (ne : a≠b)
    (dist : b-a=d) (linkedF : linked F d) : (diff F C).card < F.card*C.card := by
  obtain ⟨x,hx,hd⟩ := linkedF
  let f (p : K×K) := p.1-p.2
  have no : ¬ Set.InjOn f (F×ˢC : Finset (K×K)) := by
    intro inj
    have eq : x-a=x+d-b := by rw [←dist]; abel
    have same := inj (x₁:=(x,a)) (x₂:=(x+d,b)) (mem_product.mpr ⟨hx,ha⟩) (mem_product.mpr ⟨hd,hb⟩) eq
    exact ne (congrArg Prod.snd same)
  have lt := lt_of_le_of_ne (card_image_le (s:=F×ˢC) (f:=f)) (fun eq => no (card_image_iff.mp eq))
  simpa [diff,f] using lt

theorem shift_twice (A : Finset K) (v w : K) : shift (shift A v) w=shift A (v+w) := by
  ext x
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a,ha,(add_assoc ..).symm⟩
  · rintro ⟨a,ha,rfl⟩; exact ⟨a+v,⟨a,ha,rfl⟩,add_assoc ..⟩

def joint (R : I → Finset K) (s : Finset I) := ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem restore (R : I → Finset K) (s : Finset I) (v : I→K) (ok : joint (fun i => shift (R i) (v i)) s) : joint R s := by
  obtain ⟨h,sep⟩ := ok
  exact ⟨fun i => v i+h i,fun i hi j hj ne => by simpa only [shift_twice] using sep i hi j hj ne⟩

/-- Reserve parallel disjoint edges and discard at most one for each preoccupied cell. -/
theorem repeated (R : K → Finset K) (s : Finset K) (d : K) (old : Finset K) (sub : old⊆s)
    (same : ∀ i∈old, R i={0,d}) (pairs : ∀i∈s, (R i).card=2) (F : Finset K)
    (slots : 3*(s.card+F.card) ≤ Fintype.card K) (space : 2*F.card+2*s.card+2*(s.card-old.card) ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈s, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let todo := s\old
  have tc : todo.card=s.card-old.card := card_sdiff_of_subset sub
  have eq : old∪todo=s := by ext i; simp [todo]; tauto
  have split : Disjoint old todo := disjoint_left.mpr (fun _ ho ht => (mem_sdiff.mp ht).2 ho)
  obtain ⟨Z,count,edges⟩ := ToroidalReservedPairs.reserve (d-0) (s.card+F.card) (by simpa using slots)
  let dirty := Z.filter (fun z => ¬Disjoint (ToroidalReservedPairs.edge (d-0) z) F)
  have witness (z : dirty) : ∃ x∈(ToroidalReservedPairs.edge (d-0) z), x∈F := not_disjoint_iff.mp (mem_filter.mp z.property).2
  choose x in_edge in_F using witness
  let f (z : dirty) : F := ⟨x z,in_F z⟩
  have inj : Function.Injective f := by
    intro z w samePoint
    by_contra ne
    have neq : z.val≠w.val := fun h => ne (Subtype.ext h)
    have pt : x z=x w := congrArg Subtype.val samePoint
    exact disjoint_left.mp (edges _ (mem_filter.mp z.property).1 _ (mem_filter.mp w.property).1 neq) (in_edge z) (pt ▸ in_edge w)
  have dc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at dc
  have ds : dirty⊆Z := filter_subset _ _
  have left := card_sdiff_of_subset ds
  obtain ⟨T,tz,tcard⟩ := exists_subset_card_eq (by omega : s.card≤(Z\dirty).card)
  have avoid (z) (hz:z∈T) : Disjoint (ToroidalReservedPairs.edge (d-0) z) F := by
    have e := mem_sdiff.mp (tz hz)
    by_contra bad
    exact e.2 (mem_filter.mpr ⟨e.1,bad⟩)
  have sum : old.card+todo.card=s.card := by rw [tc]; have := card_le_card sub; omega
  obtain ⟨h,clear,sep⟩ := ToroidalReservedPairs.replace_pairs R 0 d old todo split same
    (fun i hi => pairs i (mem_sdiff.mp hi).1) F T (tcard.trans sum.symm)
    (fun z hz w hw ne => edges z (mem_sdiff.mp (tz hz)).1 w (mem_sdiff.mp (tz hw)).1 ne) avoid (by simpa [tcard,tc] using space)
  rw [eq] at clear sep
  exact ⟨h,clear,sep⟩

structure Pack (R : I → Finset K) where
  rows : Finset I
  occupied : Finset K
  move : I → K
  kept : ∀ i∈rows, shift (R i) (move i) ⊆ occupied
  apart : ∀ i∈rows, ∀ j∈rows, i≠j → Disjoint (shift (R i) (move i)) (shift (R j) (move j))

protected def Pack.empty (R : I → Finset K) : Pack R where
  rows := ∅
  occupied := ∅
  move := fun _ => 0
  kept := by simp
  apart := by simp

def Pack.put (p : Pack R) (i : I) (fresh : i∉p.rows) (u : K) (free : Disjoint p.occupied (shift (R i) u)) : Pack R where
  rows := insert i p.rows
  occupied := p.occupied∪shift (R i) u
  move := Function.update p.move i u
  kept := by
    intro j hj
    rcases mem_insert.mp hj with rfl|old
    · simpa using (subset_union_right : shift (R i) u ⊆ p.occupied∪shift (R i) u)
    · have ne : j≠i := fun h => fresh (h ▸ old)
      simpa [Function.update_of_ne ne] using (p.kept j old).trans (subset_union_left (s₂:=shift (R i) u))
  apart := by
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|oldJ <;> rcases mem_insert.mp hk with rfl|oldK
    · exact (ne rfl).elim
    · simpa [Function.update_of_ne ne.symm] using free.symm.mono_right (p.kept k oldK)
    · simpa [Function.update_of_ne ne] using free.mono_left (p.kept j oldJ)
    · have ji : j≠i := fun h => fresh (h ▸ oldJ)
      have ki : k≠i := fun h => fresh (h ▸ oldK)
      simpa [Function.update_of_ne ji,Function.update_of_ne ki] using p.apart _ oldJ _ oldK ne

end ToroidalLinkedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K I : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] [DecidableEq I]
variable {R : I → Finset K}

private theorem two_new (p : Pack R) (pool : Finset I) (room : p.rows.card+2 ≤ pool.card) :
    ∃ i∈pool, i∉p.rows ∧ ∃j∈pool, j∉insert i p.rows := by
  obtain ⟨i,hi,fi⟩ := exists_mem_notMem_of_card_lt_card (by omega : p.rows.card < pool.card)
  have more : (insert i p.rows).card < pool.card := by rw [card_insert_of_notMem fi]; omega
  obtain ⟨j,hj,fj⟩ := exists_mem_notMem_of_card_lt_card more
  exact ⟨i,hi,fi,j,hj,fj⟩

/-- Place two fresh pairs as a four-point block. A link internal to the block
saves one forbidden translation of the final pair. -/
theorem linked_block (p : Pack R) (pool : Finset I) (sub : p.rows ⊆ pool)
    (pairs : ∀i∈pool, (R i).card=2) (room : p.rows.card+2 ≤ pool.card)
    (space : p.occupied.card*4 < Fintype.card K) (C : Finset K) (cc : C.card=2)
    (a b : K) (ha : a∈C) (hb : b∈C) (ne : a≠b) (large : five (b-a)) :
    ∃ q : Pack R, q.rows ⊆ pool ∧ q.rows.card=p.rows.card+2 ∧
      q.occupied.card=p.occupied.card+4 ∧ (diff q.occupied C).card ≤ (diff p.occupied C).card+7 := by
  classical
  obtain ⟨i,hi,fi,j,hj,fj⟩ := two_new p pool room
  obtain ⟨u,sep,x,hx,hxu⟩ := link_two (R i) (R j) (pairs i hi) (pairs j hj) (b-a) large
  let T := R i ∪ shift (R j) u
  have four : T.card=4 := by
    rw [show T=R i∪shift (R j) u from rfl,card_union_of_disjoint sep]
    simp [shift,pairs i hi,pairs j hj]
  obtain ⟨v,free⟩ := any_shift p.occupied T ((diff_le _ _).trans_lt (by simpa only [four] using space))
  have split : shift T v=shift (R i) v ∪ shift (R j) (u+v) := by
    rw [←shift_twice]; exact map_union _ _
  rw [split] at free
  obtain ⟨freeI,freeJ⟩ := disjoint_union_right.mp free
  have sep' : Disjoint (shift (R i) v) (shift (R j) (u+v)) := by
    rw [←shift_twice]; exact (disjoint_map _).mpr sep
  let mid := p.put i fi v freeI
  have placeJ : Disjoint mid.occupied (shift (R j) (u+v)) := disjoint_union_left.mpr ⟨freeJ,sep'⟩
  let q := mid.put j fj (u+v) placeJ
  have shiftedLink : linked (shift T v) (b-a) := by
    refine ⟨x+v,mem_map.mpr ⟨x,mem_union_left _ hx,rfl⟩,?_⟩
    refine mem_map.mpr ⟨x+(b-a),mem_union_right _ hxu,?_⟩
    change x+(b-a)+v=x+v+(b-a)
    abel
  have bill := already_linked (shift T v) C a b (b-a) ha hb ne rfl shiftedLink
  rw [show (shift T v).card=4 by simpa only [shift,card_map] using four,cc] at bill
  have occ : q.occupied=p.occupied∪shift T v := by rw [split,←Finset.union_assoc]; rfl
  have cost := add_forbidden p.occupied (shift T v) C
  refine ⟨q, insert_subset hj (insert_subset hi sub),?_,?_,?_⟩
  · change (insert j (insert i p.rows)).card=_
    rw [card_insert_of_notMem fj,card_insert_of_notMem fi]
  · rw [occ,card_union_of_disjoint (split.symm ▸ free)]; simp [shift,four]
  · rw [occ]; omega

theorem plain_pair (p : Pack R) (pool : Finset I) (sub : p.rows ⊆ pool)
    (pairs : ∀i∈pool, (R i).card=2) (room : p.rows.card < pool.card)
    (space : p.occupied.card*2 < Fintype.card K) (C : Finset K) (cc : C.card=2) :
    ∃ q : Pack R, q.rows ⊆ pool ∧ q.rows.card=p.rows.card+1 ∧
      q.occupied.card=p.occupied.card+2 ∧ (diff q.occupied C).card ≤ (diff p.occupied C).card+4 := by
  obtain ⟨i,hi,fresh⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨u,free⟩ := any_shift p.occupied (R i)
    ((diff_le _ _).trans_lt (by simpa only [pairs i hi] using space))
  let q := p.put i fresh u free
  have delta := diff_le (shift (R i) u) C
  rw [show (shift (R i) u).card=2 by simp [shift,pairs i hi],cc] at delta
  have est := add_forbidden p.occupied (shift (R i) u) C
  refine ⟨q, insert_subset hi sub, card_insert_of_notMem fresh,?_,?_⟩
  · change (p.occupied∪shift (R i) u).card=_
    rw [card_union_of_disjoint free]; simp [shift,pairs i hi]
  · change (diff (p.occupied∪shift (R i) u) C).card ≤ _
    omega

end ToroidalLinkedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K I : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] [DecidableEq I]

/-- Reserve a final pair, place b linked blocks of two rows apiece, and add
t further rows singly. Count the number of shifts forbidden to the final row. -/
theorem reserve_last (R : I → Finset K) (s : Finset I) (c : I) (hc : c∈s)
    (b t : ℕ) (count : s.card=2*b+t+1) (pairs : ∀i∈s, (R i).card=2)
    (largeBlocks : ∀j < b, 4*j*4 < Fintype.card K)
    (largeSingles : ∀j < t, (4*b+2*j)*2 < Fintype.card K)
    (lastRoom : 7*b+4*t < Fintype.card K) (x y : K) (hx : x∈R c) (hy : y∈R c)
    (ne : x≠y) (order : five (y-x)) : joint R s := by
  classical
  let pool := s.erase c
  have pc : pool.card=2*b+t := by simp [pool,card_erase_of_mem hc,count]
  have pair (i) (hi:i∈pool) := pairs i (mem_of_mem_erase hi)
  have blocks (j : ℕ) (limit : j ≤ b) : ∃ p : Pack R, p.rows ⊆ pool ∧
      p.rows.card=2*j ∧ p.occupied.card=4*j ∧ (diff p.occupied (R c)).card ≤ 7*j := by
    induction j with
    | zero =>
      refine ⟨Pack.empty R,by simp [Pack.empty],by simp [Pack.empty],by simp [Pack.empty],?_⟩
      simp [Pack.empty,diff]
    | succ j ih =>
      obtain ⟨p,sub,rows,used,charge⟩ := ih (by omega)
      obtain ⟨q,qs,qr,qo,qc⟩ := linked_block p pool sub pair (by omega)
        (by simpa only [used] using largeBlocks j (by omega)) (R c) (pairs c hc) x y hx hy ne order
      exact ⟨q,qs,by omega,by omega,by omega⟩
  have singles (j : ℕ) (limit : j ≤ t) : ∃ p : Pack R, p.rows ⊆ pool ∧
      p.rows.card=2*b+j ∧ p.occupied.card=4*b+2*j ∧ (diff p.occupied (R c)).card ≤ 7*b+4*j := by
    induction j with
    | zero => simpa using blocks b le_rfl
    | succ j ih =>
      obtain ⟨p,sub,rows,used,charge⟩ := ih (by omega)
      obtain ⟨q,qs,qr,qo,qc⟩ := plain_pair p pool sub pair (by omega)
        (by simpa only [used] using largeSingles j (by omega)) (R c) (pairs c hc)
      exact ⟨q,qs,by omega,by omega,by omega⟩
  obtain ⟨p,sub,rows,_,charge⟩ := singles t le_rfl
  have full := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨v,free⟩ := any_shift p.occupied (R c) (charge.trans_lt lastRoom)
  have fresh : c∉p.rows := by rw [full]; exact notMem_erase c s
  let q := p.put c fresh v free
  have all : q.rows=s := by
    change insert c p.rows=s
    rw [full,insert_erase hc]
  exact ⟨q.move,fun i hi j hj ne => q.apart i (all.symm ▸ hi) j (all.symm ▸ hj) ne⟩

end ToroidalLinkedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal Fin.NatCast

private theorem small_multiple {K : Type*} [AddCommGroup K] (d : K) (low : ¬five d) :
    ∃t : ℕ, 0 < t ∧ t ≤ 4 ∧ t • d=0 := by
  by_contra! none
  apply low
  have clash (i j : Fin 5) (lt : i.val < j.val) (eq : i.val • d=j.val • d) : False := by
    have bounds := j.isLt
    have sum : i.val+(j.val-i.val)=j.val := by omega
    have zero : (j.val-i.val) • d=0 := by
      apply add_left_cancel (a:=i.val • d)
      rw [←add_nsmul,sum,add_zero,eq]
    exact none (j.val-i.val) (by omega) (by omega) zero
  intro i j eq
  apply Fin.ext
  by_contra diff
  rcases lt_or_gt_of_ne diff with h|h
  · exact clash i j h eq
  · exact clash j i h eq.symm

/-- An unoriented pair of additive order at most four has one of three possible
positive distances around a cycle. -/
private theorem short_distances {n : ℕ} [NeZero n] (d : Fin n) (ne : d≠0)
    (short : d.val ≤ n/2) (low : ¬five d) :
    d.val=n/2 ∨ d.val=n/3 ∨ d.val=n/4 := by
  obtain ⟨t,pos,size,zero⟩ := small_multiple d low
  have scalar (a : ℕ) : (a • d).val=(a*d.val)%n := by
    induction a with
    | zero => simp
    | succ a ih => rw [succ_nsmul,Fin.val_add,ih,Nat.mod_add_mod,Nat.succ_mul]
  have z : (t*d.val)%n=0 := by rw [←scalar,zero]; rfl
  obtain ⟨q,eq⟩ := Nat.dvd_of_mod_eq_zero z
  have nd : 0 < d.val := Nat.pos_of_ne_zero (fun h => ne (Fin.ext h))
  have nn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have bound : t*d.val ≤ 4*d.val := Nat.mul_le_mul_right _ size
  have upper : q ≤ 2 := by
    by_contra! gt
    have more : n*3 ≤ n*q := Nat.mul_le_mul_left _ gt
    omega
  interval_cases q <;> interval_cases t <;> (try simp at eq) <;> omega

private theorem normalize_short {n : ℕ} [NeZero n] (A : Finset (Fin n)) (pair : A.card=2) :
    ∃d v : Fin n, d≠0 ∧ d.val ≤ n/2 ∧ shift A v={0,d} := by
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp pair
  have nz : y-x≠0 := sub_ne_zero.mpr ne.symm
  by_cases short : (y-x).val ≤ n/2
  · exact ⟨y-x,-x,nz,short,by simp [eq,shift,sub_eq_add_neg]⟩
  have dpos : 0<(y-x).val := Nat.pos_of_ne_zero (fun h => nz (Fin.ext h))
  have back : (x-y).val=n-(y-x).val := by
    rw [←neg_sub y x,Fin.val_neg',Nat.mod_eq_of_lt (by have := (y-x).isLt; omega)]
  exact ⟨x-y,-y,sub_ne_zero.mpr ne,by omega,by simp [eq,shift,sub_eq_add_neg,pair_comm]⟩

/-- If the final pair has at least five distinct multiples, use the linked
blocks. Otherwise a common distance occurs on enough rows to use disjoint
parallel edges. -/
theorem cyclic_inventory {n : ℕ} [NeZero n] (R : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (pairs : ∀i∈s,(R i).card=2) (b t copies : ℕ) (count : s.card=2*b+t+1)
    (blocks : ∀j < b,4*j*4 < n) (singles : ∀j < t,(4*b+2*j)*2 < n) (last : 7*b+4*t < n)
    (freq : 3*(copies-1) < s.card) (slots : 3*s.card ≤ n)
    (room : 2*s.card+2*(s.card-copies) ≤ n) : joint R s := by
  classical
  have each (i : Fin n) : ∃d v : Fin n,
      i∈s → d≠0 ∧ d.val ≤ n/2 ∧ shift (R i) v={0,d} := by
    by_cases hi : i∈s
    · obtain ⟨d,v,h⟩ := normalize_short _ (pairs i hi)
      exact ⟨d,v,fun _ => h⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose d v hs using each
  let N (i : Fin n) := shift (R i) (v i)
  apply restore R s v
  have shapes (i) (hi : i∈s) : N i={0,d i} := (hs i hi).2.2
  have sizes (i) (hi : i∈s) : (N i).card=2 := by simp [N,shift,pairs i hi]
  by_cases high : ∃i∈s,five (d i)
  · obtain ⟨i,hi,order⟩ := high
    exact reserve_last N s i hi b t count sizes
      (by simpa using blocks) (by simpa using singles) (by simpa using last)
      0 (d i) (by simp [shapes i hi]) (by simp [shapes i hi]) (hs i hi).1.symm (by simpa using order)
  push Not at high
  let S (m : ℕ) := s.filter (fun i => (d i).val=m)
  have cover : s⊆S (n/2)∪S (n/3)∪S (n/4) := by
    intro i hi
    rcases short_distances (d i) (hs i hi).1 (hs i hi).2.1 (high i hi) with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have inner := card_union_le (S (n/2)) (S (n/3))
  have many : ∃m : ℕ, copies≤(S m).card := by
    by_cases h2 : copies≤(S (n/2)).card
    · exact ⟨_,h2⟩
    by_cases h3 : copies≤(S (n/3)).card
    · exact ⟨_,h3⟩
    exact ⟨n/4,by omega⟩
  obtain ⟨m,hm⟩ := many
  have ident (i : Fin n) (hi : i∈S m) : N i={0,(m : Fin n)} := by
    obtain ⟨ins,e⟩ := mem_filter.mp hi
    rw [shapes i ins,←e,Fin.cast_val_eq_self]
  obtain ⟨h,_,sep⟩ := repeated N s (m : Fin n) (S m) (filter_subset _ _) ident sizes ∅
    (by simpa using slots) (by simp only [card_empty,Fintype.card_fin,Nat.mul_zero,Nat.zero_add]; omega)
  exact ⟨h,sep⟩
end ToroidalLinkedPairs

namespace ToroidalSide48Profiles

def cost (l : List ℕ) := (l.map (·-1)).sum

def safe (used : ℕ) : List ℕ → Bool
  | [] => true
  | k::xs => decide (k*used<48) && safe (used+k) xs

def twelve : List (List ℕ) := [[4,4,4,4],[5,5,5],[8,6],[7,7]]

def thirteen : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,2],[4,4,4,4,2],[5,5,5,2],[8,6,2],[7,7,2],[4,3,3,3,3,3],[5,4,4,4],[8,4,4],[7,5,4],[6,6,4],[6,5,5],[10,5],[9,6],[8,7]]

private def good (l : List ℕ) := if l.Pairwise (·≥·) then
    safe 0 l || decide ((cost l=12 ∧ l∈twelve) ∨ (cost l=13 ∧ l∈thirteen)) else true

/-- The next row spends `k+1` units of the remaining excess and has `k+2` marks. -/
private def audit : ℕ → ℕ → List ℕ → Bool
  | 0, _, acc => good acc.reverse
  | f+1, budget, acc => good acc.reverse && (List.range budget).all fun k =>
      audit f (budget-(k+1)) ((k+2)::acc)

private theorem audited : audit 13 13 []=true := by decide +kernel

private theorem complete (l acc : List ℕ) (fuel budget : ℕ) (len : l.length ≤ fuel)
    (small : ∀ x∈l, 2 ≤ x) (total : cost l ≤ budget) (ok : audit fuel budget acc=true) :
    good (acc.reverse++l)=true := by
  induction l generalizing acc fuel budget with
  | nil =>
    cases fuel with
    | zero => simpa [audit] using ok
    | succ f => simpa using (Bool.and_eq_true_iff.mp ok).1
  | cons a l ih =>
    cases fuel with
    | zero => simp at len
    | succ f =>
      have ha : 2 ≤ a := small a (by simp)
      change a-1+cost l ≤ budget at total
      have steps := (Bool.and_eq_true_iff.mp ok).2
      have next := List.all_eq_true.mp steps (a-2) (List.mem_range.mpr (by omega))
      rw [show a-2+2=a by omega] at next
      have result := ih (a::acc) f (budget-(a-2+1)) (by simpa using len)
        (fun x hx => small x (by simp [hx])) (by omega) next
      simpa [List.reverse_cons,List.append_assoc] using result

/-- List all failures of descending greedy placement through excess thirteen. -/
theorem classify (l : List ℕ) (small : ∀ x∈l, 2 ≤ x) (sorted : l.Pairwise (·≥·))
    (total : cost l ≤ 13) : safe 0 l=true ∨ ((cost l=12 ∧ l∈twelve) ∨ (cost l=13 ∧ l∈thirteen)) := by
  have pos (x : ℕ) (hx : x∈l.map (·-1)) : 1 ≤ x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have := small a ha
    omega
  have len : l.length ≤ 13 := by
    have b := List.length_le_sum_of_one_le (l.map (·-1)) pos
    simp only [List.length_map] at b
    exact b.trans total
  have result := complete l [] 13 13 len small total audited
  change good l=true at result
  unfold good at result
  rw [if_pos sorted] at result
  exact (Bool.or_eq_true_iff.mp result).imp_right of_decide_eq_true

/-- Size of the forbidden difference set when both shapes come from w columns. -/
def bill (w a b : ℕ) := a*b-(a+b-w-1)

def shared (w : ℕ) (prior : List ℕ) : List ℕ → Bool
  | [] => true
  | k::ks => decide ((prior.map (bill w k)).sum<48) && shared w (k::prior) ks

end ToroidalSide48Profiles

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

theorem safe_implies_shared (w : ℕ) (prior todo : List ℕ)
    (safe : ToroidalSide48Profiles.safe prior.sum todo=true) : shared w prior todo=true := by
  induction todo generalizing prior with
  | nil => rfl
  | cons k xs ih =>
    obtain ⟨cost,tail⟩ := Bool.and_eq_true_iff.mp safe
    have aux (p : List ℕ) : (p.map (bill w k)).sum ≤ k*p.sum := by
      induction p with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons,List.sum_cons,Nat.mul_add]
        exact Nat.add_le_add (Nat.sub_le _ _) ih
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ((aux prior).trans_lt (of_decide_eq_true cost)),ih (k::prior) ?_⟩
    simpa only [List.sum_cons,Nat.add_comm k] using tail

end ToroidalSide48Horizontal

namespace ToroidalSide48Repair
open Finset ToroidalSmallColumns ToroidalThreeHorizontal ToroidalSide40Reshift ToroidalSide40Incidence
open ToroidalSide48Profiles ToroidalSide48Horizontal
abbrev K := Fin 48

private theorem find_offset (A E : Finset K) (h : E.card*A.card<48) :
    ∃ t, Disjoint E (shift A t) := by
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
    (s:=ToroidalSide35Difference.diff E A) (t:=(univ : Finset K))
    (by simpa using (ToroidalLinkedPairs.diff_le E A).trans_lt h)
  exact ⟨t,ToroidalLinkedPairs.avoid ht⟩

private theorem tail_safe (l : List ℕ) (used : ℕ) (bounded : ∀a∈l,a ≤ 2)
    (budget : used+2*l.length ≤ 25) : safe used l=true := by
  induction l generalizing used with
  | nil => rfl
  | cons a l ih =>
    have cap := bounded a (by simp)
    simp only [List.length_cons] at budget
    have room : a*used<48 := by
      have := Nat.mul_le_mul_right used cap
      omega
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true room,ih (used+a)
      (fun x hx=>bounded x (List.mem_cons_of_mem _ hx)) (by omega)⟩

/-- Place two rows with at most seven and six marks, then at most six further pairs. -/
theorem horizontal (R : K→Finset K) (x y : K) (distinct : x≠y) (T : Finset K)
    (smallT : T.card ≤ 6) (first : (R x).card ≤ 7) (second : (R y).card ≤ 6)
    (light : ∀z,z≠x → z≠y → (R z).card ≤ 2)
    (rest : ∀z,z≠x → z≠y → 2≤(R z).card → z∈T) :
    Placed R (univ.filter (fun z=>2≤(R z).card)) := by
  let U := (T.erase x).erase y
  let ids := x::y::U.toList
  have missX : x∉U := fun h=> (ne_of_mem_erase (mem_of_mem_erase h)) rfl
  have missY : y∉U := Finset.notMem_erase _ _
  have nd : ids.Nodup := by simp [ids, distinct, missX, missY, U.nodup_toList]
  have uc : U.card ≤ 6 := (card_le_card ((erase_subset _ _).trans (erase_subset _ _))).trans smallT
  have costs := tail_safe (U.toList.map fun z=>(R z).card) ((R x).card+(R y).card)
    (by intro a ha; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
        exact light z (fun e=>missX (e ▸ mem_toList.mp hz)) (fun e=>missY (e ▸ mem_toList.mp hz)))
    (by simp only [List.length_map,length_toList]; omega)
  have xy : (R y).card*(R x).card<48 := (Nat.mul_le_mul second first).trans_lt (by decide)
  have budget : safe 0 (ids.map (fun z=>(R z).card))=true := by
    simpa [ids,safe,xy] using costs
  obtain ⟨h,apart⟩ := from_shared R univ 48 (by simp) ids nd
    (fun _ _=>subset_univ _) (safe_implies_shared _ [] _ budget)
  have inc (z : K) (hz : z∈univ.filter (fun i=>2≤(R i).card)) : z∈ids.toFinset := by
    by_cases a : z=x
    · simp [ids,a]
    by_cases b : z=y
    · simp [ids,b]
    have hit := rest z a b (mem_filter.mp hz).2
    simp [ids,U,a,b,hit]
  exact ⟨h,fun i hi j hj=>apart i (inc i hi) j (inc j hj)⟩

private theorem shift_hit (A : Finset K) (y t : K) : y∈shift A t ↔ y-t∈A := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := mem_map.mp h
    change a+t=y at e
    simpa [←e] using ha
  · intro h
    exact mem_map.mpr ⟨y-t,h,sub_add_cancel _ _⟩

/-- Retune two light columns separately to remove one mark from each heavy row. -/
theorem repair (A : K→Finset K) (v : K→K) (x y c d : K)
    (xy : x≠y) (cd : c≠d) (cx : c∈row A univ v x) (dy : d∈row A univ v y)
    (ca : (A c).card ≤ 3) (da : (A d).card ≤ 3)
    (bigX : load A v x ≤ 8) (bigY : load A v y ≤ 7)
    (other : ∀z,z≠x → z≠y → load A v z ≤ 1) :
    ∃w : K→K, Placed (row A univ w) (univ.filter (fun z=>2 ≤ load A w z)) := by
  classical
  let E : Finset K := {x,y}
  have size : E.card ≤ 2 := by simp [E,xy]
  obtain ⟨p,clean⟩ := find_offset (A c) E ((Nat.mul_le_mul size ca).trans_lt (by decide))
  let P := shift (A c) p
  have pc : P.card ≤ 3 := by simpa [P,shift] using ca
  have both : (E∪P).card ≤ 5 := (card_union_le _ _).trans (by omega)
  obtain ⟨q,clear⟩ := find_offset (A d) (E∪P) ((Nat.mul_le_mul both da).trans_lt (by decide))
  let Q := shift (A d) q
  have qc : Q.card ≤ 3 := by simpa [Q,shift] using da
  let a := Function.update v c p
  let b := Function.update a d q
  have upd (z : K) : load A a z=base A v c z + if z∈P then 1 else 0 := by
    rw [show load A a z=_ from row_update A v c p z]
    by_cases h : z∈P
    · simp only [if_pos h,if_pos ((shift_hit _ _ _).mp h)]
    · simp only [if_neg h,if_neg (fun hh=>h ((shift_hit _ _ _).mpr hh))]
  have upd' (z : K) : load A b z=base A a d z + if z∈Q then 1 else 0 := by
    rw [show load A b z=_ from row_update A a d q z]
    by_cases h : z∈Q
    · simp only [if_pos h,if_pos ((shift_hit _ _ _).mp h)]
    · simp only [if_neg h,if_neg (fun hh=>h ((shift_hit _ _ _).mpr hh))]
  have remove (w : K→K) (i z : K) : base A w i z ≤ load A w z :=
    card_le_card (erase_subset _ _)
  have strict (w : K→K) (i z : K) (hit : i∈row A univ w z) : base A w i z < load A w z :=
    card_lt_card (erase_ssubset hit)
  have atE (z : K) (hz : z∈E) : z∉P ∧ z∉Q :=
    ⟨fun h=>disjoint_left.mp clean hz h,fun h=>disjoint_left.mp clear (mem_union_left _ hz) h⟩
  have xc := atE x (by simp [E])
  have yc := atE y (by simp [E])
  have dy' : d∈row A univ a y := by
    simpa [row, a, Function.update_of_ne cd.symm] using dy
  have xsmall : load A b x ≤ 7 := by
    have one := strict v c x cx
    have two := remove a d x
    have sa := upd x; have sb := upd' x
    simp only [if_neg xc.1,if_neg xc.2,Nat.add_zero] at sa sb
    omega
  have ysmall : load A b y ≤ 6 := by
    have one := remove v c y
    have two := strict a d y dy'
    have sa := upd y; have sb := upd' y
    simp only [if_neg yc.1,if_neg yc.2,Nat.add_zero] at sa sb
    omega
  have limits (z : K) (nx : z≠x) (ny : z≠y) :
      load A b z ≤ 2 ∧ (2 ≤ load A b z → z∈P∪Q) := by
    have bound := other z nx ny
    have one := remove v c z
    have two := remove a d z
    have sa := upd z; have sb := upd' z
    by_cases hp : z∈P
    · have hq : z∉Q := fun hc=>disjoint_left.mp clear (mem_union_right _ hp) hc
      simp only [if_pos hp,if_neg hq,Nat.add_zero] at sa sb
      exact ⟨by omega,fun _=>mem_union_left _ hp⟩
    by_cases hq : z∈Q
    · simp only [if_neg hp,if_pos hq,Nat.add_zero] at sa sb
      exact ⟨by omega,fun _=>mem_union_right _ hq⟩
    simp only [if_neg hp,if_neg hq,Nat.add_zero] at sa sb
    exact ⟨by omega,by omega⟩
  exact ⟨b,horizontal _ x y xy (P∪Q) ((card_union_le _ _).trans (by omega)) xsmall ysmall
    (fun z h h'=> (limits z h h').1) (fun z h h'=>(limits z h h').2)⟩

end ToroidalSide48Repair

namespace ToroidalSide48Profiles
/-- Horizontally packable cases that descending greedy placement can miss. -/
def specials : List (ℕ × List ℕ) := [(48,[4,4,4,4]),
  (48,[2,2,2,2,2,2,2,2,2,2,2,2,2]),
  (48,[4,4,4,4,2]),
  (48,[4,3,3,3,3,3]),
  (6,[5,4,4,4]),
  (7,[6,5,5])]
def packed (w : ℕ) (r : List ℕ) : Bool :=
  specials.any fun p => decide (w ≤ p.1 ∧ r=p.2)
end ToroidalSide48Profiles

namespace ToroidalSide48Numeric
open ToroidalSide48Profiles

def target (w : ℕ) (r : List ℕ) : Bool :=
  safe 0 r || decide (w < r.headD 0) || shared w [] r || packed w r

structure Plan where
  id : ℕ
  width : ℕ
  rows : List ℕ
  watch : List ℕ
  limits : List (ℕ×ℕ)
  deriving DecidableEq, Repr

def Plan.sizes (p : Plan) := p.limits.map Prod.fst
def Plan.limit (p : Plan) (s : ℕ) := (p.limits.lookup s).getD 0
def Plan.demand (p : Plan) := (p.watch.map fun k => k*p.rows.count k).sum

def plans : List Plan := [
  ⟨0,8,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3),(20,3),(21,3),(22,3),(24,3)]⟩,
  ⟨1,9,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3),(20,3),(21,3),(22,3),(24,3)]⟩,
  ⟨2,10,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3),(20,3),(21,3),(22,3),(24,3)]⟩,
  ⟨3,11,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3),(20,3),(22,3),(24,3)]⟩,
  ⟨4,12,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(20,3),(22,3),(24,3)]⟩,
  ⟨5,12,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,2),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2),(17,2),(18,2),(20,2),(22,2),(24,2)]⟩,
  ⟨6,13,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(18,3),(20,3),(22,3),(24,3)]⟩,
  ⟨7,13,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,1),(10,2),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2),(18,2),(20,2),(22,2),(24,2)]⟩,
  ⟨8,13,[8,6],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(18,1),(20,1),(22,1),(24,1)]⟩,
  ⟨9,14,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,1),(10,3),(11,3),(12,3),(14,3),(16,3),(18,3),(20,3),(22,3)]⟩,
  ⟨10,14,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,1),(10,2),(11,2),(12,2),(14,2),(16,2),(18,2),(20,2),(22,2)]⟩,
  ⟨11,14,[8,6],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,1),(10,1),(11,1),(12,1),(14,1),(16,1),(18,1),(20,1),(22,1)]⟩,
  ⟨12,15,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,1),(10,3),(12,3),(14,3),(16,3),(18,3),(20,3)]⟩,
  ⟨13,15,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,1),(10,2),(12,2),(14,2),(16,2),(18,2),(20,2)]⟩,
  ⟨14,15,[8,6],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,1),(10,1),(12,1),(14,1),(16,1),(18,1),(20,1)]⟩,
  ⟨15,16,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(8,1),(10,3),(12,3),(14,3),(16,3),(18,3)]⟩,
  ⟨16,16,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(8,0),(10,2),(12,2),(14,2),(16,2),(18,2)]⟩,
  ⟨17,16,[8,6],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(8,0),(10,1),(12,1),(14,1),(16,1),(18,1)]⟩,
  ⟨18,17,[5,5,5],[5],[(2,0),(3,0),(4,0),(6,0),(8,1),(10,3),(12,3),(14,3),(16,3)]⟩,
  ⟨19,17,[7,7],[7],[(2,0),(3,0),(4,0),(6,0),(8,0),(10,2),(12,2),(14,2),(16,2)]⟩,
  ⟨20,17,[8,6],[8],[(2,0),(3,0),(4,0),(6,0),(8,0),(10,1),(12,1),(14,1),(16,1)]⟩,
  ⟨21,18,[5,5,5],[5],[(2,0),(4,0),(6,0),(8,1),(10,3),(12,3),(14,3)]⟩,
  ⟨22,18,[7,7],[7],[(2,0),(4,0),(6,0),(8,0),(10,2),(12,2),(14,2)]⟩,
  ⟨23,18,[8,6],[8],[(2,0),(4,0),(6,0),(8,0),(10,1),(12,1),(14,1)]⟩,
  ⟨24,19,[5,5,5],[5],[(2,0),(4,0),(6,0),(8,1),(10,3),(12,3)]⟩,
  ⟨25,19,[7,7],[7],[(2,0),(4,0),(6,0),(8,0),(10,2),(12,2)]⟩,
  ⟨26,19,[8,6],[8],[(2,0),(4,0),(6,0),(8,0),(10,1),(12,1)]⟩,
  ⟨27,20,[5,5,5],[5],[(2,0),(4,0),(6,0),(8,1),(10,3)]⟩,
  ⟨28,20,[7,7],[7],[(2,0),(4,0),(6,0),(8,0),(10,2)]⟩,
  ⟨29,20,[8,6],[8],[(2,0),(4,0),(6,0),(8,0),(10,1)]⟩,
  ⟨30,21,[5,5,5],[5],[(2,0),(4,0),(6,0),(8,1)]⟩,
  ⟨31,21,[7,7],[7],[(2,0),(4,0),(6,0),(8,0)]⟩,
  ⟨32,21,[8,6],[8],[(2,0),(4,0),(6,0),(8,0)]⟩,
  ⟨33,22,[5,5,5],[5],[(2,0),(4,0),(6,0)]⟩,
  ⟨34,22,[7,7],[7],[(2,0),(4,0),(6,0)]⟩,
  ⟨35,22,[8,6],[8],[(2,0),(4,0),(6,0)]⟩,
  ⟨36,23,[5,5,5],[5],[(2,0),(4,0)]⟩,
  ⟨37,23,[7,7],[7],[(2,0),(4,0)]⟩,
  ⟨38,23,[8,6],[8],[(2,0),(4,0)]⟩,
  ⟨39,24,[5,5,5],[5],[(2,0)]⟩,
  ⟨40,24,[7,7],[7],[(2,0)]⟩,
  ⟨41,24,[8,6],[8],[(2,0)]⟩,
  ⟨42,7,[5,4,4,4],[4,5],[(2,0),(3,1),(4,1),(5,1),(6,1),(7,1),(8,1),(9,3),(10,3),(11,4),(12,4),(13,4),(14,4),(15,4),(16,4),(17,4),(18,4),(19,4),(20,4),(21,4)]⟩,
  ⟨43,8,[5,4,4,4],[4,4,5],[(2,0),(3,1),(4,1),(5,1),(6,2),(7,3),(8,3),(9,6),(10,6),(11,7),(12,7),(13,7),(14,7),(15,7),(16,7),(17,7),(18,7),(19,7)]⟩,
  ⟨44,8,[5,5,5,2],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,3),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3)]⟩,
  ⟨45,8,[6,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,2),(10,2),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2),(17,2),(18,2),(19,2)]⟩,
  ⟨46,8,[8,7],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(17,1),(18,1),(19,1)]⟩,
  ⟨47,9,[5,4,4,4],[4,5],[(2,0),(3,1),(4,1),(5,1),(6,1),(7,2),(8,2),(9,3),(10,3),(11,4),(12,4),(13,4),(14,4),(15,4),(16,4),(17,4),(18,4)]⟩,
  ⟨48,9,[5,5,5,2],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,3),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3)]⟩,
  ⟨49,9,[6,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,2),(10,2),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2),(17,2),(18,2)]⟩,
  ⟨50,9,[6,6,4],[4,6],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,2),(8,2),(9,2),(10,2),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3)]⟩,
  ⟨51,9,[8,7],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(17,1),(18,1)]⟩,
  ⟨52,9,[9,6],[9],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(17,1),(18,1)]⟩,
  ⟨53,10,[5,4,4,4],[4],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,3),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(18,3)]⟩,
  ⟨54,10,[5,5,5,2],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,3),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(18,3)]⟩,
  ⟨55,10,[6,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,2),(10,2),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2),(18,2)]⟩,
  ⟨56,10,[6,6,4],[6],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,2),(8,2),(9,2),(10,2),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2),(18,2)]⟩,
  ⟨57,10,[7,5,4],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(18,1)]⟩,
  ⟨58,10,[8,7],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(18,1)]⟩,
  ⟨59,10,[9,6],[9],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(18,1)]⟩,
  ⟨60,11,[5,4,4,4],[4],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,3),(10,3),(11,3),(12,3),(15,3),(16,3),(18,3)]⟩,
  ⟨61,11,[5,5,5,2],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,3),(10,3),(11,3),(12,3),(15,3),(16,3),(18,3)]⟩,
  ⟨62,11,[6,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,2),(10,2),(11,2),(12,2),(15,2),(16,2),(18,2)]⟩,
  ⟨63,11,[6,6,4],[6],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,2),(8,2),(9,2),(10,2),(11,2),(12,2),(15,2),(16,2),(18,2)]⟩,
  ⟨64,11,[7,5,4],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),(15,1),(16,1),(18,1)]⟩,
  ⟨65,11,[8,4,4],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),(15,1),(16,1),(18,1)]⟩,
  ⟨66,11,[8,7],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1),(12,1),(15,1),(16,1),(18,1)]⟩,
  ⟨67,11,[9,6],[9],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1),(12,1),(15,1),(16,1),(18,1)]⟩,
  ⟨68,12,[5,4,4,4],[4],[(2,0),(3,0),(4,0),(5,0),(6,1),(8,1),(9,3),(12,3),(15,3),(16,3)]⟩,
  ⟨69,12,[5,5,5,2],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(8,1),(9,3),(12,3),(15,3),(16,3)]⟩,
  ⟨70,12,[6,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(8,1),(9,2),(12,2),(15,2),(16,2)]⟩,
  ⟨71,12,[6,6,4],[6],[(2,0),(3,0),(4,0),(5,0),(6,0),(8,2),(9,2),(12,2),(15,2),(16,2)]⟩,
  ⟨72,12,[7,5,4],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(8,1),(9,1),(12,1),(15,1),(16,1)]⟩,
  ⟨73,12,[7,7,2],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(8,0),(9,2),(12,2),(15,2),(16,2)]⟩,
  ⟨74,12,[8,4,4],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(8,1),(9,1),(12,1),(15,1),(16,1)]⟩,
  ⟨75,12,[8,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(8,1),(9,1),(12,1),(15,1),(16,1)]⟩,
  ⟨76,12,[9,6],[9],[(2,0),(3,0),(4,0),(5,0),(6,0),(8,1),(9,1),(12,1),(15,1),(16,1)]⟩,
  ⟨77,12,[10,5],[10],[(2,0),(3,0),(4,0),(5,0),(6,0),(8,1),(9,1),(12,1),(15,1),(16,1)]⟩,
  ⟨78,13,[5,4,4,4],[4],[(2,0),(3,0),(4,0),(6,1),(9,3),(12,3)]⟩,
  ⟨79,13,[5,5,5,2],[5],[(2,0),(3,0),(4,0),(6,1),(9,3),(12,3)]⟩,
  ⟨80,13,[6,5,5],[5],[(2,0),(3,0),(4,0),(6,0),(9,2),(12,2)]⟩,
  ⟨81,13,[6,6,4],[6],[(2,0),(3,0),(4,0),(6,0),(9,2),(12,2)]⟩,
  ⟨82,13,[7,5,4],[7],[(2,0),(3,0),(4,0),(6,0),(9,1),(12,1)]⟩,
  ⟨83,13,[7,7,2],[7],[(2,0),(3,0),(4,0),(6,0),(9,2),(12,2)]⟩,
  ⟨84,13,[8,4,4],[8],[(2,0),(3,0),(4,0),(6,0),(9,1),(12,1)]⟩,
  ⟨85,13,[8,6,2],[8],[(2,0),(3,0),(4,0),(6,0),(9,1),(12,1)]⟩,
  ⟨86,13,[8,7],[7,8],[(2,1),(3,1),(4,1),(6,1),(9,2),(12,2)]⟩,
  ⟨87,13,[9,6],[6],[(2,0),(3,0),(4,0),(6,0),(9,1),(12,1)]⟩,
  ⟨88,13,[10,5],[10],[(2,0),(3,0),(4,0),(6,0),(9,1),(12,1)]⟩,
  ⟨89,14,[5,4,4,4],[4],[(3,0),(6,1),(9,3)]⟩,
  ⟨90,14,[5,5,5,2],[5],[(3,0),(6,1),(9,3)]⟩,
  ⟨91,14,[6,5,5],[5],[(3,0),(6,0),(9,2)]⟩,
  ⟨92,14,[6,6,4],[6],[(3,0),(6,0),(9,2)]⟩,
  ⟨93,14,[7,5,4],[7],[(3,0),(6,0),(9,1)]⟩,
  ⟨94,14,[7,7,2],[7],[(3,0),(6,0),(9,2)]⟩,
  ⟨95,14,[8,4,4],[8],[(3,0),(6,0),(9,1)]⟩,
  ⟨96,14,[8,6,2],[8],[(3,0),(6,0),(9,1)]⟩,
  ⟨97,14,[8,7],[7,8],[(3,1),(6,1)]⟩,
  ⟨98,14,[9,6],[6],[(3,0),(6,0),(9,1)]⟩,
  ⟨99,14,[10,5],[10],[(3,0),(6,0),(9,1)]⟩,
  ⟨100,15,[5,4,4,4],[4],[(3,0),(6,1)]⟩,
  ⟨101,15,[5,5,5,2],[5],[(3,0),(6,1)]⟩,
  ⟨102,15,[6,5,5],[5],[(3,0),(6,0)]⟩,
  ⟨103,15,[6,6,4],[6],[(3,0),(6,0)]⟩,
  ⟨104,15,[7,5,4],[7],[(3,0),(6,0)]⟩,
  ⟨105,15,[7,7,2],[7],[(3,0),(6,0)]⟩,
  ⟨106,15,[8,4,4],[8],[(3,0),(6,0)]⟩,
  ⟨107,15,[8,6,2],[8],[(3,0),(6,0)]⟩,
  ⟨108,15,[9,6],[6],[(3,0),(6,0)]⟩,
  ⟨109,15,[10,5],[10],[(3,0),(6,0)]⟩,
  ⟨110,16,[5,4,4,4],[4],[(3,0)]⟩,
  ⟨111,16,[5,5,5,2],[5],[(3,0)]⟩,
  ⟨112,16,[6,5,5],[5],[(3,0)]⟩,
  ⟨113,16,[6,6,4],[6],[(3,0)]⟩,
  ⟨114,16,[7,5,4],[7],[(3,0)]⟩,
  ⟨115,16,[7,7,2],[7],[(3,0)]⟩,
  ⟨116,16,[8,4,4],[8],[(3,0)]⟩,
  ⟨117,16,[8,6,2],[8],[(3,0)]⟩,
  ⟨118,16,[9,6],[6],[(3,0)]⟩,
  ⟨119,16,[10,5],[10],[(3,0)]⟩]

theorem plan_rows (p : Plan) (hp : p∈plans) : p.rows≠[] ∧ (∀k∈p.watch, 2 ≤ k) := by
  have all : plans.all (fun q => decide (q.rows≠[] ∧ ∀k∈q.watch,2 ≤ k))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p hp)

private def hints : ℕ → List ((ℕ×ℕ)×List ℕ×ℕ)
  | 0 => [((2,1),[4],1),((3,1),[4],2),((3,2),[4],1),((4,1),[4],2),((4,2),[4],1),((5,1),[4],3),((5,2),[4],1),((5,3),[4],1),((6,1),[4],4),((6,2),[4],2),((6,3),[4],1),((7,1),[4],4),((7,2),[4],2),((7,3),[4],1),((8,1),[4],5),((8,2),[4],2),((8,3),[4],1),((9,2),[4],3),((9,3),[4],2)]
  | 1 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],3),((9,3),[4],2)]
  | 2 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],3),((9,3),[4],2)]
  | 3 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],3),((9,3),[4],2)]
  | 4 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],3),((9,3),[4],2)]
  | 5 => [((2,1),[6],1),((3,1),[6],2),((3,2),[6],1),((4,1),[6],2),((4,2),[6],1),((5,1),[6],3),((5,2),[6],1),((6,1),[6],4),((6,2),[6],2),((7,1),[6],4),((7,2),[6],2),((8,1),[6],5),((8,2),[6],2),((9,1),[6],6),((9,2),[6],3)]
  | 6 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],3),((9,3),[4],2)]
  | 7 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((7,1),[6,7],5),((7,2),[6],2),((8,1),[6,7],6),((8,2),[6],2),((9,2),[6],3)]
  | 8 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((5,1),[6,7],3),((5,257),[5],2),((6,1),[6,7],4),((6,257),[5],3),((7,1),[6,7],5),((7,257),[5],3),((8,1),[6,7],6),((8,257),[5],4)]
  | 9 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],3),((9,3),[4],2)]
  | 10 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((7,1),[6,7],5),((7,2),[6],2),((8,1),[6,7],6),((8,2),[6],2),((9,2),[6],3)]
  | 11 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((5,1),[6,7],3),((5,257),[5],2),((6,1),[6,7],4),((6,257),[5],3),((7,1),[6,7],5),((7,257),[5],3),((8,1),[6,7],6),((8,257),[5],4)]
  | 12 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],3),((9,3),[4],2)]
  | 13 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((7,1),[6,7],5),((7,2),[6],2),((8,1),[6,7],6),((8,2),[6],2),((9,2),[6],3)]
  | 14 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((5,1),[6,7],3),((5,257),[5],2),((6,1),[6,7],4),((6,257),[5],3),((7,1),[6,7],5),((7,257),[5],3),((8,1),[6,7],6),((8,257),[5],4)]
  | 15 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((8,2),[4],2),((8,3),[4],1)]
  | 16 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((8,1),[6,7],6),((8,2),[6],2)]
  | 17 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((5,1),[6,7],3),((5,257),[5],2),((6,1),[6,7],4),((6,257),[5],3),((8,1),[6,7],6),((8,257),[5],4)]
  | 18 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((8,2),[4],2),((8,3),[4],1)]
  | 19 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((8,1),[6,7],6),((8,2),[6],2)]
  | 20 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((6,1),[6,7],4),((6,257),[5],3),((8,1),[6,7],6),((8,257),[5],4)]
  | 21 => [((2,1),[4],1),((4,1),[4,5],3),((4,2),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((8,2),[4],2),((8,3),[4],1)]
  | 22 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((8,1),[6,7],6),((8,2),[6],2)]
  | 23 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,257),[5],1),((6,1),[6,7],4),((6,257),[5],3),((8,1),[6,7],6),((8,257),[5],4)]
  | 24 => [((2,1),[4],1),((4,1),[4,5],3),((4,2),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((8,2),[4],2),((8,3),[4],1)]
  | 25 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((8,1),[6,7],6),((8,2),[6],2)]
  | 26 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,257),[5],1),((6,1),[6,7],4),((6,257),[5],3),((8,1),[6,7],6),((8,257),[5],4)]
  | 27 => [((2,1),[4],1),((4,1),[4,5],3),((4,2),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((8,2),[4],2),((8,3),[4],1)]
  | 28 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((8,1),[6,7],6),((8,2),[6],2)]
  | 29 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,257),[5],1),((6,1),[6,7],4),((6,257),[5],3),((8,1),[6,7],6),((8,257),[5],4)]
  | 30 => [((2,1),[4],1),((4,1),[4,5],3),((4,2),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((8,2),[4],2),((8,3),[4],1)]
  | 31 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((8,1),[6,7],6),((8,2),[6],2)]
  | 32 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,257),[5],1),((6,1),[6,7],4),((6,257),[5],3),((8,1),[6,7],6),((8,257),[5],4)]
  | 33 => [((2,1),[4],1),((4,1),[4,5],3),((4,2),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1)]
  | 34 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,2),[6],1),((6,1),[6,7],4),((6,2),[6],2)]
  | 35 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,257),[5],1),((6,1),[6,7],4),((6,257),[5],3)]
  | 36 => [((2,1),[4],1),((4,1),[4,5],3),((4,2),[4],1)]
  | 37 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,2),[6],1)]
  | 38 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,257),[5],1)]
  | 39 => [((2,1),[4],1)]
  | 40 => [((2,1),[6,7],1)]
  | 41 => [((2,1),[6,7],1)]
  | 42 => [((2,1),[4],1),((2,16),[3],1),((3,17),[3],1),((3,32),[3],1),((4,17),[3],1),((4,32),[3],1),((5,17),[3],2),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((6,17),[3],3),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((7,17),[3],3),((7,32),[3],2),((7,33),[3],1),((7,48),[3],1),((7,49),[3],1),((8,17),[3],4),((8,32),[3],2),((8,33),[3],2),((8,48),[3],1),((8,49),[3],1),((9,49),[3],1),((10,49),[3],1)]
  | 43 => [((2,1),[4],1),((2,16),[3],1),((3,16),[3,4],2),((3,17),[3],1),((3,32),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,16),[3,4],4),((5,17),[3,4],1),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((6,17),[3,4],2),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((7,32),[3],2),((7,33),[3],1),((7,48),[3],1),((7,49),[3],1),((8,32),[3],2),((8,33),[3],2),((8,48),[3],1),((8,49),[3],1),((9,49),[3],1),((10,49),[3],1)]
  | 44 => [((2,1),[4],1),((3,1),[4],2),((3,2),[4],1),((3,4097),[4],1),((4,1),[4],2),((4,2),[4],1),((4,4097),[4],1),((5,1),[2,4],3),((5,2),[4],1),((5,3),[4],1),((5,4097),[4],2),((5,4098),[4],1),((6,1),[2,4],4),((6,2),[4],2),((6,3),[4],1),((6,4097),[4],3),((6,4098),[4],1),((6,4099),[4],1),((7,2),[4],2),((7,3),[4],1),((7,4098),[4],1),((7,4099),[4],1),((8,2),[4],2),((8,3),[4],1),((8,4098),[4],2),((8,4099),[4],1)]
  | 45 => [((2,16),[4],1),((3,16),[4,5],2),((3,17),[4],1),((3,32),[4],1),((4,16),[4,5],3),((4,17),[4],1),((4,32),[4],1),((5,16),[4,5],3),((5,17),[4],2),((5,32),[4],1),((5,33),[4],1),((6,16),[4,5],4),((6,17),[4],3),((6,32),[4],2),((6,33),[4],1),((7,16),[4,5],5),((7,17),[4],3),((7,32),[4],2),((7,33),[4],1),((8,32),[4],2),((8,33),[4],2)]
  | 46 => [((2,1),[7],1),((3,1),[7],2),((3,17),[6],1),((4,1),[7],3),((4,17),[6],1),((5,1),[7],3),((5,17),[6],2),((6,1),[7],4),((6,17),[6],3),((7,1),[7],5),((7,17),[6],3)]
  | 47 => [((2,1),[4],1),((2,16),[3],1),((3,17),[3],1),((3,32),[3],1),((4,17),[3],1),((4,32),[3],1),((5,17),[3,4],1),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((6,17),[3,4],2),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((7,33),[3],1),((7,48),[3],1),((7,49),[3],1),((8,33),[3],2),((8,48),[3],1),((8,49),[3],1),((9,49),[3],1),((10,49),[3],1)]
  | 48 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((3,4097),[4,5],1),((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],2),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((5,4097),[4,5],2),((5,4098),[4],1),((6,2),[4],2),((6,3),[4],1),((6,4098),[4],1),((6,4099),[4],1),((7,2),[4],2),((7,3),[4],1),((7,4098),[4],1),((7,4099),[4],1),((8,2),[4],2),((8,3),[4],1),((8,4098),[4],2),((8,4099),[4],1)]
  | 49 => [((2,16),[4,5],1),((3,16),[4,5],2),((3,17),[4,5],1),((3,32),[4],1),((4,16),[4,5],3),((4,17),[4,5],2),((4,32),[4],1),((5,16),[4,5],3),((5,17),[4,5],2),((5,32),[4],1),((5,33),[4],1),((6,16),[4,5],4),((6,17),[4,5],4),((6,32),[4],2),((6,33),[4],1),((7,32),[4],2),((7,33),[4],1),((8,32),[4],2),((8,33),[4],2)]
  | 50 => [((2,1),[4,5],1),((2,256),[3],1),((3,1),[4,5],2),((3,2),[4,5],1),((3,256),[3],2),((3,257),[3],1),((4,1),[4,5],3),((4,2),[4,5],2),((4,256),[3],2),((4,257),[3],1),((5,1),[4,5],3),((5,2),[4,5],2),((5,256),[3],3),((5,257),[3],2),((5,258),[3],1),((6,1),[4,5],4),((6,2),[4,5],4),((6,256),[3],4),((6,257),[3],3),((6,258),[3],2),((7,258),[3],2),((8,258),[3],3),((9,258),[3],4),((10,258),[3],4)]
  | 51 => [((2,1),[7],1),((3,1),[7],2),((3,17),[6],1),((4,1),[7],3),((4,17),[6],1),((5,1),[7],3),((5,17),[6],2),((6,1),[7],4),((6,17),[6],3),((7,1),[7],5),((7,17),[6],3)]
  | 52 => [((2,1),[6,8],1),((3,1),[6,8],2),((3,4097),[5],1),((4,1),[6,8],3),((4,4097),[5],1),((5,1),[6,8],3),((5,4097),[5],2),((6,1),[6,8],4),((6,4097),[5],3),((7,1),[6,8],5),((7,4097),[5],3)]
  | 53 => [((2,16),[3],1),((3,16),[3,4],2),((3,17),[3],1),((3,32),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,16),[3,4],4),((5,17),[3,4],1),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((7,32),[3],2),((7,33),[3],1),((7,48),[3],1),((7,49),[3],1),((8,32),[3],2),((8,33),[3],2),((8,48),[3],1),((8,49),[3],1)]
  | 54 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((3,4097),[4,5],1),((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],2),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((5,4097),[4,5],2),((5,4098),[4],1),((6,2),[4],2),((6,3),[4],1),((6,4098),[4],1),((6,4099),[4],1),((7,2),[4],2),((7,3),[4],1),((7,4098),[4],1),((7,4099),[4],1),((8,2),[4],2),((8,3),[4],1),((8,4098),[4],2),((8,4099),[4],1)]
  | 55 => [((2,16),[4,5,6],1),((3,16),[4,5,6],2),((3,17),[4,5],1),((3,32),[4],1),((4,16),[4,5,6],3),((4,17),[4,5],2),((4,32),[4],1),((5,16),[4,5,6],4),((5,17),[4,5],2),((5,32),[4],2),((5,33),[4],1),((6,16),[4,5,6],5),((6,17),[4,5],4),((6,32),[4],3),((6,33),[4],1),((7,32),[4],4),((7,33),[4],1),((8,32),[4,6],2),((8,33),[4],2)]
  | 56 => [((2,1),[4,5,6],1),((3,1),[4,5,6],2),((3,2),[4,5],1),((3,257),[3],1),((4,1),[4,5,6],3),((4,2),[4,5],2),((4,257),[3],1),((5,1),[4,5,6],4),((5,2),[4,5],2),((5,257),[3],2),((5,258),[3],1),((6,1),[4,5,6],5),((6,2),[4,5],4),((6,257),[3],3),((6,258),[3],2)]
  | 57 => [((2,1),[4,5,6],1),((3,1),[4,5,6],2),((3,257),[4],1),((3,4097),[3],1),((4,1),[4,5,6],3),((4,257),[4],1),((4,4097),[3],1),((5,1),[4,5,6],4),((5,257),[4],2),((5,4097),[3],2),((5,4353),[3],1),((6,1),[4,5,6],5),((6,257),[4],3),((6,4097),[3],3),((6,4353),[3],2)]
  | 58 => [((2,1),[7],1),((3,1),[7],2),((3,17),[6],1),((4,1),[7],3),((4,17),[6],1),((5,1),[7],3),((5,17),[6],2),((6,1),[7],4),((6,17),[6],3),((7,1),[7],5),((7,17),[6],3)]
  | 59 => [((2,1),[6,8],1),((3,1),[6,8],2),((3,4097),[5],1),((4,1),[6,8],3),((4,4097),[5],1),((5,1),[6,8],3),((5,4097),[5],2),((6,1),[6,8],4),((6,4097),[5],3),((7,1),[6,8],5),((7,4097),[5],3)]
  | 60 => [((2,16),[3],1),((3,16),[3,4],2),((3,17),[3],1),((3,32),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,16),[3,4],4),((5,17),[3,4],1),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((7,32),[3],2),((7,33),[3],1),((7,48),[3],1),((7,49),[3],1),((8,32),[3],2),((8,33),[3],2),((8,48),[3],1),((8,49),[3],1)]
  | 61 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((3,4097),[4,5],1),((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],2),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((5,4097),[4,5],2),((5,4098),[4],1),((6,2),[4],2),((6,3),[4],1),((6,4098),[4],1),((6,4099),[4],1),((7,2),[4],2),((7,3),[4],1),((7,4098),[4],1),((7,4099),[4],1),((8,2),[4],2),((8,3),[4],1),((8,4098),[4],2),((8,4099),[4],1)]
  | 62 => [((2,16),[4,5,6],1),((3,16),[4,5,6],2),((3,17),[4,5],1),((3,32),[4],1),((4,16),[4,5,6],3),((4,17),[4,5],2),((4,32),[4],1),((5,16),[4,5,6],4),((5,17),[4,5],2),((5,32),[4],2),((5,33),[4],1),((6,16),[4,5,6],5),((6,17),[4,5],4),((6,32),[4],3),((6,33),[4],1),((7,32),[4],4),((7,33),[4],1),((8,32),[4,6],2),((8,33),[4],2)]
  | 63 => [((2,1),[4,5,6],1),((3,1),[4,5,6],2),((3,2),[4,5],1),((3,257),[3],1),((4,1),[4,5,6],3),((4,2),[4,5],2),((4,257),[3],1),((5,1),[4,5,6],4),((5,2),[4,5],2),((5,257),[3],2),((5,258),[3],1),((6,1),[4,5,6],5),((6,2),[4,5],4),((6,257),[3],3),((6,258),[3],2)]
  | 64 => [((2,1),[4,5,6],1),((3,1),[4,5,6],2),((3,257),[4],1),((3,4097),[3],1),((4,1),[4,5,6],3),((4,257),[4],1),((4,4097),[3],1),((5,1),[4,5,6],4),((5,257),[4],2),((5,4097),[3],2),((5,4353),[3],1),((6,1),[4,5,6],5),((6,257),[4],3),((6,4097),[3],3),((6,4353),[3],2)]
  | 65 => [((2,1),[4,7],1),((3,1),[4,7],2),((3,65537),[3],1),((4,1),[4,7],3),((4,65537),[3],1),((5,1),[4,7],4),((5,65537),[3],2),((5,131073),[3],1),((6,1),[4,7],5),((6,65537),[3],3),((6,131073),[3],1)]
  | 66 => [((2,1),[7],1),((3,1),[7],2),((3,17),[6],1),((4,1),[7],3),((4,17),[6],1),((5,1),[7],3),((5,17),[6],2),((6,1),[7],4),((6,17),[6],3),((7,1),[7],5),((7,17),[6],3)]
  | 67 => [((2,1),[6,8],1),((3,1),[6,8],2),((3,4097),[5],1),((4,1),[6,8],3),((4,4097),[5],1),((5,1),[6,8],3),((5,4097),[5],2),((6,1),[6,8],4),((6,4097),[5],3),((7,1),[6,8],5),((7,4097),[5],3)]
  | 68 => [((2,16),[3],1),((3,16),[3,4],2),((3,17),[3],1),((3,32),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,16),[3,4],4),((5,17),[3,4],1),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((8,32),[3],2),((8,33),[3],2),((8,48),[3],1),((8,49),[3],1)]
  | 69 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((3,4097),[4,5],1),((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],2),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((5,4097),[4,5],2),((5,4098),[4],1),((6,2),[4],2),((6,3),[4],1),((6,4098),[4],1),((6,4099),[4],1),((8,2),[4],2),((8,3),[4],1),((8,4098),[4],2),((8,4099),[4],1)]
  | 70 => [((2,16),[4,5,6],1),((3,16),[4,5,6],2),((3,17),[4,5],1),((3,32),[4],1),((4,16),[4,5,6],3),((4,17),[4,5],2),((4,32),[4],1),((5,16),[4,5,6],4),((5,17),[4,5],2),((5,32),[4],2),((5,33),[4],1),((6,16),[4,5,6],5),((6,17),[4,5],4),((6,32),[4],3),((6,33),[4],1),((8,32),[4,6],2),((8,33),[4],2)]
  | 71 => [((2,1),[4,5,6],1),((3,1),[4,5,6],2),((3,2),[4,5],1),((3,257),[3],1),((4,1),[4,5,6],3),((4,2),[4,5],2),((4,257),[3],1),((5,1),[4,5,6],4),((5,2),[4,5],2),((5,257),[3],2),((5,258),[3],1),((6,1),[4,5,6],5),((6,2),[4,5],4),((6,257),[3],3),((6,258),[3],2)]
  | 72 => [((2,1),[4,5,6],1),((3,1),[4,5,6],2),((3,257),[4],1),((3,4097),[3],1),((4,1),[4,5,6],3),((4,257),[4],1),((4,4097),[3],1),((5,1),[4,5,6],4),((5,257),[4],2),((5,4097),[3],2),((5,4353),[3],1),((6,1),[4,5,6],5),((6,257),[4],3),((6,4097),[3],3),((6,4353),[3],2)]
  | 73 => [((2,1),[6],1),((3,1),[6],2),((3,2),[6],1),((3,1048577),[6],1),((4,1),[6],2),((4,2),[6],1),((4,1048577),[6],1),((5,1),[6],3),((5,2),[6],1),((5,1048577),[6],2),((5,1048578),[6],1),((6,1),[6],4),((6,2),[6],2),((6,1048577),[6],3),((6,1048578),[6],1),((8,1),[6],5),((8,2),[6],2),((8,1048577),[6],4),((8,1048578),[6],2)]
  | 74 => [((2,1),[4,7],1),((3,1),[4,7],2),((3,65537),[3],1),((4,1),[4,7],3),((4,65537),[3],1),((5,1),[4,7],4),((5,65537),[3],2),((5,131073),[3],1),((6,1),[4,7],5),((6,65537),[3],3),((6,131073),[3],1)]
  | 75 => [((2,16),[6,8],1),((3,16),[6,8],2),((3,17),[6],1),((4,16),[6,8],3),((4,17),[6],1),((5,16),[6,8],3),((5,17),[6],2),((6,16),[6,8],4),((6,17),[6],3)]
  | 76 => [((2,1),[6,8],1),((3,1),[6,8],2),((3,4097),[5],1),((4,1),[6,8],3),((4,4097),[5],1),((5,1),[6,8],3),((5,4097),[5],2),((6,1),[6,8],4),((6,4097),[5],3)]
  | 77 => [((2,1),[5,9],1),((3,1),[5,9],2),((3,1048577),[4],1),((4,1),[5,9],3),((4,1048577),[4],1),((5,1),[5,9],3),((5,1048577),[4],2),((6,1),[5,9],4),((6,1048577),[4],3)]
  | 78 => [((2,16),[3],1),((3,16),[3,4],2),((3,17),[3],1),((3,32),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1)]
  | 79 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((3,4097),[4,5],1),((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],2),((6,2),[4],2),((6,3),[4],1),((6,4098),[4],1),((6,4099),[4],1)]
  | 80 => [((2,16),[4,5,6],1),((3,16),[4,5,6],2),((3,17),[4,5],1),((3,32),[4],1),((4,16),[4,5,6],3),((4,17),[4,5],2),((4,32),[4],1),((6,16),[4,5,6],5),((6,17),[4,5],4),((6,32),[4],3),((6,33),[4],1)]
  | 81 => [((2,1),[4,5,6],1),((3,1),[4,5,6],2),((3,2),[4,5],1),((3,257),[3],1),((4,1),[4,5,6],3),((4,2),[4,5],2),((4,257),[3],1),((6,1),[4,5,6],5),((6,2),[4,5],4),((6,257),[3],3),((6,258),[3],2)]
  | 82 => [((2,1),[4,5,6],1),((3,1),[4,5,6],2),((3,257),[4],1),((3,4097),[3],1),((4,1),[4,5,6],3),((4,257),[4],1),((4,4097),[3],1),((6,1),[4,5,6],5),((6,257),[4],3),((6,4097),[3],3),((6,4353),[3],2)]
  | 83 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((3,1048577),[6,7],1),((4,1),[6,7],3),((4,2),[6],1),((4,1048577),[6,7],1),((6,1),[6,7],4),((6,2),[6],2),((6,1048577),[6,7],3),((6,1048578),[6],1)]
  | 84 => [((2,1),[4,7],1),((3,1),[4,7],2),((3,65537),[3],1),((4,1),[4,7],3),((4,65537),[3],1),((6,1),[4,7],5),((6,65537),[3],3),((6,131073),[3],1)]
  | 85 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((3,16777217),[6,7],1),((4,1),[6,7],3),((4,257),[5],1),((4,16777217),[6,7],1),((6,1),[6,7],4),((6,257),[5],3),((6,16777217),[6,7],3),((6,16777473),[5],2)]
  | 86 => [((3,17),[6,7],1),((4,17),[6,7],1),((6,17),[6,7],3)]
  | 87 => [((2,4096),[5,9],1),((3,4096),[5,9],2),((3,4097),[5],1),((4,4096),[5,9],3),((4,4097),[5],1),((6,4096),[5,9],4),((6,4097),[5],3)]
  | 88 => [((2,1),[5,9],1),((3,1),[5,9],2),((3,1048577),[4],1),((4,1),[5,9],3),((4,1048577),[4],1),((6,1),[5,9],4),((6,1048577),[4],3)]
  | 89 => [((3,16),[3,4],2),((3,17),[3],1),((3,32),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1)]
  | 90 => [((3,1),[4,5],2),((3,2),[4],1),((3,4097),[4,5],1),((6,2),[4],2),((6,3),[4],1),((6,4098),[4],1),((6,4099),[4],1)]
  | 91 => [((3,16),[4,5,6],2),((3,17),[4,5],1),((3,32),[4],1),((6,16),[4,5,6],5),((6,17),[4,5],4),((6,32),[4],3),((6,33),[4],1)]
  | 92 => [((3,1),[4,5,6],2),((3,2),[4,5],1),((3,257),[3],1),((6,1),[4,5,6],5),((6,2),[4,5],4),((6,257),[3],3),((6,258),[3],2)]
  | 93 => [((3,1),[4,5,6],2),((3,257),[4],1),((3,4097),[3],1),((6,1),[4,5,6],5),((6,257),[4],3),((6,4097),[3],3),((6,4353),[3],2)]
  | 94 => [((3,1),[6,7],2),((3,2),[6],1),((3,1048577),[6,7],1),((6,1),[6,7],4),((6,2),[6],2),((6,1048577),[6,7],3),((6,1048578),[6],1)]
  | 95 => [((3,1),[4,7],2),((3,65537),[3],1),((6,1),[4,7],5),((6,65537),[3],3),((6,131073),[3],1)]
  | 96 => [((3,1),[6,7],2),((3,257),[5],1),((3,16777217),[6,7],1),((6,1),[6,7],4),((6,257),[5],3),((6,16777217),[6,7],3),((6,16777473),[5],2)]
  | 97 => [((3,17),[6,7],1),((6,17),[6,7],3)]
  | 98 => [((3,4096),[5,9],2),((3,4097),[5],1),((6,4096),[5,9],4),((6,4097),[5],3)]
  | 99 => [((3,1),[5,9],2),((3,1048577),[4],1),((6,1),[5,9],4),((6,1048577),[4],3)]
  | 100 => [((3,16),[3,4],2),((3,17),[3],1),((3,32),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1)]
  | 101 => [((3,1),[4,5],2),((3,2),[4],1),((3,4097),[4,5],1),((6,2),[4],2),((6,3),[4],1),((6,4098),[4],1),((6,4099),[4],1)]
  | 102 => [((3,16),[4,5,6],2),((3,17),[4,5],1),((3,32),[4],1),((6,16),[4,5,6],5),((6,17),[4,5],4),((6,32),[4],3),((6,33),[4],1)]
  | 103 => [((3,1),[4,5,6],2),((3,2),[4,5],1),((3,257),[3],1),((6,1),[4,5,6],5),((6,2),[4,5],4),((6,257),[3],3),((6,258),[3],2)]
  | 104 => [((3,1),[4,5,6],2),((3,257),[4],1),((3,4097),[3],1),((6,1),[4,5,6],5),((6,257),[4],3),((6,4097),[3],3),((6,4353),[3],2)]
  | 105 => [((3,1),[6,7],2),((3,2),[6],1),((3,1048577),[6,7],1),((6,1),[6,7],4),((6,2),[6],2),((6,1048577),[6,7],3),((6,1048578),[6],1)]
  | 106 => [((3,1),[4,7],2),((3,65537),[3],1),((6,1),[4,7],5),((6,65537),[3],3),((6,131073),[3],1)]
  | 107 => [((3,1),[6,7],2),((3,257),[5],1),((3,16777217),[6,7],1),((6,1),[6,7],4),((6,257),[5],3),((6,16777217),[6,7],3),((6,16777473),[5],2)]
  | 108 => [((3,4096),[5,9],2),((3,4097),[5],1),((6,4096),[5,9],4),((6,4097),[5],3)]
  | 109 => [((3,1),[5,9],2),((3,1048577),[4],1),((6,1),[5,9],4),((6,1048577),[4],3)]
  | 110 => [((3,16),[3,4],2),((3,17),[3],1),((3,32),[3],1)]
  | 111 => [((3,1),[4,5],2),((3,2),[4],1),((3,4097),[4,5],1)]
  | 112 => [((3,16),[4,5,6],2),((3,17),[4,5],1),((3,32),[4],1)]
  | 113 => [((3,1),[4,5,6],2),((3,2),[4,5],1),((3,257),[3],1)]
  | 114 => [((3,1),[4,5,6],2),((3,257),[4],1),((3,4097),[3],1)]
  | 115 => [((3,1),[6,7],2),((3,2),[6],1),((3,1048577),[6,7],1)]
  | 116 => [((3,1),[4,7],2),((3,65537),[3],1)]
  | 117 => [((3,1),[6,7],2),((3,257),[5],1),((3,16777217),[6,7],1)]
  | 118 => [((3,4096),[5,9],2),((3,4097),[5],1)]
  | 119 => [((3,1),[5,9],2),((3,1048577),[4],1)]
  | _ => []

/-- All bounded vectors, and bounded vectors with prescribed sum. -/
def box : List ℕ → List (List ℕ)
  | [] => [[]]
  | b::bs => (List.range (b+1)).flatMap (fun a => (box bs).map (a::·))

def vectors : List ℕ → ℕ → List (List ℕ)
  | [], t => if t=0 then [[]] else []
  | b::bs, t => (List.range (min b t+1)).flatMap (fun a =>
      (vectors bs (t-a)).map (a::·))

theorem mem_box_map {ι : Type*} (ks : List ι) (f g : ι → ℕ)
    (bounds : ∀ k∈ks, f k ≤ g k) : ks.map f ∈ box (ks.map g) := by
  induction ks with
  | nil => simp [box]
  | cons k ks ih =>
    simp only [List.map_cons,box,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨f k,by have := bounds k (by simp); omega,_,ih (fun j hj => bounds j (by simp [hj])),rfl⟩

theorem mem_vectors_map {ι : Type*} (ks : List ι) (f g : ι → ℕ)
    (bounds : ∀ k∈ks, f k ≤ g k) :
    ks.map f ∈ vectors (ks.map g) (ks.map f).sum := by
  induction ks with
  | nil => simp [vectors]
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,vectors,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨f k,by have := bounds k (by simp); omega,_,?_,rfl⟩
    simpa using ih (fun j hj => bounds j (by simp [hj]))

/-- Index 0 corresponds to old row size 2 in this list. -/
def body (r : List ℕ) := (List.range (r.headD 0-1)).map fun i => r.count (i+2)
def old (r : List ℕ) := [cost r,48-r.sum] ++ body r
def own (s : ℕ) (ix : List ℕ) := [0,s-ix.sum] ++ ix
def atLevels (ks v : List ℕ) := (ks.map (fun k => v.getD k 0)).sum

/-- The finite incidence conditions for one column in a placement with the most
occupied rows. The last two inequalities are the lower bounds on its singletons. -/
def eligible (p : Plan) (s : ℕ) (ix : List ℕ) : Prop :=
  ix.sum ≤ s ∧ s-ix.sum ≤ 48-p.rows.sum ∧ s-cost p.rows ≤ s-ix.sum ∧
  s*cost p.rows≤(48-s)*(s-ix.sum) ∧ p.limit s < atLevels p.watch (own s ix)
instance (p : Plan) (s : ℕ) (ix : List ℕ) : Decidable (eligible p s ix) := by unfold eligible; infer_instance

def base (r : List ℕ) (s : ℕ) (ix : List ℕ) :=
  let counts := old r
  let incident := own s ix
  (List.range counts.length).map fun k =>
    counts.getD k 0 - incident.getD k 0 + incident.getD (k+1) 0

def bounds (base : List ℕ) (sing : ℕ) := (List.range base.length).map fun k =>
  if k=0 then min sing (base.getD k 0) else base.getD k 0

def after (base h : List ℕ) := (List.range (base.length+1)).map fun k =>
  base.getD k 0 - h.getD k 0 + (if k=0 then 0 else h.getD (k-1) 0)

def shape (counts : List ℕ) := (List.range counts.length).reverse.flatMap fun k =>
  if 2 ≤ k then List.replicate (counts.getD k 0) k else []

def key (ix : List ℕ) := ix.foldl (fun a b => 16*a+b) 0
def witness (p : Plan) (s : ℕ) (ix : List ℕ) : List ℕ × ℕ :=
  let w := ((hints p.id).lookup (s,key ix)).getD ([],0)
  (w.1.dedup,w.2)

theorem witness_nodup (p : Plan) (s : ℕ) (ix : List ℕ) : (witness p s ix).1.Nodup :=
  List.nodup_dedup _

def score (s : ℕ) (B h M : List ℕ) (b : ℕ) : Prop :=
  s*(B.getD 0 0) + 48*b*atLevels M h ≤ 48*(h.getD 0 0) + s*b*atLevels M B
instance (s : ℕ) (B h M : List ℕ) (b : ℕ) : Decidable (score s B h M b) := by unfold score; infer_instance

private def localTest (p : Plan) (s : ℕ) := (box (body p.rows)).all fun ix =>
  if eligible p s ix then
    let B := base p.rows s ix
    let wb := witness p s ix
    (vectors (bounds B (s-ix.sum)) s).all fun h =>
      !decide (score s B h wb.1 wb.2) || target p.width (shape (after B h))
  else true

private def localPlanCheck (i : ℕ) : Bool :=
  (((getElem? plans i).getD ⟨0,0,[],[],[]⟩).sizes.all
      (localTest ((getElem? plans i).getD ⟨0,0,[],[],[]⟩)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase0 : localPlanCheck 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase1 : localPlanCheck 1=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase2 : localPlanCheck 2=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase3 : localPlanCheck 3=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase4 : localPlanCheck 4=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase5 : localPlanCheck 5=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase6 : localPlanCheck 6=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase7 : localPlanCheck 7=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase8 : localPlanCheck 8=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase9 : localPlanCheck 9=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase10 : localPlanCheck 10=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase11 : localPlanCheck 11=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase12 : localPlanCheck 12=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase13 : localPlanCheck 13=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase14 : localPlanCheck 14=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase15 : localPlanCheck 15=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase16 : localPlanCheck 16=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase17 : localPlanCheck 17=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase18 : localPlanCheck 18=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase19 : localPlanCheck 19=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase20 : localPlanCheck 20=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase21 : localPlanCheck 21=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase22 : localPlanCheck 22=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase23 : localPlanCheck 23=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase24 : localPlanCheck 24=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase25 : localPlanCheck 25=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase26 : localPlanCheck 26=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase27 : localPlanCheck 27=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase28 : localPlanCheck 28=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase29 : localPlanCheck 29=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase30 : localPlanCheck 30=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase31 : localPlanCheck 31=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase32 : localPlanCheck 32=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase33 : localPlanCheck 33=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase34 : localPlanCheck 34=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase35 : localPlanCheck 35=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase36 : localPlanCheck 36=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase37 : localPlanCheck 37=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase38 : localPlanCheck 38=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase39 : localPlanCheck 39=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase40 : localPlanCheck 40=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase41 : localPlanCheck 41=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase42 : localPlanCheck 42=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase43 : localPlanCheck 43=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase44 : localPlanCheck 44=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase45 : localPlanCheck 45=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase46 : localPlanCheck 46=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase47 : localPlanCheck 47=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase48 : localPlanCheck 48=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase49 : localPlanCheck 49=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase50 : localPlanCheck 50=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase51 : localPlanCheck 51=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase52 : localPlanCheck 52=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase53 : localPlanCheck 53=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase54 : localPlanCheck 54=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase55 : localPlanCheck 55=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase56 : localPlanCheck 56=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase57 : localPlanCheck 57=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase58 : localPlanCheck 58=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase59 : localPlanCheck 59=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase60 : localPlanCheck 60=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase61 : localPlanCheck 61=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase62 : localPlanCheck 62=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase63 : localPlanCheck 63=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase64 : localPlanCheck 64=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase65 : localPlanCheck 65=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase66 : localPlanCheck 66=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase67 : localPlanCheck 67=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase68 : localPlanCheck 68=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase69 : localPlanCheck 69=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase70 : localPlanCheck 70=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase71 : localPlanCheck 71=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase72 : localPlanCheck 72=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase73 : localPlanCheck 73=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase74 : localPlanCheck 74=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase75 : localPlanCheck 75=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase76 : localPlanCheck 76=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase77 : localPlanCheck 77=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase78 : localPlanCheck 78=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase79 : localPlanCheck 79=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase80 : localPlanCheck 80=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase81 : localPlanCheck 81=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase82 : localPlanCheck 82=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase83 : localPlanCheck 83=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase84 : localPlanCheck 84=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase85 : localPlanCheck 85=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase86 : localPlanCheck 86=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase87 : localPlanCheck 87=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase88 : localPlanCheck 88=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase89 : localPlanCheck 89=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase90 : localPlanCheck 90=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase91 : localPlanCheck 91=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase92 : localPlanCheck 92=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase93 : localPlanCheck 93=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase94 : localPlanCheck 94=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase95 : localPlanCheck 95=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase96 : localPlanCheck 96=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase97 : localPlanCheck 97=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase98 : localPlanCheck 98=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase99 : localPlanCheck 99=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase100 : localPlanCheck 100=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase101 : localPlanCheck 101=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase102 : localPlanCheck 102=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase103 : localPlanCheck 103=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase104 : localPlanCheck 104=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase105 : localPlanCheck 105=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase106 : localPlanCheck 106=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase107 : localPlanCheck 107=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase108 : localPlanCheck 108=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase109 : localPlanCheck 109=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase110 : localPlanCheck 110=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase111 : localPlanCheck 111=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase112 : localPlanCheck 112=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase113 : localPlanCheck 113=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase114 : localPlanCheck 114=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase115 : localPlanCheck 115=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase116 : localPlanCheck 116=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase117 : localPlanCheck 117=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase118 : localPlanCheck 118=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem planCase119 : localPlanCheck 119=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_one (i : ℕ) (hi : i<120) :
    (((getElem? plans i).getD ⟨0,0,[],[],[]⟩).sizes.all
      (localTest ((getElem? plans i).getD ⟨0,0,[],[],[]⟩)))=true := by
  change localPlanCheck i=true
  interval_cases i
  · exact planCase0
  · exact planCase1
  · exact planCase2
  · exact planCase3
  · exact planCase4
  · exact planCase5
  · exact planCase6
  · exact planCase7
  · exact planCase8
  · exact planCase9
  · exact planCase10
  · exact planCase11
  · exact planCase12
  · exact planCase13
  · exact planCase14
  · exact planCase15
  · exact planCase16
  · exact planCase17
  · exact planCase18
  · exact planCase19
  · exact planCase20
  · exact planCase21
  · exact planCase22
  · exact planCase23
  · exact planCase24
  · exact planCase25
  · exact planCase26
  · exact planCase27
  · exact planCase28
  · exact planCase29
  · exact planCase30
  · exact planCase31
  · exact planCase32
  · exact planCase33
  · exact planCase34
  · exact planCase35
  · exact planCase36
  · exact planCase37
  · exact planCase38
  · exact planCase39
  · exact planCase40
  · exact planCase41
  · exact planCase42
  · exact planCase43
  · exact planCase44
  · exact planCase45
  · exact planCase46
  · exact planCase47
  · exact planCase48
  · exact planCase49
  · exact planCase50
  · exact planCase51
  · exact planCase52
  · exact planCase53
  · exact planCase54
  · exact planCase55
  · exact planCase56
  · exact planCase57
  · exact planCase58
  · exact planCase59
  · exact planCase60
  · exact planCase61
  · exact planCase62
  · exact planCase63
  · exact planCase64
  · exact planCase65
  · exact planCase66
  · exact planCase67
  · exact planCase68
  · exact planCase69
  · exact planCase70
  · exact planCase71
  · exact planCase72
  · exact planCase73
  · exact planCase74
  · exact planCase75
  · exact planCase76
  · exact planCase77
  · exact planCase78
  · exact planCase79
  · exact planCase80
  · exact planCase81
  · exact planCase82
  · exact planCase83
  · exact planCase84
  · exact planCase85
  · exact planCase86
  · exact planCase87
  · exact planCase88
  · exact planCase89
  · exact planCase90
  · exact planCase91
  · exact planCase92
  · exact planCase93
  · exact planCase94
  · exact planCase95
  · exact planCase96
  · exact planCase97
  · exact planCase98
  · exact planCase99
  · exact planCase100
  · exact planCase101
  · exact planCase102
  · exact planCase103
  · exact planCase104
  · exact planCase105
  · exact planCase106
  · exact planCase107
  · exact planCase108
  · exact planCase109
  · exact planCase110
  · exact planCase111
  · exact planCase112
  · exact planCase113
  · exact planCase114
  · exact planCase115
  · exact planCase116
  · exact planCase117
  · exact planCase118
  · exact planCase119

private theorem local_checked : plans.all (fun p => p.sizes.all (localTest p))=true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hp
  have h := check_one i (by simpa [plans] using hi)
  simpa [List.getElem?_eq_getElem hi,eq] using h

theorem local_shift (p : Plan) (hp : p∈plans) (s : ℕ) (hs : s∈p.sizes)
    (ix : List ℕ) (allowed : ix∈box (body p.rows)) (enough : eligible p s ix) :
    let B := base p.rows s ix
    let wb := witness p s ix
    ∀ h∈vectors (bounds B (s-ix.sum)) s,
      score s B h wb.1 wb.2 → target p.width (shape (after B h))=true := by
  have ok := List.all_eq_true.mp local_checked p hp
  have test := List.all_eq_true.mp ok s hs
  have step := List.all_eq_true.mp test ix allowed
  simp only [if_pos enough] at step
  dsimp only
  intro h hmem hscore
  have t := List.all_eq_true.mp step h hmem
  simpa [hscore] using t

end ToroidalSide48Numeric

namespace ToroidalSide48Counts

/-- The bound on the number of empty rows after the listed column sizes. -/
def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s => e*(48-s)/48) 48
end ToroidalSide48Counts

namespace ToroidalSide48Numeric
open ToroidalSide48Counts ToroidalSide48Profiles

def Plan.fits (p : Plan) (c r : List ℕ) : Prop :=
  p.width=c.length ∧ p.rows=r ∧ (∀s∈c,s∈p.sizes) ∧ (c.map p.limit).sum < p.demand
instance (p : Plan) (c r : List ℕ) : Decidable (p.fits c r) := by unfold Plan.fits; infer_instance

end ToroidalSide48Numeric

namespace ToroidalSide48Numeric
open ToroidalSide48Counts ToroidalSide48Profiles

def groupPlans (f w : ℕ) := plans.filter (fun p => decide (p.width=w ∧ cost p.rows=f))

def accepts (p : Plan) (c : List ℕ) :=
  decide ((∀s∈c, s∈p.sizes) ∧ (c.map p.limit).sum < p.demand)

def capable (f w : ℕ) : Bool :=
  decide ((f=12 ∧ w ≤ 24) ∨ (f=13 ∧ w ≤ 14))

def shapes (f : ℕ) := if f=12 then twelve else thirteen

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
theorem rowTable :
    ([12,13].all fun f => (List.range 25).all fun w => !capable f w ||
      (shapes f).all fun r => target w r || (groupPlans f w).any (fun p => decide (p.rows=r)))=true := by
  decide +kernel

/-- Fixed-length sorted partitions. The next part cannot exceed the
remaining sum divided by the number of remaining parts. -/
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


def orderHints : ℕ → ℕ → List (List ℕ)
  | 12,8 => [[7,6,3,4,2,5,0,1],[7,0,6,5,1,2,3,4],[7,0,4,5,6,1,2,3],[7,0,1,2,3,4,5,6],[7,4,5,6,0,1,2,3],[7,2,3,4,5,6,0,1],[7,5,6,3,4,0,1,2],[7,6,5,4,0,1,2,3]]
  | 12,9 => [[8,7,6,4,5,0,1,2,3],[8,0,7,1,2,3,4,5,6],[0,8,7,6,5,4,3,2,1],[8,0,1,2,3,4,5,6,7]]
  | 12,10 => [[0,9,8,7,6,5,4,3,2,1]]
  | 12,11 => [[0,10,9,8,7,6,5,4,3,2,1],[10,0,1,9,2,3,4,5,6,7,8]]
  | 12,12 => [[11,0,1,2,9,10,8,3,4,5,6,7],[11,0,1,9,6,7,8,10,2,3,4,5]]
  | 12,13 => [[12,0,1,2,3,10,11,9,4,5,6,7,8],[12,0,1,2,10,7,8,9,11,3,4,5,6]]
  | 12,14 => [[13,0,1,2,3,4,5,12,9,10,11,6,7,8],[13,0,1,2,3,4,9,10,11,8,12,5,6,7],[13,0,1,2,3,4,5,6,7,8,9,10,11,12],[13,0,1,2,3,4,12,11,5,6,7,8,9,10],[4,5,6,7,8,9,13,10,11,12,0,1,2,3]]
  | 12,15 => [[14,9,10,0,1,2,3,12,13,11,4,5,6,7,8],[14,6,7,8,0,1,2,9,10,11,12,13,3,4,5],[14,0,1,2,3,4,5,13,12,6,7,8,9,10,11],[14,11,0,1,2,3,4,12,13,5,6,7,8,9,10]]
  | 12,16 => [[15,13,10,0,1,2,3,4,14,11,12,5,6,7,8,9],[15,13,6,7,8,0,1,2,9,10,11,12,14,3,4,5],[15,12,11,0,1,2,3,4,13,14,5,6,7,8,9,10],[13,0,1,2,3,4,5,6,7,8,14,15,9,10,11,12],[13,14,12,0,1,2,3,4,15,5,6,7,8,9,10,11],[4,5,6,7,8,9,15,10,11,12,13,14,0,1,2,3],[15,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]]
  | 12,17 => [[16,14,10,11,0,1,2,3,15,12,13,4,5,6,7,8,9],[15,16,14,8,9,0,1,2,10,11,12,13,3,4,5,6,7],[14,12,13,0,1,2,3,4,5,15,16,11,6,7,8,9,10],[16,0,1,2,3,4,5,6,15,14,7,8,9,10,11,12,13],[5,6,7,8,9,10,16,11,12,13,14,15,0,1,2,3,4],[11,10,9,8,7,6,5,4,3,2,1,0,16,15,14,13,12],[15,0,1,2,3,4,5,6,7,16,8,9,10,11,12,13,14],[15,13,14,0,1,2,3,4,16,5,6,7,8,9,10,11,12]]
  | 12,18 => [[17,16,9,10,11,0,1,2,12,13,14,15,3,4,5,6,7,8],[17,14,15,0,1,2,3,4,16,11,12,13,5,6,7,8,9,10],[17,15,0,1,2,3,4,5,6,16,7,8,9,10,11,12,13,14],[7,8,9,10,11,12,17,0,1,13,14,15,16,2,3,4,5,6],[11,10,9,8,7,6,5,4,3,2,1,0,17,16,15,14,13,12],[17,0,1,2,3,4,5,6,16,15,7,8,9,10,11,12,13,14]]
  | 12,19 => [[18,10,11,12,13,0,1,2,3,14,15,16,17,4,5,6,7,8,9],[16,17,18,12,0,1,2,3,4,13,14,15,5,6,7,8,9,10,11]]
  | 12,20 => [[19,13,14,15,0,1,2,3,4,5,16,17,18,6,7,8,9,10,11,12],[17,18,19,15,0,1,2,3,4,16,5,6,7,8,9,10,11,12,13,14]]
  | 12,21 => [[11,10,9,8,7,6,5,4,3,2,1,0,20,19,18,17,16,15,14,13,12]]
  | 12,22 => [[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,0,1,2,3,4,5]]
  | 12,23 => [[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,0,1,2,3]]
  | 13,7 => [[6,5,3,1,4,2,0],[6,1,5,2,0,3,4],[0,6,5,4,3,2,1],[6,0,1,2,3,4,5]]
  | 13,8 => [[7,0,6,5,2,3,4,1],[7,0,1,6,3,4,5,2],[7,0,6,4,5,1,2,3],[7,6,1,2,3,4,5,0],[7,0,1,2,3,4,5,6]]
  | 13,9 => [[8,0,1,2,7,3,4,5,6],[8,0,7,4,5,6,1,2,3],[7,8,0,1,2,3,4,5,6],[8,0,1,2,3,4,5,6,7]]
  | 13,10 => [[9,0,1,2,8,6,5,7,3,4],[9,8,1,2,3,4,5,6,7,0],[9,7,0,8,1,2,3,4,5,6],[9,0,1,2,3,4,5,6,7,8]]
  | 13,11 => [[10,4,6,0,1,7,9,5,8,2,3],[10,9,0,1,8,7,2,3,4,5,6],[8,9,2,3,10,4,5,6,7,0,1],[10,0,1,2,3,9,8,6,7,4,5],[9,0,1,2,3,10,4,5,6,7,8],[10,7,0,1,2,3,8,9,4,5,6],[0,1,2,3,4,5,10,6,7,8,9],[8,9,10,0,1,2,3,4,5,6,7],[0,10,9,8,7,6,5,4,3,2,1]]
  | 13,12 => [[11,7,9,0,1,10,8,6,2,3,4,5],[11,7,10,1,2,0,3,4,5,6,8,9],[11,7,4,8,0,1,9,10,5,6,2,3],[11,9,0,1,2,8,10,7,3,4,5,6],[11,9,10,0,1,2,3,4,5,6,8,7],[11,0,1,9,2,3,4,5,6,7,8,10],[11,10,5,6,0,1,7,8,9,2,3,4],[9,10,1,2,11,3,4,5,6,7,8,0],[11,7,1,8,9,10,2,3,4,5,6,0],[9,5,6,0,1,2,3,4,10,11,7,8],[0,1,2,3,4,5,11,6,7,8,9,10],[10,1,2,3,4,11,5,6,7,8,9,0],[11,5,6,7,8,0,9,10,4,1,2,3],[9,0,1,2,3,4,5,10,11,6,7,8],[9,7,10,0,1,11,8,2,3,4,5,6],[10,7,8,0,1,2,11,9,3,4,5,6],[11,7,0,8,9,1,2,3,4,5,10,6],[11,8,0,1,9,10,2,3,4,7,5,6]]
  | 13,13 => [[12,9,0,1,2,3,11,10,8,4,5,6,7],[12,8,2,3,9,0,1,4,5,6,7,10,11],[12,5,6,9,0,1,2,10,11,7,8,3,4],[12,11,7,8,0,1,9,10,6,2,3,4,5],[10,11,7,0,12,1,2,3,4,5,6,8,9],[11,1,2,3,4,12,5,6,7,8,9,10,0],[9,10,11,0,1,2,3,7,8,12,4,5,6],[1,2,3,4,5,6,12,7,8,9,10,11,0],[12,9,0,1,10,2,3,4,5,6,7,11,8],[1,0,12,11,10,9,8,7,6,5,4,3,2],[10,11,0,1,2,3,12,8,9,4,5,6,7],[11,12,1,9,10,2,3,4,5,6,7,8,0],[12,6,7,8,9,0,10,11,1,2,3,4,5]]
  | 13,14 => [[13,10,7,0,1,2,3,11,12,8,9,4,5,6],[13,11,3,4,12,0,1,5,6,7,8,9,10,2],[10,11,7,5,0,1,2,3,12,13,6,8,9,4],[0,1,2,3,4,5,13,6,7,8,9,10,12,11],[6,7,8,9,2,10,0,11,3,4,5,12,13,1],[1,2,3,4,5,6,13,7,8,9,10,11,12,0],[12,8,9,0,1,2,3,4,10,11,13,5,6,7]]
  | 13,15 => [[14,11,8,0,1,2,3,4,12,13,9,10,5,6,7],[14,10,11,4,5,0,1,2,6,7,8,9,12,13,3],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]]
  | 13,16 => [[15,6,7,8,9,0,1,2,10,11,12,13,14,3,4,5],[14,15,0,1,2,3,4,5,6,7,8,9,10,11,12,13],[6,5,4,3,2,1,0,15,14,13,12,11,10,9,8,7]]
  | 13,17 => [[14,15,6,7,8,9,0,1,2,10,11,12,13,16,3,4,5],[10,9,8,7,6,5,4,3,2,1,0,16,15,14,13,12,11]]
  | 13,18 => [[16,17,8,9,10,11,0,1,2,12,13,14,15,3,4,5,6,7]]
  | 13,19 => [[10,9,8,7,6,5,4,3,2,1,0,18,17,16,15,14,13,12,11]]
  | 13,20 => [[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0,1,2]]
  | 13,21 => [[0,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]]
  | 13,22 => [[0,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]]
  | 13,23 => [[0,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]]
  | 13,24 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]]
  | _,_ => []

def orderByRanks (cols js : List ℕ) := js.map (fun j => cols.getD j 0)
def better (f : ℕ) (c : List ℕ) := (orderHints f c.length).any (fun js =>
  decide (bound (orderByRanks c js)<f))

private theorem ordered_range (c : List ℕ) : orderByRanks c (List.range c.length)=c := by
  apply List.ext_getElem
  · simp [orderByRanks]
  · intro i hi hj
    simp [orderByRanks,List.getElem?_eq_getElem hj]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem validRanks {f : ℕ} (hf : f∈[12,13]) (c js : List ℕ) (hw : c.length<25)
    (h : js∈orderHints f c.length) : (orderByRanks c js).Perm c := by
  have audit : ([12,13].all (fun a=>(List.range 25).all (fun w=>(orderHints a w).all
      (fun p=>decide (p.Perm (List.range w))))))=true := by decide +kernel
  have perm := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp audit f hf) c.length (List.mem_range.mpr hw)) js h)
  have p : (orderByRanks c js).Perm (orderByRanks c (List.range c.length)) := perm.map (fun j=>c.getD j 0)
  simpa only [ordered_range] using p

def which : ℕ → ℕ → List ℕ
  | 12,8 => [0]
  | 12,9 => [1]
  | 12,10 => [2]
  | 12,11 => [3]
  | 12,12 => [4,5]
  | 12,13 => [6,7,8]
  | 12,14 => [9,10,11]
  | 12,15 => [12,13,14]
  | 12,16 => [15,16,17]
  | 12,17 => [18,19,20]
  | 12,18 => [21,22,23]
  | 12,19 => [24,25,26]
  | 12,20 => [27,28,29]
  | 12,21 => [30,31,32]
  | 12,22 => [33,34,35]
  | 12,23 => [36,37,38]
  | 12,24 => [39,40,41]
  | 13,7 => [42]
  | 13,8 => [43,44,45,46]
  | 13,9 => [47,48,49,50,51,52]
  | 13,10 => [53,54,55,56,57,58,59]
  | 13,11 => [60,61,62,63,64,65,66,67]
  | 13,12 => [68,69,70,71,72,73,74,75,76,77]
  | 13,13 => [78,79,80,81,82,83,84,85,86,87,88]
  | 13,14 => [89,90,91,92,93,94,95,96,97,98,99]
  | 13,15 => [100,101,102,103,104,105,106,107,108,109]
  | 13,16 => [110,111,112,113,114,115,116,117,118,119]
  | _,_ => []

def demandOf : ℕ → ℕ
  | 0 => 15
  | 1 => 15
  | 2 => 15
  | 3 => 15
  | 4 => 15
  | 5 => 14
  | 6 => 15
  | 7 => 14
  | 8 => 8
  | 9 => 15
  | 10 => 14
  | 11 => 8
  | 12 => 15
  | 13 => 14
  | 14 => 8
  | 15 => 15
  | 16 => 14
  | 17 => 8
  | 18 => 15
  | 19 => 14
  | 20 => 8
  | 21 => 15
  | 22 => 14
  | 23 => 8
  | 24 => 15
  | 25 => 14
  | 26 => 8
  | 27 => 15
  | 28 => 14
  | 29 => 8
  | 30 => 15
  | 31 => 14
  | 32 => 8
  | 33 => 15
  | 34 => 14
  | 35 => 8
  | 36 => 15
  | 37 => 14
  | 38 => 8
  | 39 => 15
  | 40 => 14
  | 41 => 8
  | 42 => 17
  | 43 => 29
  | 44 => 15
  | 45 => 10
  | 46 => 8
  | 47 => 17
  | 48 => 15
  | 49 => 10
  | 50 => 16
  | 51 => 8
  | 52 => 9
  | 53 => 12
  | 54 => 15
  | 55 => 10
  | 56 => 12
  | 57 => 7
  | 58 => 8
  | 59 => 9
  | 60 => 12
  | 61 => 15
  | 62 => 10
  | 63 => 12
  | 64 => 7
  | 65 => 8
  | 66 => 8
  | 67 => 9
  | 68 => 12
  | 69 => 15
  | 70 => 10
  | 71 => 12
  | 72 => 7
  | 73 => 14
  | 74 => 8
  | 75 => 7
  | 76 => 9
  | 77 => 10
  | 78 => 12
  | 79 => 15
  | 80 => 10
  | 81 => 12
  | 82 => 7
  | 83 => 14
  | 84 => 8
  | 85 => 8
  | 86 => 15
  | 87 => 6
  | 88 => 10
  | 89 => 12
  | 90 => 15
  | 91 => 10
  | 92 => 12
  | 93 => 7
  | 94 => 14
  | 95 => 8
  | 96 => 8
  | 97 => 15
  | 98 => 6
  | 99 => 10
  | 100 => 12
  | 101 => 15
  | 102 => 10
  | 103 => 12
  | 104 => 7
  | 105 => 14
  | 106 => 8
  | 107 => 8
  | 108 => 6
  | 109 => 10
  | 110 => 12
  | 111 => 15
  | 112 => 10
  | 113 => 12
  | 114 => 7
  | 115 => 14
  | 116 => 8
  | 117 => 8
  | 118 => 6
  | 119 => 10
  | _ => 0

def charge : ℕ → ℕ → ℕ
  | 0,x => if x<2 then 15 else if x<9 then 0 else if x<10 then 1 else if x<23 then 3 else if x<24 then 15 else if x<25 then 3 else 15
  | 1,x => if x<2 then 15 else if x<7 then 0 else if x<10 then 1 else if x<23 then 3 else if x<24 then 15 else if x<25 then 3 else 15
  | 2,x => if x<2 then 15 else if x<7 then 0 else if x<10 then 1 else if x<23 then 3 else if x<24 then 15 else if x<25 then 3 else 15
  | 3,x => if x<2 then 15 else if x<7 then 0 else if x<10 then 1 else if x<21 then 3 else if x<22 then 15 else if x<23 then 3 else if x<24 then 15 else if x<25 then 3 else 15
  | 4,x => if x<2 then 15 else if x<7 then 0 else if x<10 then 1 else if x<19 then 3 else if x<20 then 15 else if x<21 then 3 else if x<22 then 15 else if x<23 then 3 else if x<24 then 15 else if x<25 then 3 else 15
  | 5,x => if x<2 then 14 else if x<10 then 0 else if x<19 then 2 else if x<20 then 14 else if x<21 then 2 else if x<22 then 14 else if x<23 then 2 else if x<24 then 14 else if x<25 then 2 else 14
  | 6,x => if x<2 then 15 else if x<7 then 0 else if x<10 then 1 else if x<17 then 3 else if x<18 then 15 else if x<19 then 3 else if x<20 then 15 else if x<21 then 3 else if x<22 then 15 else if x<23 then 3 else if x<24 then 15 else if x<25 then 3 else 15
  | 7,x => if x<2 then 14 else if x<9 then 0 else if x<10 then 1 else if x<17 then 2 else if x<18 then 14 else if x<19 then 2 else if x<20 then 14 else if x<21 then 2 else if x<22 then 14 else if x<23 then 2 else if x<24 then 14 else if x<25 then 2 else 14
  | 8,x => if x<2 then 8 else if x<9 then 0 else if x<17 then 1 else if x<18 then 8 else if x<19 then 1 else if x<20 then 8 else if x<21 then 1 else if x<22 then 8 else if x<23 then 1 else if x<24 then 8 else if x<25 then 1 else 8
  | 9,x => if x<2 then 15 else if x<7 then 0 else if x<10 then 1 else if x<13 then 3 else if x<14 then 15 else if x<15 then 3 else if x<16 then 15 else if x<17 then 3 else if x<18 then 15 else if x<19 then 3 else if x<20 then 15 else if x<21 then 3 else if x<22 then 15 else if x<23 then 3 else 15
  | 10,x => if x<2 then 14 else if x<9 then 0 else if x<10 then 1 else if x<13 then 2 else if x<14 then 14 else if x<15 then 2 else if x<16 then 14 else if x<17 then 2 else if x<18 then 14 else if x<19 then 2 else if x<20 then 14 else if x<21 then 2 else if x<22 then 14 else if x<23 then 2 else 14
  | 11,x => if x<2 then 8 else if x<9 then 0 else if x<13 then 1 else if x<14 then 8 else if x<15 then 1 else if x<16 then 8 else if x<17 then 1 else if x<18 then 8 else if x<19 then 1 else if x<20 then 8 else if x<21 then 1 else if x<22 then 8 else if x<23 then 1 else 8
  | 12,x => if x<2 then 15 else if x<7 then 0 else if x<10 then 1 else if x<11 then 3 else if x<12 then 15 else if x<13 then 3 else if x<14 then 15 else if x<15 then 3 else if x<16 then 15 else if x<17 then 3 else if x<18 then 15 else if x<19 then 3 else if x<20 then 15 else if x<21 then 3 else 15
  | 13,x => if x<2 then 14 else if x<9 then 0 else if x<10 then 1 else if x<11 then 2 else if x<12 then 14 else if x<13 then 2 else if x<14 then 14 else if x<15 then 2 else if x<16 then 14 else if x<17 then 2 else if x<18 then 14 else if x<19 then 2 else if x<20 then 14 else if x<21 then 2 else 14
  | 14,x => if x<2 then 8 else if x<9 then 0 else if x<11 then 1 else if x<12 then 8 else if x<13 then 1 else if x<14 then 8 else if x<15 then 1 else if x<16 then 8 else if x<17 then 1 else if x<18 then 8 else if x<19 then 1 else if x<20 then 8 else if x<21 then 1 else 8
  | 15,x => if x<2 then 15 else if x<7 then 0 else if x<8 then 15 else if x<9 then 1 else if x<10 then 15 else if x<11 then 3 else if x<12 then 15 else if x<13 then 3 else if x<14 then 15 else if x<15 then 3 else if x<16 then 15 else if x<17 then 3 else if x<18 then 15 else if x<19 then 3 else 15
  | 16,x => if x<2 then 14 else if x<7 then 0 else if x<8 then 14 else if x<9 then 0 else if x<10 then 14 else if x<11 then 2 else if x<12 then 14 else if x<13 then 2 else if x<14 then 14 else if x<15 then 2 else if x<16 then 14 else if x<17 then 2 else if x<18 then 14 else if x<19 then 2 else 14
  | 17,x => if x<2 then 8 else if x<7 then 0 else if x<8 then 8 else if x<9 then 0 else if x<10 then 8 else if x<11 then 1 else if x<12 then 8 else if x<13 then 1 else if x<14 then 8 else if x<15 then 1 else if x<16 then 8 else if x<17 then 1 else if x<18 then 8 else if x<19 then 1 else 8
  | 18,x => if x<2 then 15 else if x<5 then 0 else if x<6 then 15 else if x<7 then 0 else if x<8 then 15 else if x<9 then 1 else if x<10 then 15 else if x<11 then 3 else if x<12 then 15 else if x<13 then 3 else if x<14 then 15 else if x<15 then 3 else if x<16 then 15 else if x<17 then 3 else 15
  | 19,x => if x<2 then 14 else if x<5 then 0 else if x<6 then 14 else if x<7 then 0 else if x<8 then 14 else if x<9 then 0 else if x<10 then 14 else if x<11 then 2 else if x<12 then 14 else if x<13 then 2 else if x<14 then 14 else if x<15 then 2 else if x<16 then 14 else if x<17 then 2 else 14
  | 20,x => if x<2 then 8 else if x<5 then 0 else if x<6 then 8 else if x<7 then 0 else if x<8 then 8 else if x<9 then 0 else if x<10 then 8 else if x<11 then 1 else if x<12 then 8 else if x<13 then 1 else if x<14 then 8 else if x<15 then 1 else if x<16 then 8 else if x<17 then 1 else 8
  | 21,x => if x<2 then 15 else if x<3 then 0 else if x<4 then 15 else if x<5 then 0 else if x<6 then 15 else if x<7 then 0 else if x<8 then 15 else if x<9 then 1 else if x<10 then 15 else if x<11 then 3 else if x<12 then 15 else if x<13 then 3 else if x<14 then 15 else if x<15 then 3 else 15
  | 22,x => if x<2 then 14 else if x<3 then 0 else if x<4 then 14 else if x<5 then 0 else if x<6 then 14 else if x<7 then 0 else if x<8 then 14 else if x<9 then 0 else if x<10 then 14 else if x<11 then 2 else if x<12 then 14 else if x<13 then 2 else if x<14 then 14 else if x<15 then 2 else 14
  | 23,x => if x<2 then 8 else if x<3 then 0 else if x<4 then 8 else if x<5 then 0 else if x<6 then 8 else if x<7 then 0 else if x<8 then 8 else if x<9 then 0 else if x<10 then 8 else if x<11 then 1 else if x<12 then 8 else if x<13 then 1 else if x<14 then 8 else if x<15 then 1 else 8
  | 24,x => if x<2 then 15 else if x<3 then 0 else if x<4 then 15 else if x<5 then 0 else if x<6 then 15 else if x<7 then 0 else if x<8 then 15 else if x<9 then 1 else if x<10 then 15 else if x<11 then 3 else if x<12 then 15 else if x<13 then 3 else 15
  | 25,x => if x<2 then 14 else if x<3 then 0 else if x<4 then 14 else if x<5 then 0 else if x<6 then 14 else if x<7 then 0 else if x<8 then 14 else if x<9 then 0 else if x<10 then 14 else if x<11 then 2 else if x<12 then 14 else if x<13 then 2 else 14
  | 26,x => if x<2 then 8 else if x<3 then 0 else if x<4 then 8 else if x<5 then 0 else if x<6 then 8 else if x<7 then 0 else if x<8 then 8 else if x<9 then 0 else if x<10 then 8 else if x<11 then 1 else if x<12 then 8 else if x<13 then 1 else 8
  | 27,x => if x<2 then 15 else if x<3 then 0 else if x<4 then 15 else if x<5 then 0 else if x<6 then 15 else if x<7 then 0 else if x<8 then 15 else if x<9 then 1 else if x<10 then 15 else if x<11 then 3 else 15
  | 28,x => if x<2 then 14 else if x<3 then 0 else if x<4 then 14 else if x<5 then 0 else if x<6 then 14 else if x<7 then 0 else if x<8 then 14 else if x<9 then 0 else if x<10 then 14 else if x<11 then 2 else 14
  | 29,x => if x<2 then 8 else if x<3 then 0 else if x<4 then 8 else if x<5 then 0 else if x<6 then 8 else if x<7 then 0 else if x<8 then 8 else if x<9 then 0 else if x<10 then 8 else if x<11 then 1 else 8
  | 30,x => if x<2 then 15 else if x<3 then 0 else if x<4 then 15 else if x<5 then 0 else if x<6 then 15 else if x<7 then 0 else if x<8 then 15 else if x<9 then 1 else 15
  | 31,x => if x<2 then 14 else if x<3 then 0 else if x<4 then 14 else if x<5 then 0 else if x<6 then 14 else if x<7 then 0 else if x<8 then 14 else if x<9 then 0 else 14
  | 32,x => if x<2 then 8 else if x<3 then 0 else if x<4 then 8 else if x<5 then 0 else if x<6 then 8 else if x<7 then 0 else if x<8 then 8 else if x<9 then 0 else 8
  | 33,x => if x<2 then 15 else if x<3 then 0 else if x<4 then 15 else if x<5 then 0 else if x<6 then 15 else if x<7 then 0 else 15
  | 34,x => if x<2 then 14 else if x<3 then 0 else if x<4 then 14 else if x<5 then 0 else if x<6 then 14 else if x<7 then 0 else 14
  | 35,x => if x<2 then 8 else if x<3 then 0 else if x<4 then 8 else if x<5 then 0 else if x<6 then 8 else if x<7 then 0 else 8
  | 36,x => if x<2 then 15 else if x<3 then 0 else if x<4 then 15 else if x<5 then 0 else 15
  | 37,x => if x<2 then 14 else if x<3 then 0 else if x<4 then 14 else if x<5 then 0 else 14
  | 38,x => if x<2 then 8 else if x<3 then 0 else if x<4 then 8 else if x<5 then 0 else 8
  | 39,x => if x<2 then 15 else if x<3 then 0 else 15
  | 40,x => if x<2 then 14 else if x<3 then 0 else 14
  | 41,x => if x<2 then 8 else if x<3 then 0 else 8
  | 42,x => if x<2 then 17 else if x<3 then 0 else if x<9 then 1 else if x<11 then 3 else if x<22 then 4 else 17
  | 43,x => if x<2 then 29 else if x<3 then 0 else if x<6 then 1 else if x<7 then 2 else if x<9 then 3 else if x<11 then 6 else if x<20 then 7 else 29
  | 44,x => if x<2 then 15 else if x<7 then 0 else if x<9 then 1 else if x<20 then 3 else 15
  | 45,x => if x<2 then 10 else if x<8 then 0 else if x<9 then 1 else if x<20 then 2 else 10
  | 46,x => if x<2 then 8 else if x<8 then 0 else if x<20 then 1 else 8
  | 47,x => if x<2 then 17 else if x<3 then 0 else if x<7 then 1 else if x<9 then 2 else if x<11 then 3 else if x<19 then 4 else 17
  | 48,x => if x<2 then 15 else if x<6 then 0 else if x<9 then 1 else if x<19 then 3 else 15
  | 49,x => if x<2 then 10 else if x<7 then 0 else if x<9 then 1 else if x<19 then 2 else 10
  | 50,x => if x<2 then 16 else if x<7 then 0 else if x<11 then 2 else if x<19 then 3 else 16
  | 51,x => if x<2 then 8 else if x<8 then 0 else if x<19 then 1 else 8
  | 52,x => if x<2 then 9 else if x<8 then 0 else if x<19 then 1 else 9
  | 53,x => if x<2 then 12 else if x<6 then 0 else if x<9 then 1 else if x<17 then 3 else if x<18 then 12 else if x<19 then 3 else 12
  | 54,x => if x<2 then 15 else if x<6 then 0 else if x<9 then 1 else if x<17 then 3 else if x<18 then 15 else if x<19 then 3 else 15
  | 55,x => if x<2 then 10 else if x<7 then 0 else if x<9 then 1 else if x<17 then 2 else if x<18 then 10 else if x<19 then 2 else 10
  | 56,x => if x<2 then 12 else if x<7 then 0 else if x<17 then 2 else if x<18 then 12 else if x<19 then 2 else 12
  | 57,x => if x<2 then 7 else if x<7 then 0 else if x<17 then 1 else if x<18 then 7 else if x<19 then 1 else 7
  | 58,x => if x<2 then 8 else if x<8 then 0 else if x<17 then 1 else if x<18 then 8 else if x<19 then 1 else 8
  | 59,x => if x<2 then 9 else if x<8 then 0 else if x<17 then 1 else if x<18 then 9 else if x<19 then 1 else 9
  | 60,x => if x<2 then 12 else if x<6 then 0 else if x<9 then 1 else if x<13 then 3 else if x<15 then 12 else if x<17 then 3 else if x<18 then 12 else if x<19 then 3 else 12
  | 61,x => if x<2 then 15 else if x<6 then 0 else if x<9 then 1 else if x<13 then 3 else if x<15 then 15 else if x<17 then 3 else if x<18 then 15 else if x<19 then 3 else 15
  | 62,x => if x<2 then 10 else if x<7 then 0 else if x<9 then 1 else if x<13 then 2 else if x<15 then 10 else if x<17 then 2 else if x<18 then 10 else if x<19 then 2 else 10
  | 63,x => if x<2 then 12 else if x<7 then 0 else if x<13 then 2 else if x<15 then 12 else if x<17 then 2 else if x<18 then 12 else if x<19 then 2 else 12
  | 64,x => if x<2 then 7 else if x<7 then 0 else if x<13 then 1 else if x<15 then 7 else if x<17 then 1 else if x<18 then 7 else if x<19 then 1 else 7
  | 65,x => if x<2 then 8 else if x<7 then 0 else if x<13 then 1 else if x<15 then 8 else if x<17 then 1 else if x<18 then 8 else if x<19 then 1 else 8
  | 66,x => if x<2 then 8 else if x<8 then 0 else if x<13 then 1 else if x<15 then 8 else if x<17 then 1 else if x<18 then 8 else if x<19 then 1 else 8
  | 67,x => if x<2 then 9 else if x<8 then 0 else if x<13 then 1 else if x<15 then 9 else if x<17 then 1 else if x<18 then 9 else if x<19 then 1 else 9
  | 68,x => if x<2 then 12 else if x<6 then 0 else if x<7 then 1 else if x<8 then 12 else if x<9 then 1 else if x<10 then 3 else if x<12 then 12 else if x<13 then 3 else if x<15 then 12 else if x<17 then 3 else 12
  | 69,x => if x<2 then 15 else if x<6 then 0 else if x<7 then 1 else if x<8 then 15 else if x<9 then 1 else if x<10 then 3 else if x<12 then 15 else if x<13 then 3 else if x<15 then 15 else if x<17 then 3 else 15
  | 70,x => if x<2 then 10 else if x<7 then 0 else if x<8 then 10 else if x<9 then 1 else if x<10 then 2 else if x<12 then 10 else if x<13 then 2 else if x<15 then 10 else if x<17 then 2 else 10
  | 71,x => if x<2 then 12 else if x<7 then 0 else if x<8 then 12 else if x<10 then 2 else if x<12 then 12 else if x<13 then 2 else if x<15 then 12 else if x<17 then 2 else 12
  | 72,x => if x<2 then 7 else if x<7 then 0 else if x<8 then 7 else if x<10 then 1 else if x<12 then 7 else if x<13 then 1 else if x<15 then 7 else if x<17 then 1 else 7
  | 73,x => if x<2 then 14 else if x<7 then 0 else if x<8 then 14 else if x<9 then 0 else if x<10 then 2 else if x<12 then 14 else if x<13 then 2 else if x<15 then 14 else if x<17 then 2 else 14
  | 74,x => if x<2 then 8 else if x<7 then 0 else if x<8 then 8 else if x<10 then 1 else if x<12 then 8 else if x<13 then 1 else if x<15 then 8 else if x<17 then 1 else 8
  | 75,x => if x<2 then 7 else if x<7 then 0 else if x<8 then 7 else if x<10 then 1 else if x<12 then 7 else if x<13 then 1 else if x<15 then 7 else if x<17 then 1 else 7
  | 76,x => if x<2 then 9 else if x<7 then 0 else if x<8 then 9 else if x<10 then 1 else if x<12 then 9 else if x<13 then 1 else if x<15 then 9 else if x<17 then 1 else 9
  | 77,x => if x<2 then 10 else if x<7 then 0 else if x<8 then 10 else if x<10 then 1 else if x<12 then 10 else if x<13 then 1 else if x<15 then 10 else if x<17 then 1 else 10
  | 78,x => if x<2 then 12 else if x<5 then 0 else if x<6 then 12 else if x<7 then 1 else if x<9 then 12 else if x<10 then 3 else if x<12 then 12 else if x<13 then 3 else 12
  | 79,x => if x<2 then 15 else if x<5 then 0 else if x<6 then 15 else if x<7 then 1 else if x<9 then 15 else if x<10 then 3 else if x<12 then 15 else if x<13 then 3 else 15
  | 80,x => if x<2 then 10 else if x<5 then 0 else if x<6 then 10 else if x<7 then 0 else if x<9 then 10 else if x<10 then 2 else if x<12 then 10 else if x<13 then 2 else 10
  | 81,x => if x<2 then 12 else if x<5 then 0 else if x<6 then 12 else if x<7 then 0 else if x<9 then 12 else if x<10 then 2 else if x<12 then 12 else if x<13 then 2 else 12
  | 82,x => if x<2 then 7 else if x<5 then 0 else if x<6 then 7 else if x<7 then 0 else if x<9 then 7 else if x<10 then 1 else if x<12 then 7 else if x<13 then 1 else 7
  | 83,x => if x<2 then 14 else if x<5 then 0 else if x<6 then 14 else if x<7 then 0 else if x<9 then 14 else if x<10 then 2 else if x<12 then 14 else if x<13 then 2 else 14
  | 84,x => if x<2 then 8 else if x<5 then 0 else if x<6 then 8 else if x<7 then 0 else if x<9 then 8 else if x<10 then 1 else if x<12 then 8 else if x<13 then 1 else 8
  | 85,x => if x<2 then 8 else if x<5 then 0 else if x<6 then 8 else if x<7 then 0 else if x<9 then 8 else if x<10 then 1 else if x<12 then 8 else if x<13 then 1 else 8
  | 86,x => if x<2 then 15 else if x<5 then 1 else if x<6 then 15 else if x<7 then 1 else if x<9 then 15 else if x<10 then 2 else if x<12 then 15 else if x<13 then 2 else 15
  | 87,x => if x<2 then 6 else if x<5 then 0 else if x<6 then 6 else if x<7 then 0 else if x<9 then 6 else if x<10 then 1 else if x<12 then 6 else if x<13 then 1 else 6
  | 88,x => if x<2 then 10 else if x<5 then 0 else if x<6 then 10 else if x<7 then 0 else if x<9 then 10 else if x<10 then 1 else if x<12 then 10 else if x<13 then 1 else 10
  | 89,x => if x<3 then 12 else if x<4 then 0 else if x<6 then 12 else if x<7 then 1 else if x<9 then 12 else if x<10 then 3 else 12
  | 90,x => if x<3 then 15 else if x<4 then 0 else if x<6 then 15 else if x<7 then 1 else if x<9 then 15 else if x<10 then 3 else 15
  | 91,x => if x<3 then 10 else if x<4 then 0 else if x<6 then 10 else if x<7 then 0 else if x<9 then 10 else if x<10 then 2 else 10
  | 92,x => if x<3 then 12 else if x<4 then 0 else if x<6 then 12 else if x<7 then 0 else if x<9 then 12 else if x<10 then 2 else 12
  | 93,x => if x<3 then 7 else if x<4 then 0 else if x<6 then 7 else if x<7 then 0 else if x<9 then 7 else if x<10 then 1 else 7
  | 94,x => if x<3 then 14 else if x<4 then 0 else if x<6 then 14 else if x<7 then 0 else if x<9 then 14 else if x<10 then 2 else 14
  | 95,x => if x<3 then 8 else if x<4 then 0 else if x<6 then 8 else if x<7 then 0 else if x<9 then 8 else if x<10 then 1 else 8
  | 96,x => if x<3 then 8 else if x<4 then 0 else if x<6 then 8 else if x<7 then 0 else if x<9 then 8 else if x<10 then 1 else 8
  | 97,x => if x<3 then 15 else if x<4 then 1 else if x<6 then 15 else if x<7 then 1 else 15
  | 98,x => if x<3 then 6 else if x<4 then 0 else if x<6 then 6 else if x<7 then 0 else if x<9 then 6 else if x<10 then 1 else 6
  | 99,x => if x<3 then 10 else if x<4 then 0 else if x<6 then 10 else if x<7 then 0 else if x<9 then 10 else if x<10 then 1 else 10
  | 100,x => if x<3 then 12 else if x<4 then 0 else if x<6 then 12 else if x<7 then 1 else 12
  | 101,x => if x<3 then 15 else if x<4 then 0 else if x<6 then 15 else if x<7 then 1 else 15
  | 102,x => if x<3 then 10 else if x<4 then 0 else if x<6 then 10 else if x<7 then 0 else 10
  | 103,x => if x<3 then 12 else if x<4 then 0 else if x<6 then 12 else if x<7 then 0 else 12
  | 104,x => if x<3 then 7 else if x<4 then 0 else if x<6 then 7 else if x<7 then 0 else 7
  | 105,x => if x<3 then 14 else if x<4 then 0 else if x<6 then 14 else if x<7 then 0 else 14
  | 106,x => if x<3 then 8 else if x<4 then 0 else if x<6 then 8 else if x<7 then 0 else 8
  | 107,x => if x<3 then 8 else if x<4 then 0 else if x<6 then 8 else if x<7 then 0 else 8
  | 108,x => if x<3 then 6 else if x<4 then 0 else if x<6 then 6 else if x<7 then 0 else 6
  | 109,x => if x<3 then 10 else if x<4 then 0 else if x<6 then 10 else if x<7 then 0 else 10
  | 110,x => if x<3 then 12 else if x<4 then 0 else 12
  | 111,x => if x<3 then 15 else if x<4 then 0 else 15
  | 112,x => if x<3 then 10 else if x<4 then 0 else 10
  | 113,x => if x<3 then 12 else if x<4 then 0 else 12
  | 114,x => if x<3 then 7 else if x<4 then 0 else 7
  | 115,x => if x<3 then 14 else if x<4 then 0 else 14
  | 116,x => if x<3 then 8 else if x<4 then 0 else 8
  | 117,x => if x<3 then 8 else if x<4 then 0 else 8
  | 118,x => if x<3 then 6 else if x<4 then 0 else 6
  | 119,x => if x<3 then 10 else if x<4 then 0 else 10
  | _,_ => 0

def fast (f w : ℕ) (c : List ℕ) := (which f w).all fun i =>
  decide ((c.map (charge i)).sum < demandOf i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem tariffTable : ([12,13].all fun f => (List.range 25).all fun w =>
  (groupPlans f w).all fun p => decide (p.id∈which f w ∧ demandOf p.id=p.demand) &&
    (List.range 49).all fun a => decide (charge p.id a=if a∈p.sizes then p.limit a else p.demand))=true := by
  decide +kernel

theorem fast_sound {f w : ℕ} (hf : f∈[12,13]) (hw : w<25) (c : List ℕ) (mass : c.sum=48)
    (passed : fast f w c=true) (p : Plan) (mem : p∈groupPlans f w) : accepts p c=true := by
  have table := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tariffTable f hf) w (List.mem_range.mpr hw)) p mem
  obtain ⟨head,legs⟩ := Bool.and_eq_true_iff.mp table
  obtain ⟨idx,demand⟩ := of_decide_eq_true head
  have sum := of_decide_eq_true (List.all_eq_true.mp passed p.id idx)
  rw [demand] at sum
  have values (a : ℕ) (ha : a∈c) : charge p.id a=if a∈p.sizes then p.limit a else p.demand := by
    have hi := List.le_sum_of_mem ha
    exact of_decide_eq_true (List.all_eq_true.mp legs a (List.mem_range.mpr (by omega)))
  have domain (a : ℕ) (ha : a∈c) : a∈p.sizes := by
    by_contra fail
    have hm : charge p.id a ∈ c.map (charge p.id) := List.mem_map.mpr ⟨a,ha,rfl⟩
    have le := List.le_sum_of_mem
       (show charge p.id a∈c.map (charge p.id) from hm)
    rw [values a ha,if_neg fail] at le
    omega
  have eq : c.map (charge p.id)=c.map p.limit :=
    List.map_congr_left (fun a ha => (values a ha).trans (if_pos (domain a ha)))
  exact decide_eq_true ⟨domain,eq ▸ sum⟩

def valid (f : ℕ) (c : List ℕ) :=
  (capable f c.length && fast f c.length c) || better f c

def exceptionCols : List (List ℕ) := [[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],[3,3,3,3,3,3,3,3,3,3,3,3,3,3,6],[3,3,3,3,3,3,3,3,3,3,3,3,3,9]]

def both (c : List ℕ) := decide (c∈exceptionCols) || (valid 12 c && valid 13 c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem exceptionTable :
    (exceptionCols.all fun c => [12,13].all fun f => (shapes f).all fun r =>
      (target c.length r || (plans.any fun p => decide (p.fits c r))) || decide (r=[8,7]))=true := by
  decide +kernel

theorem splitColumn {n low total : ℕ} {p : List ℕ → Bool}
    (ok : ∀k, k < total/(n+1)+1-low →
      ((colLists n (low+k) (total-(low+k))).all (fun tail => p ((low+k)::tail)))=true) :
    ((colLists (n+1) low total).all p)=true := by
  rw [colLists]
  simp only [List.all_flatMap,List.all_map,Function.comp_def]
  exact List.all_eq_true.mpr (fun k hk => ok k (List.mem_range.mp hk))

end ToroidalSide48Numeric

namespace ToroidalSide48Repair
open Finset ToroidalSmallColumns ToroidalSide40Incidence ToroidalSide48Horizontal

/-- The three exceptional wide column lists have at most one column larger than a triple. -/
theorem from_profile (A : K→Finset K) (v : K→K) (C : Finset K) (c : List ℕ)
    (inside : ∀z,row A univ v z⊆C)
    (cols : c.Perm (C.toList.map (fun i=>(A i).card)))
    (special : c∈ToroidalSide48Numeric.exceptionCols)
    (order : [8,7].Perm ((univ.filter (fun z=>2 ≤ load A v z)).toList.map (load A v))) :
    ∃w : K→K, Placed (row A univ w) (univ.filter (fun z=>2 ≤ load A w z)) := by
  classical
  let H := C.filter (fun i=>3<(A i).card)
  have counts : (c.filter (fun n=>decide (3 < n))).length ≤ 1 := by
    simp only [ToroidalSide48Numeric.exceptionCols,List.mem_cons,List.not_mem_nil,or_false] at special
    rcases special with rfl|rfl|rfl <;> decide
  have cardH : H.card ≤ 1 := by
    have bound := (cols.filter (fun n=>decide (3 < n))).length_eq ▸ counts
    rw [← List.countP_eq_length_filter,List.countP_map] at bound
    have eq : H = C.toList.toFinset.filter (fun i=>3<(A i).card) := by simp [H]
    rw [eq,C.nodup_toList.card_eq_countP]
    exact bound
  let s := univ.filter (fun z=>2 ≤ load A v z)
  have mem8 : 8∈s.toList.map (load A v) := order.mem_iff.mp (by simp)
  have mem7 : 7∈s.toList.map (load A v) := order.mem_iff.mp (by simp)
  obtain ⟨x,hx,h8⟩ := List.mem_map.mp mem8
  obtain ⟨y,hy,h7⟩ := List.mem_map.mp mem7
  have xy : x≠y := by rintro rfl; omega
  have pair : s={x,y} := by
    symm
    apply eq_of_subset_of_card_le (s:={x,y}) (t:=s) (by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact mem_toList.mp hx
      · exact (mem_singleton.mp hz) ▸ mem_toList.mp hy)
    have size := order.length_eq
    change [8,7].length=(s.toList.map (load A v)).length at size
    simp only [List.length_cons,List.length_nil,List.length_map,length_toList] at size
    simp [xy,←size]
  obtain ⟨p,hp,free⟩ := exists_mem_notMem_of_card_lt_card
    (s:=H) (t:=row A univ v x) (show H.card < load A v x by omega)
  obtain ⟨q,hq,avoid⟩ := exists_mem_notMem_of_card_lt_card
    (s:=insert p H) (t:=row A univ v y) (by
      have le := card_insert_le p H
      change (insert p H).card < load A v y
      omega)
  have pn : (A p).card ≤ 3 := Nat.le_of_not_gt (fun h=>free (mem_filter.mpr ⟨inside x hp,h⟩))
  have sep : q≠p ∧ q∉H := by simpa only [mem_insert,not_or] using avoid
  have qn : (A q).card ≤ 3 := Nat.le_of_not_gt (fun h=>sep.2 (mem_filter.mpr ⟨inside y hq,h⟩))
  apply repair A v x y p q xy sep.1.symm hp hq pn qn h8.le h7.le
  intro z nx ny
  by_contra! high
  have hz : z∈s := mem_filter.mpr ⟨mem_univ _,high⟩
  simpa [pair,nx,ny] using hz
end ToroidalSide48Repair


namespace ToroidalSide48Quads
open Finset ToroidalLinkedPairs ToroidalSide35Difference ToroidalThreeHorizontal
abbrev K := Fin 48

def mono (A : Finset K) := ∀x∈A,∀y∈A,16 • (x-y)=(0:K)
private def fiber (t : K) := univ.filter (fun x : K => 16 • x=16 • t)

private theorem fiber_counts : ∀t : K, (fiber t).card=16 ∧
    (∑z∈fiber t,z)=16 • t+24 := by decide +kernel

/-- In a set of sixteen shifts, invariance by translation by d forces 16d=0. -/
private theorem boundary {X : Finset K} {d : K} (size : X.card=16)
    (nz : 16 • d≠0) : ∃z∈X,z+d∉X := by
  by_contra! stable
  have sub : shift X d⊆X := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact stable x hx
  have eq : shift X d=X := eq_of_subset_of_card_le sub (by rw [show (shift X d).card=X.card from card_map _])
  have h := congrArg (fun T : Finset K=>∑x∈T,x) eq
  change (∑x∈X.map (Equiv.addRight d).toEmbedding,x)=∑x∈X,x at h
  rw [Finset.sum_map] at h
  change (∑x∈X,(x+d))=(∑x∈X,x) at h
  rw [sum_add_distrib,sum_const,size] at h
  exact nz (add_left_cancel (b:=16 • d) (c:=0) (h.trans (add_zero _).symm))

theorem gains (A B C : Finset K) (ha : A.card=4) (hb : B.card=4) (hc : C.card=4)
    (full : (diff A B).card=16) (wide : ¬mono C) :
    ∃u : K,Disjoint A (shift B u) ∧ (diff (A∪shift B u) C).card < 32 := by
  unfold mono at wide
  push Not at wide
  obtain ⟨x,hx,y,hy,nz⟩ := wide
  obtain ⟨u,free,b,bb,link⟩ := ToroidalLinkedPairs.link_of_boundary (F:=A) (A:=B) (boundary full nz)
  have ne : y≠x := by intro eq; simp [eq] at nz
  have win := already_linked (A∪shift B u) C y x (x-y) hy hx ne rfl
    ⟨b,mem_union_left _ bb,mem_union_right _ link⟩
  rw [card_union_of_disjoint free,show (shift B u).card=4 from (card_map _).trans hb,ha,hc] at win
  exact ⟨u,free,win⟩

private theorem balanced (A B : Finset K) (ha : A.card=4) (hb : B.card=4) (ma : mono A) (mb : mono B)
    (a b : K) (aa : a∈A) (bb : b∈B) (full : (diff A B).card=16) :
    4 • (∑x∈A,x)-4 • (∑y∈B,y) = 16 • (a-b)+24 := by
  have inside : diff A B⊆fiber (a-b) := by
    intro d hd
    obtain ⟨x,hx,y,hy,rfl⟩ := member.mp hd
    have mx := ma x hx a aa
    have my := mb y hy b bb
    rw [nsmul_sub,sub_eq_zero] at mx my
    exact mem_filter.mpr ⟨mem_univ _,by simp only [nsmul_sub,mx,my]⟩
  have exactSet := eq_of_subset_of_card_le inside (by rw [(fiber_counts _).1,full])
  have inj : Set.InjOn (fun z : K×K=>z.1-z.2) (A×ˢ B : Finset _) := by
    apply card_image_iff.mp
    change (diff A B).card=(A×ˢ B).card
    rw [full,card_product,ha,hb]
  have sum_eq : (∑z∈diff A B,z) = 4 • (∑x∈A,x)-4 • (∑y∈B,y) := by
    rw [diff,sum_image inj,Finset.sum_product]
    change (∑x∈A,∑y∈B,(x-y))=_
    have inner (x : K) : (∑y∈B,(x-y))=4 • x-∑y∈B,y := by
      rw [Finset.sum_sub_distrib (s:=B) (fun _=>x) (fun y=>y)]
      rw [sum_const,hb]
    simp_rw [inner]
    rw [Finset.sum_sub_distrib (s:=A) (fun x=>4 • x) (fun _=>∑y∈B,y),sum_const,ha,Finset.sum_nsmul]
  rw [←sum_eq,exactSet,(fiber_counts _).2]

/-- Three monochromatic quads cannot have sixteen distinct differences for
all three pairs. The sums of the three full residue classes contradict telescoping. -/
theorem incompatible (A B C : Finset K) (ha : A.card=4) (hb : B.card=4) (hc : C.card=4)
    (ma : mono A) (mb : mono B) (mc : mono C)
    (ab : (diff A B).card=16) (bc : (diff B C).card=16) (ca : (diff C A).card=16) : False := by
  obtain ⟨a,aa⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b,bb⟩ := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨c,cc⟩ := card_pos.mp (by omega : 0 < C.card)
  have p := balanced A B ha hb ma mb a b aa bb ab
  have q := balanced B C hb hc mb mc b c bb cc bc
  have r := balanced C A hc ha mc ma c a cc aa ca
  have bad : (0:K)=24 := calc
    0 = (4 • (∑x∈A,x)-4 • (∑x∈B,x))+(4 • (∑x∈B,x)-4 • (∑x∈C,x))+
        (4 • (∑x∈C,x)-4 • (∑x∈A,x)) := by abel
    _ = (16 • (a-b)+24)+(16 • (b-c)+24)+(16 • (c-a)+24) := by rw [p,q,r]
    _ = (24:K)+24+24 := by simp only [nsmul_sub]; abel
    _ = 24 := by decide
  exact (by decide : (0:K)≠24) bad

end ToroidalSide48Quads

namespace ToroidalSide48Quads
open Finset ToroidalLinkedPairs ToroidalSide35Difference ToroidalThreeHorizontal

private theorem zero_shift (A : Finset K) : shift A 0=A := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,eq⟩ := mem_map.mp hy
    change x+0=y at eq
    simpa [←eq] using hx
  · intro hy
    exact mem_map.mpr ⟨y,hy,add_zero _⟩

private def start (R : K→Finset K) (a : K) : Pack R where
  rows := {a}
  occupied := R a
  move := fun _=>0
  kept := by intro i hi; rw [mem_singleton.mp hi,zero_shift]
  apart := by intro i hi j hj ne; exact (ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim

private def saving (A B C : Finset K) :=
  ∃u : K,Disjoint A (shift B u) ∧ (diff (A∪shift B u) C).card<32

/-- Put two rows together at a saving, insert the third, and leave the
reserved fourth row fewer than forty-eight forbidden shifts. -/
private theorem finish (R : K→Finset K) (a b d c : K) (nd : [c,d,b,a].Nodup)
    (ca : (R a).card=4) (cb : (R b).card=4) (cd : (R d).card=4) (cc : (R c).card=4)
    (saved : saving (R a) (R b) (R c)) : joint R [c,d,b,a].toFinset := by
  classical
  obtain ⟨fc,nd⟩ := List.nodup_cons.mp nd
  obtain ⟨fd,nd⟩ := List.nodup_cons.mp nd
  obtain ⟨fb,_⟩ := List.nodup_cons.mp nd
  obtain ⟨u,free,low⟩ := saved
  let two := (start R a).put b (by simpa [start] using fb) u free
  have twoSize : two.occupied.card=8 := by
    change (R a∪shift (R b) u).card=8
    rw [card_union_of_disjoint free,ca,show (shift (R b) u).card=4 from (card_map _).trans cb]
  obtain ⟨v,other⟩ := any_shift two.occupied (R d)
    ((diff_le ..).trans_lt (by rw [twoSize,cd,Fintype.card_fin]; decide))
  let three := two.put d (by simpa [two,start,Pack.put] using fd) v other
  have last : (diff three.occupied (R c)).card<48 := by
    have hi := add_forbidden two.occupied (shift (R d) v) (R c)
    have lim := diff_le (shift (R d) v) (R c)
    rw [show (shift (R d) v).card=4 from (card_map _).trans cd,cc] at lim
    change (diff two.occupied (R c)).card<32 at low
    change (diff (two.occupied∪shift (R d) v) (R c)).card<48
    omega
  obtain ⟨w,room⟩ := any_shift three.occupied (R c) last
  let four := three.put c (by simpa [three,two,start,Pack.put] using fc) w room
  have rs : four.rows=[c,d,b,a].toFinset := by simp [four,three,two,Pack.put,start]
  exact ⟨four.move,rs ▸ four.apart⟩

private theorem cheap (A B C : Finset K) (ha : A.card=4) (hb : B.card=4) (hc : C.card=4)
    (few : (diff A C).card<16) : saving A B C := by
  obtain ⟨u,free⟩ := any_shift A B ((diff_le ..).trans_lt (by rw [ha,hb,Fintype.card_fin]; decide))
  refine ⟨u,free,?_⟩
  have hi := add_forbidden A (shift B u) C
  have cap := diff_le (shift B u) C
  rw [show (shift B u).card=4 from (card_map _).trans hb,hc] at cap
  omega

/-- Four arbitrary four-element subsets of the 48-cycle can be shifted apart. -/
theorem place (R : K→Finset K) (ids : List K) (nd : ids.Nodup)
    (sizes : ids.map (fun i=>(R i).card)=[4,4,4,4]) : joint R ids.toFinset := by
  classical
  obtain ⟨a,ids,rfl,ca,h⟩ := List.map_eq_cons_iff.mp sizes
  obtain ⟨b,ids,rfl,cb,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨c,ids,rfl,cc,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨d,tail,rfl,cd,h⟩ := List.map_eq_cons_iff.mp h
  obtain rfl := List.map_eq_nil_iff.mp h
  let s := [a,b,c,d].toFinset
  have cs : s.card=4 := List.toFinset_card_of_nodup nd
  by_contra fail
  have no (i j k l : K) (same : [l,k,j,i].toFinset=s)
      (a4 : (R i).card=4) (b4 : (R j).card=4) (d4 : (R k).card=4) (c4 : (R l).card=4) :
      ¬saving (R i) (R j) (R l) := by
    intro saved
    have order : [l,k,j,i].Nodup := by
      apply Multiset.coe_nodup.mp
      apply Multiset.toFinset_card_eq_card_iff_nodup.mp
      change [l,k,j,i].toFinset.card=4
      rw [same,cs]
    have sol := finish R i j k l order a4 b4 d4 c4 saved
    rw [same] at sol
    exact fail sol
  have exactSize (i j k l : K) (same : [l,k,j,i].toFinset=s)
      (a4 : (R i).card=4) (b4 : (R j).card=4) (d4 : (R k).card=4) (c4 : (R l).card=4) :
      (diff (R i) (R l)).card=16 := by
    have hi := diff_le (R i) (R l)
    rw [a4,c4] at hi
    by_contra ne
    exact no i j k l same a4 b4 d4 c4 (cheap _ _ _ a4 b4 c4 (by omega))
  have ab := exactSize a c d b (by ext x; simp [s]; tauto) ca cc cd cb
  have bc := exactSize b a d c (by ext x; simp [s]; tauto) cb ca cd cc
  have ca' := exactSize c b d a (by ext x; simp [s]; tauto) cc cb cd ca
  have ma : mono (R a) := by
    by_contra wide
    exact no b c d a (by ext x; simp [s]; tauto) cb cc cd ca (gains _ _ _ cb cc ca bc wide)
  have mb : mono (R b) := by
    by_contra wide
    exact no c a d b (by ext x; simp [s]; tauto) cc ca cd cb (gains _ _ _ cc ca cb ca' wide)
  have mc : mono (R c) := by
    by_contra wide
    exact no a b d c (by ext x; simp [s]; tauto) ca cb cd cc (gains _ _ _ ca cb cc ab wide)
  exact incompatible _ _ _ ca cb cc ma mb mc ab bc ca'

end ToroidalSide48Quads

namespace ToroidalSide48Horizontal
theorem four_quads (R : Fin 48→Finset (Fin 48)) (ids : List (Fin 48)) (nd : ids.Nodup)
    (sizes : ids.map (fun i=>(R i).card)=[4,4,4,4]) : ToroidalLinkedPairs.joint R ids.toFinset :=
  ToroidalSide48Quads.place R ids nd sizes
end ToroidalSide48Horizontal

namespace ToroidalSide48Pairs
open ToroidalLinkedPairs Finset

/-- On the 48-cycle one linked block suffices for thirteen pair rows. -/
theorem thirteen (R : Fin 48 → Finset (Fin 48)) (s : Finset (Fin 48)) (size : s.card=13)
    (pair : ∀i∈s,(R i).card=2) : joint R s := by
  apply cyclic_inventory R s pair 1 10 2
  all_goals omega
end ToroidalSide48Pairs

namespace ToroidalSide48Horizontal
/-- Thirteen arbitrary pair rows, given by their physical row identifiers. -/
theorem thirteen_pairs (R : Fin 48 → Finset (Fin 48)) (ids : List (Fin 48)) (nd : ids.Nodup)
    (shape : ids.map (fun i=>(R i).card)=List.replicate 13 2) :
    ToroidalLinkedPairs.joint R ids.toFinset := by
  have len := congrArg List.length shape
  simp only [List.length_map,List.length_replicate] at len
  apply ToroidalSide48Pairs.thirteen R ids.toFinset ((List.toFinset_card_of_nodup nd).trans len)
  intro i hi
  have entry := List.mem_map_of_mem (f:=fun j=>(R j).card) (List.mem_toFinset.mp hi)
  rw [shape] at entry
  simpa using entry
end ToroidalSide48Horizontal

namespace ToroidalSide48Horizontal
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalSide48Profiles
variable {I : Type*} [DecidableEq I]

/-- For any two allowable sets of shifts of size s, a collision budget t is too
small if the subgroup forced by its difference energy cannot exist. -/
def growthTest (s t : ℕ) : Bool :=
  let u := 2*s-t
  decide (t < s) || (decide (0 < s ∧ s<2*u ∧ u+t ≤ 2*s) &&
    (List.range 49).all fun h => decide (¬ (h ∣ 48 ∧ s ≤ h ∧ h*u ≤ s*s)))

private theorem offsets_budget (s t : ℕ) (test : growthTest s t=true)
    (A B P Q : Finset K) (small : (diff B A).card ≤ t) (p : P.card=s) (q : Q.card=s) :
    ∃ u∈P, ∃ v∈Q, Disjoint (shift A u) (shift B v) := by
  let m := s
  have large : t < (diff P Q).card := by
    by_contra! le
    unfold growthTest at test
    rcases Bool.or_eq_true_iff.mp test with trivial|subgroup
    · have lt := of_decide_eq_true trivial
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by omega)
      have sub : P.map (Equiv.subRight v).toEmbedding ⊆ diff P Q := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
        exact mem_image.mpr ⟨(x,v),mem_product.mpr ⟨hx,hv⟩,rfl⟩
      have upper := card_le_card sub
      rw [card_map,p] at upper
      omega
    · obtain ⟨ineq,nodiv⟩ := Bool.and_eq_true_iff.mp subgroup
      obtain ⟨pos,maj,lim⟩ := of_decide_eq_true ineq
      obtain ⟨H,_,lo,energy⟩ := difference_subgroup_budget (u:=2*s-t) p q pos maj lim le
      have dvd := H.card_addSubgroup_dvd_card
      rw [Nat.card_eq_fintype_card (α:=K),Fintype.card_fin] at dvd
      have bound := Nat.le_of_dvd (by decide : 0<48) dvd
      exact (of_decide_eq_true (List.all_eq_true.mp nodiv (Nat.card H) (List.mem_range.mpr (by omega)))) ⟨dvd,lo,energy⟩
  obtain ⟨d,hit,miss⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt large)
  obtain ⟨⟨u,v⟩,pair,eq⟩ := mem_image.mp hit
  change u-v=d at eq
  refine ⟨u,(mem_product.mp pair).1,v,(mem_product.mp pair).2,disjoint_left.mpr ?_⟩
  intro z hz bz
  obtain ⟨x,hx,xe⟩ := mem_map.mp hz
  obtain ⟨y,hy,ye⟩ := mem_map.mp bz
  change x+u=z at xe
  change y+v=z at ye
  apply miss
  refine mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,?_⟩
  change y-x=d
  rw [←eq]
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa [add_comm] using ye.trans xe.symm

theorem append_budget (a b w z t : ℕ) (test : growthTest z t=true) (R : I → Finset K) (s : Finset I) (i j : I)
    (fi : i∉s) (fj : j∉s) (ne : i≠j) (aa : (R i).card=a) (bb : (R j).card=b) (pairBound : (diff (R j) (R i)).card ≤ t)
    (C : Finset K) (width : C.card ≤ w) (ci : R i⊆C) (cj : R j⊆C) (inside : ∀ x∈s,R x⊆C)
    (roomA : (∑ x∈s,bill w a (R x).card)+z ≤ 48) (roomB : (∑ x∈s,bill w b (R x).card)+z ≤ 48) (initial : Placed R s) :
    Placed R (insert i (insert j s)) := by
  classical
  obtain ⟨h,apart⟩ := initial
  let allow (x : I) := (blocked R h s (R x))ᶜ
  have enough (x k) (card : (R x).card=k) (xc : R x⊆C) (room : (∑ j∈s,bill w k (R j).card)+z ≤ 48) : z ≤ (allow x).card := by
    have le := blocked_bound R h s (R x) C width xc inside
    rw [card] at le
    simp only [allow,card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,pc,p⟩ := exists_subset_card_eq (enough i a aa ci roomA)
  obtain ⟨Q,qc,q⟩ := exists_subset_card_eq (enough j b bb cj roomB)
  obtain ⟨u,hu,v,hv,uv⟩ := offsets_budget z t test (R i) (R j) P Q pairBound p q
  let g (x : I) := if x=i then u else if x=j then v else h x
  have ai : g i=u := by simp [g]
  have aj : g j=v := by simp [g,ne.symm]
  have old (x) (hx:x∈s) : g x=h x := by
    have ni : x≠i := fun e => fi (e ▸ hx)
    have nj : x≠j := fun e => fj (e ▸ hx)
    simp [g,ni,nj]
  refine ⟨g,?_⟩
  intro x hx y hy xy
  simp only [mem_insert] at hx hy
  rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy
  · exact (xy rfl).elim
  · simpa only [ai,aj] using uv
  · rw [ai,old _ hy]; exact disjoint_of_free R h s _ u (mem_compl.mp (pc hu)) y hy
  · simpa only [ai,aj] using uv.symm
  · exact (xy rfl).elim
  · rw [aj,old _ hy]; exact disjoint_of_free R h s _ v (mem_compl.mp (qc hv)) y hy
  · rw [ai,old _ hx]; exact (disjoint_of_free R h s _ u (mem_compl.mp (pc hu)) x hx).symm
  · rw [aj,old _ hx]; exact (disjoint_of_free R h s _ v (mem_compl.mp (qc hv)) x hx).symm
  · rw [old _ hx,old _ hy]; exact apart x hx y hy xy

theorem tail_budget (R : I → Finset K) (C : Finset K) (ids : List I) (nd : ids.Nodup)
    (inside : ∀i∈ids, R i⊆C) (a b z : ℕ) (test : growthTest z (bill C.card a b)=true) (preSizes : List ℕ)
    (eq : ids.map (fun i => (R i).card)=preSizes++[a,b])
    (good : shared C.card [] preSizes=true) (roomA : (preSizes.map (bill C.card a)).sum+z ≤ 48) (roomB : (preSizes.map (bill C.card b)).sum+z ≤ 48) :
    Placed R ids.toFinset := by
  classical
  obtain ⟨pre,tail,rfl,sizes,rest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨i,tail,rfl,ci,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨j,tail,rfl,cj,rest⟩ := List.map_eq_cons_iff.mp rest
  have nil := List.map_eq_nil_iff.mp rest
  subst tail
  obtain ⟨ndPre,ndLast,dis⟩ := List.nodup_append.mp nd
  have placed := from_shared R C C.card le_rfl pre ndPre (fun x hx => inside x (List.mem_append_left _ hx))
    (sizes ▸ good)
  have fi : i∉pre.toFinset := fun h => dis i (List.mem_toFinset.mp h) i (by simp) rfl
  have fj : j∉pre.toFinset := fun h => dis j (List.mem_toFinset.mp h) j (by simp) rfl
  have ne : i≠j := by simpa using ndLast
  have sum_bound (k : ℕ) (enough : (preSizes.map (bill C.card k)).sum+z ≤ 48) :
      (∑ x∈pre.toFinset,bill C.card k (R x).card)+z ≤ 48 := by
    rw [←sizes,List.map_map] at enough
    simpa only [List.sum_toFinset _ ndPre,Function.comp_def] using enough
  have result := append_budget a b C.card z (bill C.card a b) test R pre.toFinset i j fi fj ne ci cj (by
    simpa only [ci,cj] using difference_cost (R i) (R j) C (inside i (by simp)) (inside j (by simp)) le_rfl) C le_rfl
    (inside i (by simp)) (inside j (by simp)) (fun x hx => inside x (List.mem_append_left _ (List.mem_toFinset.mp hx)))
    (sum_bound a roomA) (sum_bound b roomB) placed
  have same : (pre++[i,j]).toFinset=insert i (insert j pre.toFinset) := by ext; simp
  rwa [same]
end ToroidalSide48Horizontal

namespace ToroidalSide48Horizontal
open Finset ToroidalSide48Profiles

theorem with_post (R : K → Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w)
    (ids : List K) (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (pre post : List ℕ)
    (eq : ids.map (fun i => (R i).card)=pre++post) (cost : shared w pre post=true)
    (start : ∀ us : List K, us.Nodup → (∀i∈us,R i⊆C) → us.map (fun i=>(R i).card)=pre → Placed R us.toFinset) :
    Placed R ids.toFinset := by
  obtain ⟨a,b,rfl,sa,sb⟩ := List.map_eq_append_iff.mp eq
  exact run R C w width b a nd inside (by rwa [sa,sb]) (start a (List.nodup_append.mp nd).1 (fun i hi=>inside i (List.mem_append_left _ hi)) sa)

private theorem listed_pack (R : K → Finset K) (C : Finset K) (ids : List K)
    (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (p : ℕ × List ℕ) (listed : p∈specials)
    (width : C.card ≤ p.1) (eq : ids.map (fun i=>(R i).card)=p.2) : Placed R ids.toFinset := by
  classical
  simp only [specials,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl
  · exact four_quads R ids nd eq
  · exact thirteen_pairs R ids nd eq
  · apply with_post R C 48 width ids nd inside [4,4,4,4] [2] eq (by decide)
    intro ids nd inside eq
    exact four_quads R ids nd eq
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 48≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 3 3 9 (by rw [uc]; decide) [4, 3, 3, 3] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 6≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 4 4 15 (by rw [uc]; decide) [5, 4] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 7≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 5 5 21 (by rw [uc]; decide) [6] eq <;> rw [uc] <;> decide
theorem from_packed (R : K→Finset K) (C : Finset K) (ids : List K) (r : List ℕ)
    (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (eq : ids.map (fun i=>(R i).card)=r)
    (ok : packed C.card r=true) : Placed R ids.toFinset := by
  obtain ⟨p,hp,good⟩ := List.any_eq_true.mp ok
  obtain ⟨width,rows⟩ := of_decide_eq_true good
  exact listed_pack R C ids nd inside p hp width (eq.trans rows)
end ToroidalSide48Horizontal

namespace ToroidalSide48Numeric

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_2_4 : ((colLists 2 4 36).all (fun tail => both (2::2::2::2::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_2_6 : ((colLists 2 6 34).all (fun tail => both (2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_2_7 : ((colLists 2 7 33).all (fun tail => both (2::2::2::2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_2_8 : ((colLists 2 8 32).all (fun tail => both (2::2::2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_2_9 : ((colLists 2 9 31).all (fun tail => both (2::2::2::2::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_2_10 : ((colLists 2 10 30).all (fun tail => both (2::2::2::2::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_2_11 : ((colLists 2 11 29).all (fun tail => both (2::2::2::2::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_2_12 : ((colLists 2 12 28).all (fun tail => both (2::2::2::2::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_2 : ((colLists 3 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<12 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage7_2_2_2_2_4
  · decide +kernel
  · exact coverage7_2_2_2_2_6
  · exact coverage7_2_2_2_2_7
  · exact coverage7_2_2_2_2_8
  · exact coverage7_2_2_2_2_9
  · exact coverage7_2_2_2_2_10
  · exact coverage7_2_2_2_2_11
  · exact coverage7_2_2_2_2_12
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_3_6 : ((colLists 2 6 33).all (fun tail => both (2::2::2::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_3_7 : ((colLists 2 7 32).all (fun tail => both (2::2::2::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_3_8 : ((colLists 2 8 31).all (fun tail => both (2::2::2::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_3_9 : ((colLists 2 9 30).all (fun tail => both (2::2::2::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_3_11 : ((colLists 2 11 28).all (fun tail => both (2::2::2::3::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_3_12 : ((colLists 2 12 27).all (fun tail => both (2::2::2::3::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_3_13 : ((colLists 2 13 26).all (fun tail => both (2::2::2::3::13::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_3 : ((colLists 3 3 39).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<11 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_2_2_2_3_6
  · exact coverage7_2_2_2_3_7
  · exact coverage7_2_2_2_3_8
  · exact coverage7_2_2_2_3_9
  · decide +kernel
  · exact coverage7_2_2_2_3_11
  · exact coverage7_2_2_2_3_12
  · exact coverage7_2_2_2_3_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_4_8 : ((colLists 2 8 30).all (fun tail => both (2::2::2::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_4_9 : ((colLists 2 9 29).all (fun tail => both (2::2::2::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_4_10 : ((colLists 2 10 28).all (fun tail => both (2::2::2::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_4_11 : ((colLists 2 11 27).all (fun tail => both (2::2::2::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_4 : ((colLists 3 4 38).all (fun tail => both (2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_2_2_2_4_8
  · exact coverage7_2_2_2_4_9
  · exact coverage7_2_2_2_4_10
  · exact coverage7_2_2_2_4_11
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_5_11 : ((colLists 2 11 26).all (fun tail => both (2::2::2::5::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_5_12 : ((colLists 2 12 25).all (fun tail => both (2::2::2::5::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_5 : ((colLists 3 5 37).all (fun tail => both (2::2::2::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_2_2_2_5_11
  · exact coverage7_2_2_2_5_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_7 : ((colLists 3 7 35).all (fun tail => both (2::2::2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_8 : ((colLists 3 8 34).all (fun tail => both (2::2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2 : ((colLists 4 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · exact coverage7_2_2_2_2
  · exact coverage7_2_2_2_3
  · exact coverage7_2_2_2_4
  · exact coverage7_2_2_2_5
  · decide +kernel
  · exact coverage7_2_2_2_7
  · exact coverage7_2_2_2_8
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_3_6 : ((colLists 2 6 32).all (fun tail => both (2::2::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_3_7 : ((colLists 2 7 31).all (fun tail => both (2::2::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_3_8 : ((colLists 2 8 30).all (fun tail => both (2::2::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_3_10 : ((colLists 2 10 28).all (fun tail => both (2::2::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_3_11 : ((colLists 2 11 27).all (fun tail => both (2::2::3::3::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_3_12 : ((colLists 2 12 26).all (fun tail => both (2::2::3::3::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_3 : ((colLists 3 3 38).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<10 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_2_2_3_3_6
  · exact coverage7_2_2_3_3_7
  · exact coverage7_2_2_3_3_8
  · decide +kernel
  · exact coverage7_2_2_3_3_10
  · exact coverage7_2_2_3_3_11
  · exact coverage7_2_2_3_3_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_4_8 : ((colLists 2 8 29).all (fun tail => both (2::2::3::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_4_9 : ((colLists 2 9 28).all (fun tail => both (2::2::3::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_4_11 : ((colLists 2 11 26).all (fun tail => both (2::2::3::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_4_12 : ((colLists 2 12 25).all (fun tail => both (2::2::3::4::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_4 : ((colLists 3 4 37).all (fun tail => both (2::2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_2_2_3_4_8
  · exact coverage7_2_2_3_4_9
  · decide +kernel
  · exact coverage7_2_2_3_4_11
  · exact coverage7_2_2_3_4_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_6 : ((colLists 3 6 35).all (fun tail => both (2::2::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_7 : ((colLists 3 7 34).all (fun tail => both (2::2::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_8 : ((colLists 3 8 33).all (fun tail => both (2::2::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_9 : ((colLists 3 9 32).all (fun tail => both (2::2::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3_10 : ((colLists 3 10 31).all (fun tail => both (2::2::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3 : ((colLists 4 3 41).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact coverage7_2_2_3_3
  · exact coverage7_2_2_3_4
  · decide +kernel
  · exact coverage7_2_2_3_6
  · exact coverage7_2_2_3_7
  · exact coverage7_2_2_3_8
  · exact coverage7_2_2_3_9
  · exact coverage7_2_2_3_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_4_4_8 : ((colLists 2 8 28).all (fun tail => both (2::2::4::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_4_4_10 : ((colLists 2 10 26).all (fun tail => both (2::2::4::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_4_4_11 : ((colLists 2 11 25).all (fun tail => both (2::2::4::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_4_4 : ((colLists 3 4 36).all (fun tail => both (2::2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_2_2_4_4_8
  · decide +kernel
  · exact coverage7_2_2_4_4_10
  · exact coverage7_2_2_4_4_11
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_4_6 : ((colLists 3 6 34).all (fun tail => both (2::2::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_4_7 : ((colLists 3 7 33).all (fun tail => both (2::2::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_4_8 : ((colLists 3 8 32).all (fun tail => both (2::2::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_4_10 : ((colLists 3 10 30).all (fun tail => both (2::2::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_4 : ((colLists 4 4 40).all (fun tail => both (2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage7_2_2_4_4
  · decide +kernel
  · exact coverage7_2_2_4_6
  · exact coverage7_2_2_4_7
  · exact coverage7_2_2_4_8
  · decide +kernel
  · exact coverage7_2_2_4_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_5_6 : ((colLists 3 6 33).all (fun tail => both (2::2::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_5_7 : ((colLists 3 7 32).all (fun tail => both (2::2::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_5_9 : ((colLists 3 9 30).all (fun tail => both (2::2::5::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_5 : ((colLists 4 5 39).all (fun tail => both (2::2::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage7_2_2_5_6
  · exact coverage7_2_2_5_7
  · decide +kernel
  · exact coverage7_2_2_5_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_7 : ((colLists 4 7 37).all (fun tail => both (2::2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_8 : ((colLists 4 8 36).all (fun tail => both (2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2 : ((colLists 5 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage7_2_2_2
  · exact coverage7_2_2_3
  · exact coverage7_2_2_4
  · exact coverage7_2_2_5
  · decide +kernel
  · exact coverage7_2_2_7
  · exact coverage7_2_2_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_3_6 : ((colLists 2 6 31).all (fun tail => both (2::3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_3_7 : ((colLists 2 7 30).all (fun tail => both (2::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_3_9 : ((colLists 2 9 28).all (fun tail => both (2::3::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_3_10 : ((colLists 2 10 27).all (fun tail => both (2::3::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_3_11 : ((colLists 2 11 26).all (fun tail => both (2::3::3::3::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_3 : ((colLists 3 3 37).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<10 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_2_3_3_3_6
  · exact coverage7_2_3_3_3_7
  · decide +kernel
  · exact coverage7_2_3_3_3_9
  · exact coverage7_2_3_3_3_10
  · exact coverage7_2_3_3_3_11
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_4_8 : ((colLists 2 8 28).all (fun tail => both (2::3::3::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_4_10 : ((colLists 2 10 26).all (fun tail => both (2::3::3::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_4_11 : ((colLists 2 11 25).all (fun tail => both (2::3::3::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_4 : ((colLists 3 4 36).all (fun tail => both (2::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_2_3_3_4_8
  · decide +kernel
  · exact coverage7_2_3_3_4_10
  · exact coverage7_2_3_3_4_11
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_6 : ((colLists 3 6 34).all (fun tail => both (2::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_7 : ((colLists 3 7 33).all (fun tail => both (2::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_8 : ((colLists 3 8 32).all (fun tail => both (2::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3_10 : ((colLists 3 10 30).all (fun tail => both (2::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3 : ((colLists 4 3 40).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact coverage7_2_3_3_3
  · exact coverage7_2_3_3_4
  · decide +kernel
  · exact coverage7_2_3_3_6
  · exact coverage7_2_3_3_7
  · exact coverage7_2_3_3_8
  · decide +kernel
  · exact coverage7_2_3_3_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_4_4_9 : ((colLists 2 9 26).all (fun tail => both (2::3::4::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_4_4_10 : ((colLists 2 10 25).all (fun tail => both (2::3::4::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_4_4 : ((colLists 3 4 35).all (fun tail => both (2::3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_2_3_4_4_9
  · exact coverage7_2_3_4_4_10
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_4_6 : ((colLists 3 6 33).all (fun tail => both (2::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_4_7 : ((colLists 3 7 32).all (fun tail => both (2::3::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_4_9 : ((colLists 3 9 30).all (fun tail => both (2::3::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_4 : ((colLists 4 4 39).all (fun tail => both (2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage7_2_3_4_4
  · decide +kernel
  · exact coverage7_2_3_4_6
  · exact coverage7_2_3_4_7
  · decide +kernel
  · exact coverage7_2_3_4_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_5_6 : ((colLists 3 6 32).all (fun tail => both (2::3::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_5_7 : ((colLists 3 7 31).all (fun tail => both (2::3::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_5 : ((colLists 4 5 38).all (fun tail => both (2::3::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage7_2_3_5_6
  · exact coverage7_2_3_5_7
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_7 : ((colLists 4 7 36).all (fun tail => both (2::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3 : ((colLists 5 3 43).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage7_2_3_3
  · exact coverage7_2_3_4
  · exact coverage7_2_3_5
  · decide +kernel
  · exact coverage7_2_3_7
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4_4_4_10 : ((colLists 2 10 24).all (fun tail => both (2::4::4::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4_4_4_11 : ((colLists 2 11 23).all (fun tail => both (2::4::4::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4_4_4 : ((colLists 3 4 34).all (fun tail => both (2::4::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_2_4_4_4_10
  · exact coverage7_2_4_4_4_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4_4_6 : ((colLists 3 6 32).all (fun tail => both (2::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4_4_7 : ((colLists 3 7 31).all (fun tail => both (2::4::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4_4 : ((colLists 4 4 38).all (fun tail => both (2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage7_2_4_4_4
  · decide +kernel
  · exact coverage7_2_4_4_6
  · exact coverage7_2_4_4_7
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4_5_6 : ((colLists 3 6 31).all (fun tail => both (2::4::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4_5_8 : ((colLists 3 8 29).all (fun tail => both (2::4::5::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4_5 : ((colLists 4 5 37).all (fun tail => both (2::4::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage7_2_4_5_6
  · decide +kernel
  · exact coverage7_2_4_5_8
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4 : ((colLists 5 4 42).all (fun tail => both (2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage7_2_4_4
  · exact coverage7_2_4_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_5_5_6 : ((colLists 3 6 30).all (fun tail => both (2::5::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_5_5 : ((colLists 4 5 36).all (fun tail => both (2::5::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage7_2_5_5_6
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_5 : ((colLists 5 5 41).all (fun tail => both (2::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage7_2_5_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2 : ((colLists 6 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage7_2_2
  · exact coverage7_2_3
  · exact coverage7_2_4
  · exact coverage7_2_5
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_3_7 : ((colLists 2 7 29).all (fun tail => both (3::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_3_8 : ((colLists 2 8 28).all (fun tail => both (3::3::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_3_9 : ((colLists 2 9 27).all (fun tail => both (3::3::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_3_10 : ((colLists 2 10 26).all (fun tail => both (3::3::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_3_11 : ((colLists 2 11 25).all (fun tail => both (3::3::3::3::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_3_12 : ((colLists 2 12 24).all (fun tail => both (3::3::3::3::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_3 : ((colLists 3 3 36).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<10 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_3_3_3_3_7
  · exact coverage7_3_3_3_3_8
  · exact coverage7_3_3_3_3_9
  · exact coverage7_3_3_3_3_10
  · exact coverage7_3_3_3_3_11
  · exact coverage7_3_3_3_3_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_4_9 : ((colLists 2 9 26).all (fun tail => both (3::3::3::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_4_10 : ((colLists 2 10 25).all (fun tail => both (3::3::3::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_4 : ((colLists 3 4 35).all (fun tail => both (3::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_3_3_3_4_9
  · exact coverage7_3_3_3_4_10
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_6 : ((colLists 3 6 33).all (fun tail => both (3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_7 : ((colLists 3 7 32).all (fun tail => both (3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3_9 : ((colLists 3 9 30).all (fun tail => both (3::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3 : ((colLists 4 3 39).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage7_3_3_3_3
  · exact coverage7_3_3_3_4
  · decide +kernel
  · exact coverage7_3_3_3_6
  · exact coverage7_3_3_3_7
  · decide +kernel
  · exact coverage7_3_3_3_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_4_4_10 : ((colLists 2 10 24).all (fun tail => both (3::3::4::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_4_4_11 : ((colLists 2 11 23).all (fun tail => both (3::3::4::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_4_4 : ((colLists 3 4 34).all (fun tail => both (3::3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage7_3_3_4_4_10
  · exact coverage7_3_3_4_4_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_4_6 : ((colLists 3 6 32).all (fun tail => both (3::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_4_7 : ((colLists 3 7 31).all (fun tail => both (3::3::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_4 : ((colLists 4 4 38).all (fun tail => both (3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage7_3_3_4_4
  · decide +kernel
  · exact coverage7_3_3_4_6
  · exact coverage7_3_3_4_7
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_5_6 : ((colLists 3 6 31).all (fun tail => both (3::3::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_5_8 : ((colLists 3 8 29).all (fun tail => both (3::3::5::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_5 : ((colLists 4 5 37).all (fun tail => both (3::3::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage7_3_3_5_6
  · decide +kernel
  · exact coverage7_3_3_5_8
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3 : ((colLists 5 3 42).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage7_3_3_3
  · exact coverage7_3_3_4
  · exact coverage7_3_3_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_4_4_5 : ((colLists 3 5 32).all (fun tail => both (3::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_4_4_6 : ((colLists 3 6 31).all (fun tail => both (3::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_4_4_7 : ((colLists 3 7 30).all (fun tail => both (3::4::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_4_4_8 : ((colLists 3 8 29).all (fun tail => both (3::4::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_4_4_9 : ((colLists 3 9 28).all (fun tail => both (3::4::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_4_4 : ((colLists 4 4 37).all (fun tail => both (3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage7_3_4_4_5
  · exact coverage7_3_4_4_6
  · exact coverage7_3_4_4_7
  · exact coverage7_3_4_4_8
  · exact coverage7_3_4_4_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_4_5_6 : ((colLists 3 6 30).all (fun tail => both (3::4::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_4_5 : ((colLists 4 5 36).all (fun tail => both (3::4::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage7_3_4_5_6
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_4 : ((colLists 5 4 41).all (fun tail => both (3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage7_3_4_4
  · exact coverage7_3_4_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_5_5_7 : ((colLists 3 7 28).all (fun tail => both (3::5::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_5_5 : ((colLists 4 5 35).all (fun tail => both (3::5::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage7_3_5_5_7
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_5 : ((colLists 5 5 40).all (fun tail => both (3::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage7_3_5_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3 : ((colLists 6 3 45).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage7_3_3
  · exact coverage7_3_4
  · exact coverage7_3_5
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_4_4_5 : ((colLists 3 5 31).all (fun tail => both (4::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_4_4_6 : ((colLists 3 6 30).all (fun tail => both (4::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_4_4_7 : ((colLists 3 7 29).all (fun tail => both (4::4::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_4_4_9 : ((colLists 3 9 27).all (fun tail => both (4::4::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_4_4 : ((colLists 4 4 36).all (fun tail => both (4::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage7_4_4_4_5
  · exact coverage7_4_4_4_6
  · exact coverage7_4_4_4_7
  · decide +kernel
  · exact coverage7_4_4_4_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_4_5_7 : ((colLists 3 7 28).all (fun tail => both (4::4::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_4_5 : ((colLists 4 5 35).all (fun tail => both (4::4::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage7_4_4_5_7
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_4 : ((colLists 5 4 40).all (fun tail => both (4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage7_4_4_4
  · exact coverage7_4_4_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_5_6 : ((colLists 4 6 33).all (fun tail => both (4::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_5_7 : ((colLists 4 7 32).all (fun tail => both (4::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_5 : ((colLists 5 5 39).all (fun tail => both (4::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage7_4_5_6
  · exact coverage7_4_5_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4 : ((colLists 6 4 44).all (fun tail => both (4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage7_4_4
  · exact coverage7_4_5
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_5_5_6 : ((colLists 4 6 32).all (fun tail => both (5::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_5_5 : ((colLists 5 5 38).all (fun tail => both (5::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage7_5_5_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_5 : ((colLists 6 5 43).all (fun tail => both (5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage7_5_5
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage7 : ((colLists 7 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage7_2
  · exact coverage7_3
  · exact coverage7_4
  · exact coverage7_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_2_5 : ((colLists 2 5 33).all (fun tail => both (2::2::2::2::2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_2_6 : ((colLists 2 6 32).all (fun tail => both (2::2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_2_7 : ((colLists 2 7 31).all (fun tail => both (2::2::2::2::2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_2_8 : ((colLists 2 8 30).all (fun tail => both (2::2::2::2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_2_9 : ((colLists 2 9 29).all (fun tail => both (2::2::2::2::2::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_2_10 : ((colLists 2 10 28).all (fun tail => both (2::2::2::2::2::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_2_11 : ((colLists 2 11 27).all (fun tail => both (2::2::2::2::2::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_2 : ((colLists 3 2 38).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<11 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage8_2_2_2_2_2_5
  · exact coverage8_2_2_2_2_2_6
  · exact coverage8_2_2_2_2_2_7
  · exact coverage8_2_2_2_2_2_8
  · exact coverage8_2_2_2_2_2_9
  · exact coverage8_2_2_2_2_2_10
  · exact coverage8_2_2_2_2_2_11
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_3_6 : ((colLists 2 6 31).all (fun tail => both (2::2::2::2::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_3_7 : ((colLists 2 7 30).all (fun tail => both (2::2::2::2::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_3_9 : ((colLists 2 9 28).all (fun tail => both (2::2::2::2::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_3_10 : ((colLists 2 10 27).all (fun tail => both (2::2::2::2::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_3_11 : ((colLists 2 11 26).all (fun tail => both (2::2::2::2::3::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_3 : ((colLists 3 3 37).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<10 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage8_2_2_2_2_3_6
  · exact coverage8_2_2_2_2_3_7
  · decide +kernel
  · exact coverage8_2_2_2_2_3_9
  · exact coverage8_2_2_2_2_3_10
  · exact coverage8_2_2_2_2_3_11
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_4_8 : ((colLists 2 8 28).all (fun tail => both (2::2::2::2::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_4_10 : ((colLists 2 10 26).all (fun tail => both (2::2::2::2::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_4_11 : ((colLists 2 11 25).all (fun tail => both (2::2::2::2::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_4 : ((colLists 3 4 36).all (fun tail => both (2::2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage8_2_2_2_2_4_8
  · decide +kernel
  · exact coverage8_2_2_2_2_4_10
  · exact coverage8_2_2_2_2_4_11
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_6 : ((colLists 3 6 34).all (fun tail => both (2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_7 : ((colLists 3 7 33).all (fun tail => both (2::2::2::2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_8 : ((colLists 3 8 32).all (fun tail => both (2::2::2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2_10 : ((colLists 3 10 30).all (fun tail => both (2::2::2::2::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2 : ((colLists 4 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · exact coverage8_2_2_2_2_2
  · exact coverage8_2_2_2_2_3
  · exact coverage8_2_2_2_2_4
  · decide +kernel
  · exact coverage8_2_2_2_2_6
  · exact coverage8_2_2_2_2_7
  · exact coverage8_2_2_2_2_8
  · decide +kernel
  · exact coverage8_2_2_2_2_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_3_7 : ((colLists 2 7 29).all (fun tail => both (2::2::2::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_3_8 : ((colLists 2 8 28).all (fun tail => both (2::2::2::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_3_9 : ((colLists 2 9 27).all (fun tail => both (2::2::2::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_3_10 : ((colLists 2 10 26).all (fun tail => both (2::2::2::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_3_11 : ((colLists 2 11 25).all (fun tail => both (2::2::2::3::3::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_3_12 : ((colLists 2 12 24).all (fun tail => both (2::2::2::3::3::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_3 : ((colLists 3 3 36).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<10 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage8_2_2_2_3_3_7
  · exact coverage8_2_2_2_3_3_8
  · exact coverage8_2_2_2_3_3_9
  · exact coverage8_2_2_2_3_3_10
  · exact coverage8_2_2_2_3_3_11
  · exact coverage8_2_2_2_3_3_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_4_9 : ((colLists 2 9 26).all (fun tail => both (2::2::2::3::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_4_10 : ((colLists 2 10 25).all (fun tail => both (2::2::2::3::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_4 : ((colLists 3 4 35).all (fun tail => both (2::2::2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage8_2_2_2_3_4_9
  · exact coverage8_2_2_2_3_4_10
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_6 : ((colLists 3 6 33).all (fun tail => both (2::2::2::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_7 : ((colLists 3 7 32).all (fun tail => both (2::2::2::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3_9 : ((colLists 3 9 30).all (fun tail => both (2::2::2::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3 : ((colLists 4 3 39).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage8_2_2_2_3_3
  · exact coverage8_2_2_2_3_4
  · decide +kernel
  · exact coverage8_2_2_2_3_6
  · exact coverage8_2_2_2_3_7
  · decide +kernel
  · exact coverage8_2_2_2_3_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_4_4_10 : ((colLists 2 10 24).all (fun tail => both (2::2::2::4::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_4_4_11 : ((colLists 2 11 23).all (fun tail => both (2::2::2::4::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_4_4 : ((colLists 3 4 34).all (fun tail => both (2::2::2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage8_2_2_2_4_4_10
  · exact coverage8_2_2_2_4_4_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_4_6 : ((colLists 3 6 32).all (fun tail => both (2::2::2::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_4_7 : ((colLists 3 7 31).all (fun tail => both (2::2::2::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_4 : ((colLists 4 4 38).all (fun tail => both (2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage8_2_2_2_4_4
  · decide +kernel
  · exact coverage8_2_2_2_4_6
  · exact coverage8_2_2_2_4_7
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_5_6 : ((colLists 3 6 31).all (fun tail => both (2::2::2::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_5_8 : ((colLists 3 8 29).all (fun tail => both (2::2::2::5::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_5 : ((colLists 4 5 37).all (fun tail => both (2::2::2::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_2_2_2_5_6
  · decide +kernel
  · exact coverage8_2_2_2_5_8
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2 : ((colLists 5 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage8_2_2_2_2
  · exact coverage8_2_2_2_3
  · exact coverage8_2_2_2_4
  · exact coverage8_2_2_2_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3_3_7 : ((colLists 2 7 28).all (fun tail => both (2::2::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3_3_8 : ((colLists 2 8 27).all (fun tail => both (2::2::3::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3_3_9 : ((colLists 2 9 26).all (fun tail => both (2::2::3::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3_3_10 : ((colLists 2 10 25).all (fun tail => both (2::2::3::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3_3 : ((colLists 3 3 35).all (fun tail => both (2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage8_2_2_3_3_3_7
  · exact coverage8_2_2_3_3_3_8
  · exact coverage8_2_2_3_3_3_9
  · exact coverage8_2_2_3_3_3_10
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3_4_10 : ((colLists 2 10 24).all (fun tail => both (2::2::3::3::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3_4_11 : ((colLists 2 11 23).all (fun tail => both (2::2::3::3::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3_4 : ((colLists 3 4 34).all (fun tail => both (2::2::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage8_2_2_3_3_4_10
  · exact coverage8_2_2_3_3_4_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3_6 : ((colLists 3 6 32).all (fun tail => both (2::2::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3_7 : ((colLists 3 7 31).all (fun tail => both (2::2::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3 : ((colLists 4 3 38).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage8_2_2_3_3_3
  · exact coverage8_2_2_3_3_4
  · decide +kernel
  · exact coverage8_2_2_3_3_6
  · exact coverage8_2_2_3_3_7
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_4_5 : ((colLists 3 5 32).all (fun tail => both (2::2::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_4_6 : ((colLists 3 6 31).all (fun tail => both (2::2::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_4_7 : ((colLists 3 7 30).all (fun tail => both (2::2::3::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_4_8 : ((colLists 3 8 29).all (fun tail => both (2::2::3::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_4_9 : ((colLists 3 9 28).all (fun tail => both (2::2::3::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_4 : ((colLists 4 4 37).all (fun tail => both (2::2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_2_2_3_4_5
  · exact coverage8_2_2_3_4_6
  · exact coverage8_2_2_3_4_7
  · exact coverage8_2_2_3_4_8
  · exact coverage8_2_2_3_4_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_5_6 : ((colLists 3 6 30).all (fun tail => both (2::2::3::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_5 : ((colLists 4 5 36).all (fun tail => both (2::2::3::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_2_2_3_5_6
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3 : ((colLists 5 3 41).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage8_2_2_3_3
  · exact coverage8_2_2_3_4
  · exact coverage8_2_2_3_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_4_4_5 : ((colLists 3 5 31).all (fun tail => both (2::2::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_4_4_6 : ((colLists 3 6 30).all (fun tail => both (2::2::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_4_4_7 : ((colLists 3 7 29).all (fun tail => both (2::2::4::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_4_4_9 : ((colLists 3 9 27).all (fun tail => both (2::2::4::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_4_4 : ((colLists 4 4 36).all (fun tail => both (2::2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_2_2_4_4_5
  · exact coverage8_2_2_4_4_6
  · exact coverage8_2_2_4_4_7
  · decide +kernel
  · exact coverage8_2_2_4_4_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_4_5_7 : ((colLists 3 7 28).all (fun tail => both (2::2::4::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_4_5 : ((colLists 4 5 35).all (fun tail => both (2::2::4::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage8_2_2_4_5_7
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_4 : ((colLists 5 4 40).all (fun tail => both (2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage8_2_2_4_4
  · exact coverage8_2_2_4_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_5_6 : ((colLists 4 6 33).all (fun tail => both (2::2::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_5_7 : ((colLists 4 7 32).all (fun tail => both (2::2::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_5 : ((colLists 5 5 39).all (fun tail => both (2::2::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_2_2_5_6
  · exact coverage8_2_2_5_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2 : ((colLists 6 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage8_2_2_2
  · exact coverage8_2_2_3
  · exact coverage8_2_2_4
  · exact coverage8_2_2_5
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3_3_7 : ((colLists 2 7 27).all (fun tail => both (2::3::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3_3_8 : ((colLists 2 8 26).all (fun tail => both (2::3::3::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3_3_10 : ((colLists 2 10 24).all (fun tail => both (2::3::3::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3_3_11 : ((colLists 2 11 23).all (fun tail => both (2::3::3::3::3::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3_3 : ((colLists 3 3 34).all (fun tail => both (2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage8_2_3_3_3_3_7
  · exact coverage8_2_3_3_3_3_8
  · decide +kernel
  · exact coverage8_2_3_3_3_3_10
  · exact coverage8_2_3_3_3_3_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3_5 : ((colLists 3 5 32).all (fun tail => both (2::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3_6 : ((colLists 3 6 31).all (fun tail => both (2::3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3_7 : ((colLists 3 7 30).all (fun tail => both (2::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3_8 : ((colLists 3 8 29).all (fun tail => both (2::3::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3_9 : ((colLists 3 9 28).all (fun tail => both (2::3::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3 : ((colLists 4 3 37).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage8_2_3_3_3_3
  · decide +kernel
  · exact coverage8_2_3_3_3_5
  · exact coverage8_2_3_3_3_6
  · exact coverage8_2_3_3_3_7
  · exact coverage8_2_3_3_3_8
  · exact coverage8_2_3_3_3_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_4_5 : ((colLists 3 5 31).all (fun tail => both (2::3::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_4_6 : ((colLists 3 6 30).all (fun tail => both (2::3::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_4_7 : ((colLists 3 7 29).all (fun tail => both (2::3::3::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_4_9 : ((colLists 3 9 27).all (fun tail => both (2::3::3::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_4 : ((colLists 4 4 36).all (fun tail => both (2::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_2_3_3_4_5
  · exact coverage8_2_3_3_4_6
  · exact coverage8_2_3_3_4_7
  · decide +kernel
  · exact coverage8_2_3_3_4_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_5_7 : ((colLists 3 7 28).all (fun tail => both (2::3::3::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_5 : ((colLists 4 5 35).all (fun tail => both (2::3::3::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage8_2_3_3_5_7
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3 : ((colLists 5 3 40).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage8_2_3_3_3
  · exact coverage8_2_3_3_4
  · exact coverage8_2_3_3_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_4_4_5 : ((colLists 3 5 30).all (fun tail => both (2::3::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_4_4_6 : ((colLists 3 6 29).all (fun tail => both (2::3::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_4_4_8 : ((colLists 3 8 27).all (fun tail => both (2::3::4::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_4_4 : ((colLists 4 4 35).all (fun tail => both (2::3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_2_3_4_4_5
  · exact coverage8_2_3_4_4_6
  · decide +kernel
  · exact coverage8_2_3_4_4_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_4_6 : ((colLists 4 6 33).all (fun tail => both (2::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_4_7 : ((colLists 4 7 32).all (fun tail => both (2::3::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_4 : ((colLists 5 4 39).all (fun tail => both (2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_2_3_4_4
  · decide +kernel
  · exact coverage8_2_3_4_6
  · exact coverage8_2_3_4_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_5_6 : ((colLists 4 6 32).all (fun tail => both (2::3::5::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_5 : ((colLists 5 5 38).all (fun tail => both (2::3::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_2_3_5_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3 : ((colLists 6 3 43).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage8_2_3_3
  · exact coverage8_2_3_4
  · exact coverage8_2_3_5
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_4_4_4_5 : ((colLists 3 5 29).all (fun tail => both (2::4::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_4_4_4_6 : ((colLists 3 6 28).all (fun tail => both (2::4::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_4_4_4 : ((colLists 4 4 34).all (fun tail => both (2::4::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_2_4_4_4_5
  · exact coverage8_2_4_4_4_6
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_4_4_6 : ((colLists 4 6 32).all (fun tail => both (2::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_4_4 : ((colLists 5 4 38).all (fun tail => both (2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_2_4_4_4
  · decide +kernel
  · exact coverage8_2_4_4_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_4_6 : ((colLists 5 6 36).all (fun tail => both (2::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_4 : ((colLists 6 4 42).all (fun tail => both (2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_2_4_4
  · decide +kernel
  · exact coverage8_2_4_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_6 : ((colLists 6 6 40).all (fun tail => both (2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2 : ((colLists 7 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage8_2_2
  · exact coverage8_2_3
  · exact coverage8_2_4
  · decide +kernel
  · exact coverage8_2_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_3_3_7 : ((colLists 2 7 26).all (fun tail => both (3::3::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_3_3_9 : ((colLists 2 9 24).all (fun tail => both (3::3::3::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_3_3_10 : ((colLists 2 10 23).all (fun tail => both (3::3::3::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_3_3 : ((colLists 3 3 33).all (fun tail => both (3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage8_3_3_3_3_3_7
  · decide +kernel
  · exact coverage8_3_3_3_3_3_9
  · exact coverage8_3_3_3_3_3_10
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_3_5 : ((colLists 3 5 31).all (fun tail => both (3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_3_6 : ((colLists 3 6 30).all (fun tail => both (3::3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_3_7 : ((colLists 3 7 29).all (fun tail => both (3::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_3_9 : ((colLists 3 9 27).all (fun tail => both (3::3::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_3 : ((colLists 4 3 36).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage8_3_3_3_3_3
  · decide +kernel
  · exact coverage8_3_3_3_3_5
  · exact coverage8_3_3_3_3_6
  · exact coverage8_3_3_3_3_7
  · decide +kernel
  · exact coverage8_3_3_3_3_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_4_5 : ((colLists 3 5 30).all (fun tail => both (3::3::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_4_6 : ((colLists 3 6 29).all (fun tail => both (3::3::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_4_8 : ((colLists 3 8 27).all (fun tail => both (3::3::3::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_4 : ((colLists 4 4 35).all (fun tail => both (3::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_3_3_3_4_5
  · exact coverage8_3_3_3_4_6
  · decide +kernel
  · exact coverage8_3_3_3_4_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_6 : ((colLists 4 6 33).all (fun tail => both (3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_7 : ((colLists 4 7 32).all (fun tail => both (3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3 : ((colLists 5 3 39).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage8_3_3_3_3
  · exact coverage8_3_3_3_4
  · decide +kernel
  · exact coverage8_3_3_3_6
  · exact coverage8_3_3_3_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_4_4_5 : ((colLists 3 5 29).all (fun tail => both (3::3::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_4_4_6 : ((colLists 3 6 28).all (fun tail => both (3::3::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_4_4 : ((colLists 4 4 34).all (fun tail => both (3::3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_3_3_4_4_5
  · exact coverage8_3_3_4_4_6
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_4_6 : ((colLists 4 6 32).all (fun tail => both (3::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_4 : ((colLists 5 4 38).all (fun tail => both (3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_3_3_4_4
  · decide +kernel
  · exact coverage8_3_3_4_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_6 : ((colLists 5 6 36).all (fun tail => both (3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3 : ((colLists 6 3 42).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage8_3_3_3
  · exact coverage8_3_3_4
  · decide +kernel
  · exact coverage8_3_3_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_4_4_4_5 : ((colLists 3 5 28).all (fun tail => both (3::4::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_4_4_4_7 : ((colLists 3 7 26).all (fun tail => both (3::4::4::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_4_4_4 : ((colLists 4 4 33).all (fun tail => both (3::4::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_3_4_4_4_5
  · decide +kernel
  · exact coverage8_3_4_4_4_7
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_4_4 : ((colLists 5 4 37).all (fun tail => both (3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_3_4_4_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_4 : ((colLists 6 4 41).all (fun tail => both (3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage8_3_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3 : ((colLists 7 3 45).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_3_3
  · exact coverage8_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_4_4_4_4_5 : ((colLists 3 5 27).all (fun tail => both (4::4::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_4_4_4_4 : ((colLists 4 4 32).all (fun tail => both (4::4::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage8_4_4_4_4_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_4_4_4 : ((colLists 5 4 36).all (fun tail => both (4::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_4_4_4_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_4_4 : ((colLists 6 4 40).all (fun tail => both (4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage8_4_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_4 : ((colLists 7 4 44).all (fun tail => both (4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage8_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage8 : ((colLists 8 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage8_2
  · exact coverage8_3
  · exact coverage8_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_2_5 : ((colLists 2 5 31).all (fun tail => both (2::2::2::2::2::2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_2_6 : ((colLists 2 6 30).all (fun tail => both (2::2::2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_2_7 : ((colLists 2 7 29).all (fun tail => both (2::2::2::2::2::2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_2_8 : ((colLists 2 8 28).all (fun tail => both (2::2::2::2::2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_2_10 : ((colLists 2 10 26).all (fun tail => both (2::2::2::2::2::2::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_2_11 : ((colLists 2 11 25).all (fun tail => both (2::2::2::2::2::2::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_2_12 : ((colLists 2 12 24).all (fun tail => both (2::2::2::2::2::2::12::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_2 : ((colLists 3 2 36).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<11 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage9_2_2_2_2_2_2_5
  · exact coverage9_2_2_2_2_2_2_6
  · exact coverage9_2_2_2_2_2_2_7
  · exact coverage9_2_2_2_2_2_2_8
  · decide +kernel
  · exact coverage9_2_2_2_2_2_2_10
  · exact coverage9_2_2_2_2_2_2_11
  · exact coverage9_2_2_2_2_2_2_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_3_7 : ((colLists 2 7 28).all (fun tail => both (2::2::2::2::2::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_3_8 : ((colLists 2 8 27).all (fun tail => both (2::2::2::2::2::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_3_9 : ((colLists 2 9 26).all (fun tail => both (2::2::2::2::2::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_3_10 : ((colLists 2 10 25).all (fun tail => both (2::2::2::2::2::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_3 : ((colLists 3 3 35).all (fun tail => both (2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage9_2_2_2_2_2_3_7
  · exact coverage9_2_2_2_2_2_3_8
  · exact coverage9_2_2_2_2_2_3_9
  · exact coverage9_2_2_2_2_2_3_10
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_4_10 : ((colLists 2 10 24).all (fun tail => both (2::2::2::2::2::4::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_4_11 : ((colLists 2 11 23).all (fun tail => both (2::2::2::2::2::4::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_4 : ((colLists 3 4 34).all (fun tail => both (2::2::2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage9_2_2_2_2_2_4_10
  · exact coverage9_2_2_2_2_2_4_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_6 : ((colLists 3 6 32).all (fun tail => both (2::2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2_7 : ((colLists 3 7 31).all (fun tail => both (2::2::2::2::2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2 : ((colLists 4 2 38).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact coverage9_2_2_2_2_2_2
  · exact coverage9_2_2_2_2_2_3
  · exact coverage9_2_2_2_2_2_4
  · decide +kernel
  · exact coverage9_2_2_2_2_2_6
  · exact coverage9_2_2_2_2_2_7
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3_3_7 : ((colLists 2 7 27).all (fun tail => both (2::2::2::2::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3_3_8 : ((colLists 2 8 26).all (fun tail => both (2::2::2::2::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3_3_10 : ((colLists 2 10 24).all (fun tail => both (2::2::2::2::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3_3_11 : ((colLists 2 11 23).all (fun tail => both (2::2::2::2::3::3::11::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3_3 : ((colLists 3 3 34).all (fun tail => both (2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage9_2_2_2_2_3_3_7
  · exact coverage9_2_2_2_2_3_3_8
  · decide +kernel
  · exact coverage9_2_2_2_2_3_3_10
  · exact coverage9_2_2_2_2_3_3_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3_5 : ((colLists 3 5 32).all (fun tail => both (2::2::2::2::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3_6 : ((colLists 3 6 31).all (fun tail => both (2::2::2::2::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3_7 : ((colLists 3 7 30).all (fun tail => both (2::2::2::2::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3_8 : ((colLists 3 8 29).all (fun tail => both (2::2::2::2::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3_9 : ((colLists 3 9 28).all (fun tail => both (2::2::2::2::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3 : ((colLists 4 3 37).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage9_2_2_2_2_3_3
  · decide +kernel
  · exact coverage9_2_2_2_2_3_5
  · exact coverage9_2_2_2_2_3_6
  · exact coverage9_2_2_2_2_3_7
  · exact coverage9_2_2_2_2_3_8
  · exact coverage9_2_2_2_2_3_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_4_5 : ((colLists 3 5 31).all (fun tail => both (2::2::2::2::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_4_6 : ((colLists 3 6 30).all (fun tail => both (2::2::2::2::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_4_7 : ((colLists 3 7 29).all (fun tail => both (2::2::2::2::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_4_9 : ((colLists 3 9 27).all (fun tail => both (2::2::2::2::4::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_4 : ((colLists 4 4 36).all (fun tail => both (2::2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_2_2_2_2_4_5
  · exact coverage9_2_2_2_2_4_6
  · exact coverage9_2_2_2_2_4_7
  · decide +kernel
  · exact coverage9_2_2_2_2_4_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_5_7 : ((colLists 3 7 28).all (fun tail => both (2::2::2::2::5::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_5 : ((colLists 4 5 35).all (fun tail => both (2::2::2::2::5::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage9_2_2_2_2_5_7
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2 : ((colLists 5 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage9_2_2_2_2_2
  · exact coverage9_2_2_2_2_3
  · exact coverage9_2_2_2_2_4
  · exact coverage9_2_2_2_2_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_3_3_7 : ((colLists 2 7 26).all (fun tail => both (2::2::2::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_3_3_9 : ((colLists 2 9 24).all (fun tail => both (2::2::2::3::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_3_3_10 : ((colLists 2 10 23).all (fun tail => both (2::2::2::3::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_3_3 : ((colLists 3 3 33).all (fun tail => both (2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage9_2_2_2_3_3_3_7
  · decide +kernel
  · exact coverage9_2_2_2_3_3_3_9
  · exact coverage9_2_2_2_3_3_3_10
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_3_5 : ((colLists 3 5 31).all (fun tail => both (2::2::2::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_3_6 : ((colLists 3 6 30).all (fun tail => both (2::2::2::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_3_7 : ((colLists 3 7 29).all (fun tail => both (2::2::2::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_3_9 : ((colLists 3 9 27).all (fun tail => both (2::2::2::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_3 : ((colLists 4 3 36).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage9_2_2_2_3_3_3
  · decide +kernel
  · exact coverage9_2_2_2_3_3_5
  · exact coverage9_2_2_2_3_3_6
  · exact coverage9_2_2_2_3_3_7
  · decide +kernel
  · exact coverage9_2_2_2_3_3_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_4_5 : ((colLists 3 5 30).all (fun tail => both (2::2::2::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_4_6 : ((colLists 3 6 29).all (fun tail => both (2::2::2::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_4_8 : ((colLists 3 8 27).all (fun tail => both (2::2::2::3::4::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_4 : ((colLists 4 4 35).all (fun tail => both (2::2::2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_2_2_2_3_4_5
  · exact coverage9_2_2_2_3_4_6
  · decide +kernel
  · exact coverage9_2_2_2_3_4_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_6 : ((colLists 4 6 33).all (fun tail => both (2::2::2::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_7 : ((colLists 4 7 32).all (fun tail => both (2::2::2::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3 : ((colLists 5 3 39).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage9_2_2_2_3_3
  · exact coverage9_2_2_2_3_4
  · decide +kernel
  · exact coverage9_2_2_2_3_6
  · exact coverage9_2_2_2_3_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_4_4_5 : ((colLists 3 5 29).all (fun tail => both (2::2::2::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_4_4_6 : ((colLists 3 6 28).all (fun tail => both (2::2::2::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_4_4 : ((colLists 4 4 34).all (fun tail => both (2::2::2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_2_2_2_4_4_5
  · exact coverage9_2_2_2_4_4_6
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_4_6 : ((colLists 4 6 32).all (fun tail => both (2::2::2::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_4 : ((colLists 5 4 38).all (fun tail => both (2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_2_2_4_4
  · decide +kernel
  · exact coverage9_2_2_2_4_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_6 : ((colLists 5 6 36).all (fun tail => both (2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2 : ((colLists 6 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage9_2_2_2_2
  · exact coverage9_2_2_2_3
  · exact coverage9_2_2_2_4
  · decide +kernel
  · exact coverage9_2_2_2_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_3_3_8 : ((colLists 2 8 24).all (fun tail => both (2::2::3::3::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_3_3_9 : ((colLists 2 9 23).all (fun tail => both (2::2::3::3::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_3_3 : ((colLists 3 3 32).all (fun tail => both (2::2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage9_2_2_3_3_3_3_8
  · exact coverage9_2_2_3_3_3_3_9
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_3_5 : ((colLists 3 5 30).all (fun tail => both (2::2::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_3_6 : ((colLists 3 6 29).all (fun tail => both (2::2::3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_3_8 : ((colLists 3 8 27).all (fun tail => both (2::2::3::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_3 : ((colLists 4 3 35).all (fun tail => both (2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage9_2_2_3_3_3_3
  · decide +kernel
  · exact coverage9_2_2_3_3_3_5
  · exact coverage9_2_2_3_3_3_6
  · decide +kernel
  · exact coverage9_2_2_3_3_3_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_4_5 : ((colLists 3 5 29).all (fun tail => both (2::2::3::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_4_6 : ((colLists 3 6 28).all (fun tail => both (2::2::3::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_4 : ((colLists 4 4 34).all (fun tail => both (2::2::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_2_2_3_3_4_5
  · exact coverage9_2_2_3_3_4_6
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_6 : ((colLists 4 6 32).all (fun tail => both (2::2::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3 : ((colLists 5 3 38).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage9_2_2_3_3_3
  · exact coverage9_2_2_3_3_4
  · decide +kernel
  · exact coverage9_2_2_3_3_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_4_4_5 : ((colLists 3 5 28).all (fun tail => both (2::2::3::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_4_4_7 : ((colLists 3 7 26).all (fun tail => both (2::2::3::4::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_4_4 : ((colLists 4 4 33).all (fun tail => both (2::2::3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_2_2_3_4_4_5
  · decide +kernel
  · exact coverage9_2_2_3_4_4_7
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_4 : ((colLists 5 4 37).all (fun tail => both (2::2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_2_3_4_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3 : ((colLists 6 3 41).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_2_3_3
  · exact coverage9_2_2_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_4_4_4_5 : ((colLists 3 5 27).all (fun tail => both (2::2::4::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_4_4_4 : ((colLists 4 4 32).all (fun tail => both (2::2::4::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_2_2_4_4_4_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_4_4 : ((colLists 5 4 36).all (fun tail => both (2::2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_2_4_4_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_4 : ((colLists 6 4 40).all (fun tail => both (2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_2_2_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2 : ((colLists 7 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage9_2_2_2
  · exact coverage9_2_2_3
  · exact coverage9_2_2_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3_3_3_9 : ((colLists 2 9 22).all (fun tail => both (2::3::3::3::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3_3_3_10 : ((colLists 2 10 21).all (fun tail => both (2::3::3::3::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3_3_3 : ((colLists 3 3 31).all (fun tail => both (2::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage9_2_3_3_3_3_3_9
  · exact coverage9_2_3_3_3_3_3_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3_3_5 : ((colLists 3 5 29).all (fun tail => both (2::3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3_3_6 : ((colLists 3 6 28).all (fun tail => both (2::3::3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3_3 : ((colLists 4 3 34).all (fun tail => both (2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage9_2_3_3_3_3_3
  · decide +kernel
  · exact coverage9_2_3_3_3_3_5
  · exact coverage9_2_3_3_3_3_6
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3_4_5 : ((colLists 3 5 28).all (fun tail => both (2::3::3::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3_4_7 : ((colLists 3 7 26).all (fun tail => both (2::3::3::3::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3_4 : ((colLists 4 4 33).all (fun tail => both (2::3::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_2_3_3_3_4_5
  · decide +kernel
  · exact coverage9_2_3_3_3_4_7
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3 : ((colLists 5 3 37).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage9_2_3_3_3_3
  · exact coverage9_2_3_3_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_4_4_5 : ((colLists 3 5 27).all (fun tail => both (2::3::3::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_4_4 : ((colLists 4 4 32).all (fun tail => both (2::3::3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_2_3_3_4_4_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_4 : ((colLists 5 4 36).all (fun tail => both (2::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_3_3_4_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3 : ((colLists 6 3 40).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_3_3_3
  · exact coverage9_2_3_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_4_4_4_6 : ((colLists 3 6 25).all (fun tail => both (2::3::4::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_4_4_4 : ((colLists 4 4 31).all (fun tail => both (2::3::4::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage9_2_3_4_4_4_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_4_4 : ((colLists 5 4 35).all (fun tail => both (2::3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_3_4_4_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_4 : ((colLists 6 4 39).all (fun tail => both (2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_2_3_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3 : ((colLists 7 3 43).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_3_3
  · exact coverage9_2_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_4_4_4_5 : ((colLists 4 5 29).all (fun tail => both (2::4::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_4_4_4_6 : ((colLists 4 6 28).all (fun tail => both (2::4::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_4_4_4 : ((colLists 5 4 34).all (fun tail => both (2::4::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_2_4_4_4_5
  · exact coverage9_2_4_4_4_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_4_4 : ((colLists 6 4 38).all (fun tail => both (2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_2_4_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_4 : ((colLists 7 4 42).all (fun tail => both (2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_2_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2 : ((colLists 8 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_2
  · exact coverage9_2_3
  · exact coverage9_2_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_3_3_4 : ((colLists 3 4 29).all (fun tail => both (3::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_3_3_5 : ((colLists 3 5 28).all (fun tail => both (3::3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_3_3_6 : ((colLists 3 6 27).all (fun tail => both (3::3::3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_3_3_7 : ((colLists 3 7 26).all (fun tail => both (3::3::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_3_3_8 : ((colLists 3 8 25).all (fun tail => both (3::3::3::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_3_3 : ((colLists 4 3 33).all (fun tail => both (3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_3_3_3_3_3_4
  · exact coverage9_3_3_3_3_3_5
  · exact coverage9_3_3_3_3_3_6
  · exact coverage9_3_3_3_3_3_7
  · exact coverage9_3_3_3_3_3_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_3_4_5 : ((colLists 3 5 27).all (fun tail => both (3::3::3::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_3_4 : ((colLists 4 4 32).all (fun tail => both (3::3::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_3_3_3_3_4_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_3 : ((colLists 5 3 36).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage9_3_3_3_3_3
  · exact coverage9_3_3_3_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_4_4_6 : ((colLists 3 6 25).all (fun tail => both (3::3::3::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_4_4 : ((colLists 4 4 31).all (fun tail => both (3::3::3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage9_3_3_3_4_4_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_4 : ((colLists 5 4 35).all (fun tail => both (3::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_3_3_3_4_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3 : ((colLists 6 3 39).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_3_3_3_3
  · exact coverage9_3_3_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_4_4_5 : ((colLists 4 5 29).all (fun tail => both (3::3::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_4_4_6 : ((colLists 4 6 28).all (fun tail => both (3::3::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_4_4 : ((colLists 5 4 34).all (fun tail => both (3::3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_3_3_4_4_5
  · exact coverage9_3_3_4_4_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_4 : ((colLists 6 4 38).all (fun tail => both (3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_3_3_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3 : ((colLists 7 3 42).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_3_3_3
  · exact coverage9_3_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_4_4_4_5 : ((colLists 4 5 28).all (fun tail => both (3::4::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_4_4_4 : ((colLists 5 4 33).all (fun tail => both (3::4::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_3_4_4_4_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_4_4 : ((colLists 6 4 37).all (fun tail => both (3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_3_4_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_4 : ((colLists 7 4 41).all (fun tail => both (3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage9_3_4_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3 : ((colLists 8 3 45).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_3_3
  · exact coverage9_3_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_4_4_4_5 : ((colLists 5 5 31).all (fun tail => both (4::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_4_4_4 : ((colLists 6 4 36).all (fun tail => both (4::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage9_4_4_4_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_4_4 : ((colLists 7 4 40).all (fun tail => both (4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage9_4_4_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_4 : ((colLists 8 4 44).all (fun tail => both (4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage9_4_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage9 : ((colLists 9 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2
  · exact coverage9_3
  · exact coverage9_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_2_5 : ((colLists 2 5 29).all (fun tail => both (2::2::2::2::2::2::2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_2_6 : ((colLists 2 6 28).all (fun tail => both (2::2::2::2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_2_8 : ((colLists 2 8 26).all (fun tail => both (2::2::2::2::2::2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_2_9 : ((colLists 2 9 25).all (fun tail => both (2::2::2::2::2::2::2::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_2_10 : ((colLists 2 10 24).all (fun tail => both (2::2::2::2::2::2::2::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_2 : ((colLists 3 2 34).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<10 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage10_2_2_2_2_2_2_2_5
  · exact coverage10_2_2_2_2_2_2_2_6
  · decide +kernel
  · exact coverage10_2_2_2_2_2_2_2_8
  · exact coverage10_2_2_2_2_2_2_2_9
  · exact coverage10_2_2_2_2_2_2_2_10
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_3_7 : ((colLists 2 7 26).all (fun tail => both (2::2::2::2::2::2::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_3_9 : ((colLists 2 9 24).all (fun tail => both (2::2::2::2::2::2::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_3_10 : ((colLists 2 10 23).all (fun tail => both (2::2::2::2::2::2::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_3 : ((colLists 3 3 33).all (fun tail => both (2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage10_2_2_2_2_2_2_3_7
  · decide +kernel
  · exact coverage10_2_2_2_2_2_2_3_9
  · exact coverage10_2_2_2_2_2_2_3_10
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_5 : ((colLists 3 5 31).all (fun tail => both (2::2::2::2::2::2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_6 : ((colLists 3 6 30).all (fun tail => both (2::2::2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_7 : ((colLists 3 7 29).all (fun tail => both (2::2::2::2::2::2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2_9 : ((colLists 3 9 27).all (fun tail => both (2::2::2::2::2::2::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2 : ((colLists 4 2 36).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact coverage10_2_2_2_2_2_2_2
  · exact coverage10_2_2_2_2_2_2_3
  · decide +kernel
  · exact coverage10_2_2_2_2_2_2_5
  · exact coverage10_2_2_2_2_2_2_6
  · exact coverage10_2_2_2_2_2_2_7
  · decide +kernel
  · exact coverage10_2_2_2_2_2_2_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_3_3_8 : ((colLists 2 8 24).all (fun tail => both (2::2::2::2::2::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_3_3_9 : ((colLists 2 9 23).all (fun tail => both (2::2::2::2::2::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_3_3 : ((colLists 3 3 32).all (fun tail => both (2::2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage10_2_2_2_2_2_3_3_8
  · exact coverage10_2_2_2_2_2_3_3_9
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_3_5 : ((colLists 3 5 30).all (fun tail => both (2::2::2::2::2::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_3_6 : ((colLists 3 6 29).all (fun tail => both (2::2::2::2::2::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_3_8 : ((colLists 3 8 27).all (fun tail => both (2::2::2::2::2::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_3 : ((colLists 4 3 35).all (fun tail => both (2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage10_2_2_2_2_2_3_3
  · decide +kernel
  · exact coverage10_2_2_2_2_2_3_5
  · exact coverage10_2_2_2_2_2_3_6
  · decide +kernel
  · exact coverage10_2_2_2_2_2_3_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_4_5 : ((colLists 3 5 29).all (fun tail => both (2::2::2::2::2::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_4_6 : ((colLists 3 6 28).all (fun tail => both (2::2::2::2::2::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_4 : ((colLists 4 4 34).all (fun tail => both (2::2::2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_2_2_2_2_4_5
  · exact coverage10_2_2_2_2_2_4_6
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_6 : ((colLists 4 6 32).all (fun tail => both (2::2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2 : ((colLists 5 2 38).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage10_2_2_2_2_2_2
  · exact coverage10_2_2_2_2_2_3
  · exact coverage10_2_2_2_2_2_4
  · decide +kernel
  · exact coverage10_2_2_2_2_2_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3_3_3_9 : ((colLists 2 9 22).all (fun tail => both (2::2::2::2::3::3::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3_3_3_10 : ((colLists 2 10 21).all (fun tail => both (2::2::2::2::3::3::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3_3_3 : ((colLists 3 3 31).all (fun tail => both (2::2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage10_2_2_2_2_3_3_3_9
  · exact coverage10_2_2_2_2_3_3_3_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3_3_5 : ((colLists 3 5 29).all (fun tail => both (2::2::2::2::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3_3_6 : ((colLists 3 6 28).all (fun tail => both (2::2::2::2::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3_3 : ((colLists 4 3 34).all (fun tail => both (2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage10_2_2_2_2_3_3_3
  · decide +kernel
  · exact coverage10_2_2_2_2_3_3_5
  · exact coverage10_2_2_2_2_3_3_6
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3_4_5 : ((colLists 3 5 28).all (fun tail => both (2::2::2::2::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3_4_7 : ((colLists 3 7 26).all (fun tail => both (2::2::2::2::3::4::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3_4 : ((colLists 4 4 33).all (fun tail => both (2::2::2::2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_2_2_2_3_4_5
  · decide +kernel
  · exact coverage10_2_2_2_2_3_4_7
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3 : ((colLists 5 3 37).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage10_2_2_2_2_3_3
  · exact coverage10_2_2_2_2_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_4_4_5 : ((colLists 3 5 27).all (fun tail => both (2::2::2::2::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_4_4 : ((colLists 4 4 32).all (fun tail => both (2::2::2::2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_2_2_2_4_4_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_4 : ((colLists 5 4 36).all (fun tail => both (2::2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_2_2_2_4_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2 : ((colLists 6 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage10_2_2_2_2_2
  · exact coverage10_2_2_2_2_3
  · exact coverage10_2_2_2_2_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_3_3_4 : ((colLists 3 4 29).all (fun tail => both (2::2::2::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_3_3_5 : ((colLists 3 5 28).all (fun tail => both (2::2::2::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_3_3_6 : ((colLists 3 6 27).all (fun tail => both (2::2::2::3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_3_3_7 : ((colLists 3 7 26).all (fun tail => both (2::2::2::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_3_3_8 : ((colLists 3 8 25).all (fun tail => both (2::2::2::3::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_3_3 : ((colLists 4 3 33).all (fun tail => both (2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_2_2_3_3_3_4
  · exact coverage10_2_2_2_3_3_3_5
  · exact coverage10_2_2_2_3_3_3_6
  · exact coverage10_2_2_2_3_3_3_7
  · exact coverage10_2_2_2_3_3_3_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_3_4_5 : ((colLists 3 5 27).all (fun tail => both (2::2::2::3::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_3_4 : ((colLists 4 4 32).all (fun tail => both (2::2::2::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_2_2_3_3_4_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_3 : ((colLists 5 3 36).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage10_2_2_2_3_3_3
  · exact coverage10_2_2_2_3_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_4_4_6 : ((colLists 3 6 25).all (fun tail => both (2::2::2::3::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_4_4 : ((colLists 4 4 31).all (fun tail => both (2::2::2::3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage10_2_2_2_3_4_4_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_4 : ((colLists 5 4 35).all (fun tail => both (2::2::2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_2_2_3_4_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3 : ((colLists 6 3 39).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_2_2_3_3
  · exact coverage10_2_2_2_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_4_4_5 : ((colLists 4 5 29).all (fun tail => both (2::2::2::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_4_4_6 : ((colLists 4 6 28).all (fun tail => both (2::2::2::4::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_4_4 : ((colLists 5 4 34).all (fun tail => both (2::2::2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_2_2_4_4_5
  · exact coverage10_2_2_2_4_4_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_4 : ((colLists 6 4 38).all (fun tail => both (2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_2_2_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2 : ((colLists 7 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage10_2_2_2_2
  · exact coverage10_2_2_2_3
  · exact coverage10_2_2_2_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_3_3_4 : ((colLists 3 4 28).all (fun tail => both (2::2::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_3_3_5 : ((colLists 3 5 27).all (fun tail => both (2::2::3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_3_3_6 : ((colLists 3 6 26).all (fun tail => both (2::2::3::3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_3_3_8 : ((colLists 3 8 24).all (fun tail => both (2::2::3::3::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_3_3 : ((colLists 4 3 32).all (fun tail => both (2::2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_2_3_3_3_3_4
  · exact coverage10_2_2_3_3_3_3_5
  · exact coverage10_2_2_3_3_3_3_6
  · decide +kernel
  · exact coverage10_2_2_3_3_3_3_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_3_4_6 : ((colLists 3 6 25).all (fun tail => both (2::2::3::3::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_3_4 : ((colLists 4 4 31).all (fun tail => both (2::2::3::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage10_2_2_3_3_3_4_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_3 : ((colLists 5 3 35).all (fun tail => both (2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage10_2_2_3_3_3_3
  · exact coverage10_2_2_3_3_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_4_5 : ((colLists 4 5 29).all (fun tail => both (2::2::3::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_4_6 : ((colLists 4 6 28).all (fun tail => both (2::2::3::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_4 : ((colLists 5 4 34).all (fun tail => both (2::2::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_2_3_3_4_5
  · exact coverage10_2_2_3_3_4_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3 : ((colLists 6 3 38).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_2_3_3_3
  · exact coverage10_2_2_3_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_4_4_5 : ((colLists 4 5 28).all (fun tail => both (2::2::3::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_4_4 : ((colLists 5 4 33).all (fun tail => both (2::2::3::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_2_3_4_4_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_4 : ((colLists 6 4 37).all (fun tail => both (2::2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_2_3_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3 : ((colLists 7 3 41).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_2_3_3
  · exact coverage10_2_2_3_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_4_4_5 : ((colLists 5 5 31).all (fun tail => both (2::2::4::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_4_4 : ((colLists 6 4 36).all (fun tail => both (2::2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_2_4_4_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_4 : ((colLists 7 4 40).all (fun tail => both (2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage10_2_2_4_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2 : ((colLists 8 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_2_2
  · exact coverage10_2_2_3
  · exact coverage10_2_2_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3_3_3_4 : ((colLists 3 4 27).all (fun tail => both (2::3::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3_3_3_5 : ((colLists 3 5 26).all (fun tail => both (2::3::3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3_3_3_7 : ((colLists 3 7 24).all (fun tail => both (2::3::3::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3_3_3 : ((colLists 4 3 31).all (fun tail => both (2::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_3_3_3_3_3_4
  · exact coverage10_2_3_3_3_3_3_5
  · decide +kernel
  · exact coverage10_2_3_3_3_3_3_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3_3_5 : ((colLists 4 5 29).all (fun tail => both (2::3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3_3_6 : ((colLists 4 6 28).all (fun tail => both (2::3::3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3_3 : ((colLists 5 3 34).all (fun tail => both (2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_3_3_3_3_3
  · decide +kernel
  · exact coverage10_2_3_3_3_3_5
  · exact coverage10_2_3_3_3_3_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3_4_5 : ((colLists 4 5 28).all (fun tail => both (2::3::3::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3_4 : ((colLists 5 4 33).all (fun tail => both (2::3::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_3_3_3_4_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3 : ((colLists 6 3 37).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_3_3_3_3
  · exact coverage10_2_3_3_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_4_5 : ((colLists 5 5 31).all (fun tail => both (2::3::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_4 : ((colLists 6 4 36).all (fun tail => both (2::3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_3_3_4_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3 : ((colLists 7 3 40).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_3_3_3
  · exact coverage10_2_3_3_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_4_5 : ((colLists 6 5 34).all (fun tail => both (2::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_4 : ((colLists 7 4 39).all (fun tail => both (2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_2_3_4_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3 : ((colLists 8 3 43).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_3_3
  · exact coverage10_2_3_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2 : ((colLists 9 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_2
  · exact coverage10_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3_3_3_3_4 : ((colLists 3 4 26).all (fun tail => both (3::3::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3_3_3_3_5 : ((colLists 3 5 25).all (fun tail => both (3::3::3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3_3_3_3 : ((colLists 4 3 30).all (fun tail => both (3::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage10_3_3_3_3_3_3_4
  · exact coverage10_3_3_3_3_3_3_5
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3_3_3_5 : ((colLists 4 5 28).all (fun tail => both (3::3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3_3_3 : ((colLists 5 3 33).all (fun tail => both (3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_3_3_3_3_3_3
  · decide +kernel
  · exact coverage10_3_3_3_3_3_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3_3_5 : ((colLists 5 5 31).all (fun tail => both (3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3_3 : ((colLists 6 3 36).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_3_3_3_3_3
  · decide +kernel
  · exact coverage10_3_3_3_3_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3_5 : ((colLists 6 5 34).all (fun tail => both (3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3 : ((colLists 7 3 39).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_3_3_3_3
  · decide +kernel
  · exact coverage10_3_3_3_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3 : ((colLists 8 3 42).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3 : ((colLists 9 3 45).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage10 : ((colLists 10 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2
  · exact coverage10_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2_2_6 : ((colLists 2 6 26).all (fun tail => both (2::2::2::2::2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2_2_7 : ((colLists 2 7 25).all (fun tail => both (2::2::2::2::2::2::2::2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2_2_8 : ((colLists 2 8 24).all (fun tail => both (2::2::2::2::2::2::2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2_2_9 : ((colLists 2 9 23).all (fun tail => both (2::2::2::2::2::2::2::2::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2_2 : ((colLists 3 2 32).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage11_2_2_2_2_2_2_2_2_6
  · exact coverage11_2_2_2_2_2_2_2_2_7
  · exact coverage11_2_2_2_2_2_2_2_2_8
  · exact coverage11_2_2_2_2_2_2_2_2_9
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2_3_9 : ((colLists 2 9 22).all (fun tail => both (2::2::2::2::2::2::2::3::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2_3_10 : ((colLists 2 10 21).all (fun tail => both (2::2::2::2::2::2::2::3::10::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2_3 : ((colLists 3 3 31).all (fun tail => both (2::2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage11_2_2_2_2_2_2_2_3_9
  · exact coverage11_2_2_2_2_2_2_2_3_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2_5 : ((colLists 3 5 29).all (fun tail => both (2::2::2::2::2::2::2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2_6 : ((colLists 3 6 28).all (fun tail => both (2::2::2::2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2 : ((colLists 4 2 34).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_2_2_2_2
  · exact coverage11_2_2_2_2_2_2_2_3
  · decide +kernel
  · exact coverage11_2_2_2_2_2_2_2_5
  · exact coverage11_2_2_2_2_2_2_2_6
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_3_4 : ((colLists 3 4 29).all (fun tail => both (2::2::2::2::2::2::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_3_5 : ((colLists 3 5 28).all (fun tail => both (2::2::2::2::2::2::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_3_6 : ((colLists 3 6 27).all (fun tail => both (2::2::2::2::2::2::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_3_7 : ((colLists 3 7 26).all (fun tail => both (2::2::2::2::2::2::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_3_8 : ((colLists 3 8 25).all (fun tail => both (2::2::2::2::2::2::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_3 : ((colLists 4 3 33).all (fun tail => both (2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage11_2_2_2_2_2_2_3_4
  · exact coverage11_2_2_2_2_2_2_3_5
  · exact coverage11_2_2_2_2_2_2_3_6
  · exact coverage11_2_2_2_2_2_2_3_7
  · exact coverage11_2_2_2_2_2_2_3_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_4_5 : ((colLists 3 5 27).all (fun tail => both (2::2::2::2::2::2::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_4 : ((colLists 4 4 32).all (fun tail => both (2::2::2::2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage11_2_2_2_2_2_2_4_5
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2 : ((colLists 5 2 36).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_2_2_2
  · exact coverage11_2_2_2_2_2_2_3
  · exact coverage11_2_2_2_2_2_2_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_3_3_4 : ((colLists 3 4 28).all (fun tail => both (2::2::2::2::2::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_3_3_5 : ((colLists 3 5 27).all (fun tail => both (2::2::2::2::2::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_3_3_6 : ((colLists 3 6 26).all (fun tail => both (2::2::2::2::2::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_3_3_8 : ((colLists 3 8 24).all (fun tail => both (2::2::2::2::2::3::3::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_3_3 : ((colLists 4 3 32).all (fun tail => both (2::2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage11_2_2_2_2_2_3_3_4
  · exact coverage11_2_2_2_2_2_3_3_5
  · exact coverage11_2_2_2_2_2_3_3_6
  · decide +kernel
  · exact coverage11_2_2_2_2_2_3_3_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_3_4_6 : ((colLists 3 6 25).all (fun tail => both (2::2::2::2::2::3::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_3_4 : ((colLists 4 4 31).all (fun tail => both (2::2::2::2::2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage11_2_2_2_2_2_3_4_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_3 : ((colLists 5 3 35).all (fun tail => both (2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_2_3_3
  · exact coverage11_2_2_2_2_2_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_4_5 : ((colLists 4 5 29).all (fun tail => both (2::2::2::2::2::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_4_6 : ((colLists 4 6 28).all (fun tail => both (2::2::2::2::2::4::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_4 : ((colLists 5 4 34).all (fun tail => both (2::2::2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage11_2_2_2_2_2_4_5
  · exact coverage11_2_2_2_2_2_4_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2 : ((colLists 6 2 38).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_2_2
  · exact coverage11_2_2_2_2_2_3
  · exact coverage11_2_2_2_2_2_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3_3_3_4 : ((colLists 3 4 27).all (fun tail => both (2::2::2::2::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3_3_3_5 : ((colLists 3 5 26).all (fun tail => both (2::2::2::2::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3_3_3_7 : ((colLists 3 7 24).all (fun tail => both (2::2::2::2::3::3::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3_3_3 : ((colLists 4 3 31).all (fun tail => both (2::2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage11_2_2_2_2_3_3_3_4
  · exact coverage11_2_2_2_2_3_3_3_5
  · decide +kernel
  · exact coverage11_2_2_2_2_3_3_3_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3_3_5 : ((colLists 4 5 29).all (fun tail => both (2::2::2::2::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3_3_6 : ((colLists 4 6 28).all (fun tail => both (2::2::2::2::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3_3 : ((colLists 5 3 34).all (fun tail => both (2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_3_3_3
  · decide +kernel
  · exact coverage11_2_2_2_2_3_3_5
  · exact coverage11_2_2_2_2_3_3_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3_4_5 : ((colLists 4 5 28).all (fun tail => both (2::2::2::2::3::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3_4 : ((colLists 5 4 33).all (fun tail => both (2::2::2::2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage11_2_2_2_2_3_4_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3 : ((colLists 6 3 37).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_3_3
  · exact coverage11_2_2_2_2_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_4_5 : ((colLists 5 5 31).all (fun tail => both (2::2::2::2::4::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_4 : ((colLists 6 4 36).all (fun tail => both (2::2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage11_2_2_2_2_4_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2 : ((colLists 7 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_2
  · exact coverage11_2_2_2_2_3
  · exact coverage11_2_2_2_2_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3_3_3_3_4 : ((colLists 3 4 26).all (fun tail => both (2::2::2::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3_3_3_3_5 : ((colLists 3 5 25).all (fun tail => both (2::2::2::3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3_3_3_3 : ((colLists 4 3 30).all (fun tail => both (2::2::2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage11_2_2_2_3_3_3_3_4
  · exact coverage11_2_2_2_3_3_3_3_5
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3_3_3_5 : ((colLists 4 5 28).all (fun tail => both (2::2::2::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3_3_3 : ((colLists 5 3 33).all (fun tail => both (2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_2_2_2_3_3_3_3
  · decide +kernel
  · exact coverage11_2_2_2_3_3_3_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3_3_5 : ((colLists 5 5 31).all (fun tail => both (2::2::2::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3_3 : ((colLists 6 3 36).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_2_2_2_3_3_3
  · decide +kernel
  · exact coverage11_2_2_2_3_3_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3_5 : ((colLists 6 5 34).all (fun tail => both (2::2::2::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3 : ((colLists 7 3 39).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_2_3_3
  · decide +kernel
  · exact coverage11_2_2_2_3_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2 : ((colLists 8 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_2_2_2_2
  · exact coverage11_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3_3_3_3_3_4 : ((colLists 3 4 25).all (fun tail => both (2::2::3::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3_3_3_3_3_6 : ((colLists 3 6 23).all (fun tail => both (2::2::3::3::3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3_3_3_3_3 : ((colLists 4 3 29).all (fun tail => both (2::2::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage11_2_2_3_3_3_3_3_4
  · decide +kernel
  · exact coverage11_2_2_3_3_3_3_3_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3_3_3_3 : ((colLists 5 3 32).all (fun tail => both (2::2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_2_2_3_3_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3_3_3 : ((colLists 6 3 35).all (fun tail => both (2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3_3 : ((colLists 7 3 38).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3 : ((colLists 8 3 41).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2 : ((colLists 9 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_2
  · exact coverage11_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_3_3_3_3_3_3_4 : ((colLists 3 4 24).all (fun tail => both (2::3::3::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_3_3_3_3_3_3 : ((colLists 4 3 28).all (fun tail => both (2::3::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage11_2_3_3_3_3_3_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_3_3_3_3_3 : ((colLists 5 3 31).all (fun tail => both (2::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_2_3_3_3_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_3_3_3_3 : ((colLists 6 3 34).all (fun tail => both (2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_3_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_3_3_3 : ((colLists 7 3 37).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_3_3 : ((colLists 8 3 40).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_3 : ((colLists 9 3 43).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage11_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2 : ((colLists 10 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2
  · exact coverage11_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_3_3_3_3_3_3_3_5 : ((colLists 3 5 22).all (fun tail => both (3::3::3::3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_3_3_3_3_3_3_3 : ((colLists 4 3 27).all (fun tail => both (3::3::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage11_3_3_3_3_3_3_3_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_3_3_3_3_3_3 : ((colLists 5 3 30).all (fun tail => both (3::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_3_3_3_3_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_3_3_3_3_3 : ((colLists 6 3 33).all (fun tail => both (3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_3_3_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_3_3_3_3 : ((colLists 7 3 36).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_3_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_3_3_3 : ((colLists 8 3 39).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage11_3_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_3_3 : ((colLists 9 3 42).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage11_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_3 : ((colLists 10 3 45).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage11_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage11 : ((colLists 11 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2
  · exact coverage11_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_2_2_6 : ((colLists 2 6 24).all (fun tail => both (2::2::2::2::2::2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_2_2_8 : ((colLists 2 8 22).all (fun tail => both (2::2::2::2::2::2::2::2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_2_2_9 : ((colLists 2 9 21).all (fun tail => both (2::2::2::2::2::2::2::2::2::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_2_2 : ((colLists 3 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage12_2_2_2_2_2_2_2_2_2_6
  · decide +kernel
  · exact coverage12_2_2_2_2_2_2_2_2_2_8
  · exact coverage12_2_2_2_2_2_2_2_2_2_9
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_2_4 : ((colLists 3 4 28).all (fun tail => both (2::2::2::2::2::2::2::2::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_2_5 : ((colLists 3 5 27).all (fun tail => both (2::2::2::2::2::2::2::2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_2_6 : ((colLists 3 6 26).all (fun tail => both (2::2::2::2::2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_2_8 : ((colLists 3 8 24).all (fun tail => both (2::2::2::2::2::2::2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_2 : ((colLists 4 2 32).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · exact coverage12_2_2_2_2_2_2_2_2_4
  · exact coverage12_2_2_2_2_2_2_2_2_5
  · exact coverage12_2_2_2_2_2_2_2_2_6
  · decide +kernel
  · exact coverage12_2_2_2_2_2_2_2_2_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_3_4 : ((colLists 3 4 27).all (fun tail => both (2::2::2::2::2::2::2::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_3_5 : ((colLists 3 5 26).all (fun tail => both (2::2::2::2::2::2::2::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_3_7 : ((colLists 3 7 24).all (fun tail => both (2::2::2::2::2::2::2::3::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_3 : ((colLists 4 3 31).all (fun tail => both (2::2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage12_2_2_2_2_2_2_2_3_4
  · exact coverage12_2_2_2_2_2_2_2_3_5
  · decide +kernel
  · exact coverage12_2_2_2_2_2_2_2_3_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_5 : ((colLists 4 5 29).all (fun tail => both (2::2::2::2::2::2::2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_6 : ((colLists 4 6 28).all (fun tail => both (2::2::2::2::2::2::2::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2 : ((colLists 5 2 34).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_2_2_2
  · exact coverage12_2_2_2_2_2_2_2_3
  · decide +kernel
  · exact coverage12_2_2_2_2_2_2_2_5
  · exact coverage12_2_2_2_2_2_2_2_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_3_3_4 : ((colLists 3 4 26).all (fun tail => both (2::2::2::2::2::2::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_3_3_5 : ((colLists 3 5 25).all (fun tail => both (2::2::2::2::2::2::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_3_3 : ((colLists 4 3 30).all (fun tail => both (2::2::2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage12_2_2_2_2_2_2_3_3_4
  · exact coverage12_2_2_2_2_2_2_3_3_5
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_3_5 : ((colLists 4 5 28).all (fun tail => both (2::2::2::2::2::2::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_3 : ((colLists 5 3 33).all (fun tail => both (2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_2_3_3
  · decide +kernel
  · exact coverage12_2_2_2_2_2_2_3_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_5 : ((colLists 5 5 31).all (fun tail => both (2::2::2::2::2::2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2 : ((colLists 6 2 36).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_2_2
  · exact coverage12_2_2_2_2_2_2_3
  · decide +kernel
  · exact coverage12_2_2_2_2_2_2_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_3_3_3_4 : ((colLists 3 4 25).all (fun tail => both (2::2::2::2::2::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_3_3_3_6 : ((colLists 3 6 23).all (fun tail => both (2::2::2::2::2::3::3::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_3_3_3 : ((colLists 4 3 29).all (fun tail => both (2::2::2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage12_2_2_2_2_2_3_3_3_4
  · decide +kernel
  · exact coverage12_2_2_2_2_2_3_3_3_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_3_3 : ((colLists 5 3 32).all (fun tail => both (2::2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_3 : ((colLists 6 3 35).all (fun tail => both (2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2 : ((colLists 7 2 38).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_2
  · exact coverage12_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_3_3_3_3_4 : ((colLists 3 4 24).all (fun tail => both (2::2::2::2::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_3_3_3_3 : ((colLists 4 3 28).all (fun tail => both (2::2::2::2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage12_2_2_2_2_3_3_3_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_3_3_3 : ((colLists 5 3 31).all (fun tail => both (2::2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_3_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_3_3 : ((colLists 6 3 34).all (fun tail => both (2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_3 : ((colLists 7 3 37).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2 : ((colLists 8 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2
  · exact coverage12_2_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_3_3_3_3_3_5 : ((colLists 3 5 22).all (fun tail => both (2::2::2::3::3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_3_3_3_3_3 : ((colLists 4 3 27).all (fun tail => both (2::2::2::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage12_2_2_2_3_3_3_3_3_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_3_3_3_3 : ((colLists 5 3 30).all (fun tail => both (2::2::2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage12_2_2_2_3_3_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_3_3_3 : ((colLists 6 3 33).all (fun tail => both (2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_3_3 : ((colLists 7 3 36).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_3 : ((colLists 8 3 39).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_2_2_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2 : ((colLists 9 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2_2
  · exact coverage12_2_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_3_3_3_3_3_4 : ((colLists 4 4 25).all (fun tail => both (2::2::3::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_3_3_3_3_3_5 : ((colLists 4 5 24).all (fun tail => both (2::2::3::3::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_3_3_3_3_3 : ((colLists 5 3 29).all (fun tail => both (2::2::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage12_2_2_3_3_3_3_3_4
  · exact coverage12_2_2_3_3_3_3_3_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_3_3_3_3 : ((colLists 6 3 32).all (fun tail => both (2::2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_3_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_3_3_3 : ((colLists 7 3 35).all (fun tail => both (2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_3_3 : ((colLists 8 3 38).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_2_2_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_3 : ((colLists 9 3 41).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_2_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2 : ((colLists 10 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2
  · exact coverage12_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_3_3_3_3_3_3_4 : ((colLists 4 4 24).all (fun tail => both (2::3::3::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_3_3_3_3_3_3 : ((colLists 5 3 28).all (fun tail => both (2::3::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage12_2_3_3_3_3_3_3_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_3_3_3_3_3 : ((colLists 6 3 31).all (fun tail => both (2::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_3_3_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_3_3_3_3 : ((colLists 7 3 34).all (fun tail => both (2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_2_3_3_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_3_3_3 : ((colLists 8 3 37).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_2_3_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_3_3 : ((colLists 9 3 40).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_2_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_3 : ((colLists 10 3 43).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2 : ((colLists 11 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2
  · exact coverage12_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_3_3_3_3_3_3_4 : ((colLists 5 4 26).all (fun tail => both (3::3::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_3_3_3_3_3_3 : ((colLists 6 3 30).all (fun tail => both (3::3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage12_3_3_3_3_3_3_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_3_3_3_3_3 : ((colLists 7 3 33).all (fun tail => both (3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_3_3_3_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_3_3_3_3 : ((colLists 8 3 36).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_3_3_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_3_3_3 : ((colLists 9 3 39).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_3_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_3_3 : ((colLists 10 3 42).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_3 : ((colLists 11 3 45).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage12 : ((colLists 12 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2
  · exact coverage12_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2_2_2_8 : ((colLists 2 8 20).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::8::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2_2_2_9 : ((colLists 2 9 19).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::9::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2_2_2 : ((colLists 3 2 28).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact coverage13_2_2_2_2_2_2_2_2_2_2_8
  · exact coverage13_2_2_2_2_2_2_2_2_2_2_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2_2_4 : ((colLists 3 4 26).all (fun tail => both (2::2::2::2::2::2::2::2::2::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2_2_5 : ((colLists 3 5 25).all (fun tail => both (2::2::2::2::2::2::2::2::2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2_2 : ((colLists 4 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · exact coverage13_2_2_2_2_2_2_2_2_2_4
  · exact coverage13_2_2_2_2_2_2_2_2_2_5
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2_3_4 : ((colLists 3 4 25).all (fun tail => both (2::2::2::2::2::2::2::2::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2_3_6 : ((colLists 3 6 23).all (fun tail => both (2::2::2::2::2::2::2::2::3::6::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2_3 : ((colLists 4 3 29).all (fun tail => both (2::2::2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage13_2_2_2_2_2_2_2_2_3_4
  · decide +kernel
  · exact coverage13_2_2_2_2_2_2_2_2_3_6
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2 : ((colLists 5 2 32).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2_2_2_2
  · exact coverage13_2_2_2_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_3_3_4 : ((colLists 3 4 24).all (fun tail => both (2::2::2::2::2::2::2::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_3_3 : ((colLists 4 3 28).all (fun tail => both (2::2::2::2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage13_2_2_2_2_2_2_2_3_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_3 : ((colLists 5 3 31).all (fun tail => both (2::2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2_2_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2 : ((colLists 6 2 34).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2_2_2
  · exact coverage13_2_2_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_3_3_3_5 : ((colLists 3 5 22).all (fun tail => both (2::2::2::2::2::2::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_3_3_3 : ((colLists 4 3 27).all (fun tail => both (2::2::2::2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage13_2_2_2_2_2_2_3_3_3_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_3_3 : ((colLists 5 3 30).all (fun tail => both (2::2::2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_3 : ((colLists 6 3 33).all (fun tail => both (2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2 : ((colLists 7 2 36).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2_2
  · exact coverage13_2_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_3_3_3_4 : ((colLists 4 4 25).all (fun tail => both (2::2::2::2::2::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_3_3_3_5 : ((colLists 4 5 24).all (fun tail => both (2::2::2::2::2::3::3::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_3_3_3 : ((colLists 5 3 29).all (fun tail => both (2::2::2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage13_2_2_2_2_2_3_3_3_4
  · exact coverage13_2_2_2_2_2_3_3_3_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_3_3 : ((colLists 6 3 32).all (fun tail => both (2::2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_3 : ((colLists 7 3 35).all (fun tail => both (2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2 : ((colLists 8 2 38).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2
  · exact coverage13_2_2_2_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_3_3_3_3_4 : ((colLists 4 4 24).all (fun tail => both (2::2::2::2::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_3_3_3_3 : ((colLists 5 3 28).all (fun tail => both (2::2::2::2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage13_2_2_2_2_3_3_3_3_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_3_3_3 : ((colLists 6 3 31).all (fun tail => both (2::2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_3_3 : ((colLists 7 3 34).all (fun tail => both (2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_3 : ((colLists 8 3 37).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2 : ((colLists 9 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2
  · exact coverage13_2_2_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_3_3_3_3_4 : ((colLists 5 4 26).all (fun tail => both (2::2::2::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_3_3_3_3 : ((colLists 6 3 30).all (fun tail => both (2::2::2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage13_2_2_2_3_3_3_3_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_3_3_3 : ((colLists 7 3 33).all (fun tail => both (2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2_2_3_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_3_3 : ((colLists 8 3 36).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2_2_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_3 : ((colLists 9 3 39).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2 : ((colLists 10 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2
  · exact coverage13_2_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_3_3_3_3_4 : ((colLists 6 4 28).all (fun tail => both (2::2::3::3::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_3_3_3_3 : ((colLists 7 3 32).all (fun tail => both (2::2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · decide +kernel
  · exact coverage13_2_2_3_3_3_3_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_3_3_3 : ((colLists 8 3 35).all (fun tail => both (2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2_3_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_3_3 : ((colLists 9 3 38).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_3 : ((colLists 10 3 41).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2 : ((colLists 11 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2
  · exact coverage13_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2 : ((colLists 12 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage13 : ((colLists 13 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_2_2_3 : ((colLists 3 3 25).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::3::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_2_2_4 : ((colLists 3 4 24).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_2_2_5 : ((colLists 3 5 23).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_2_2_7 : ((colLists 3 7 21).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::7::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_2_2 : ((colLists 4 2 28).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · decide +kernel
  · exact coverage14_2_2_2_2_2_2_2_2_2_2_3
  · exact coverage14_2_2_2_2_2_2_2_2_2_2_4
  · exact coverage14_2_2_2_2_2_2_2_2_2_2_5
  · decide +kernel
  · exact coverage14_2_2_2_2_2_2_2_2_2_2_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_2_3_5 : ((colLists 3 5 22).all (fun tail => both (2::2::2::2::2::2::2::2::2::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_2_3 : ((colLists 4 3 27).all (fun tail => both (2::2::2::2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · decide +kernel
  · decide +kernel
  · exact coverage14_2_2_2_2_2_2_2_2_2_3_5
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_2 : ((colLists 5 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_2_2_2_2
  · exact coverage14_2_2_2_2_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_3_4 : ((colLists 4 4 25).all (fun tail => both (2::2::2::2::2::2::2::2::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_3_5 : ((colLists 4 5 24).all (fun tail => both (2::2::2::2::2::2::2::2::3::5::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_3 : ((colLists 5 3 29).all (fun tail => both (2::2::2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage14_2_2_2_2_2_2_2_2_3_4
  · exact coverage14_2_2_2_2_2_2_2_2_3_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2 : ((colLists 6 2 32).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_2_2_2
  · exact coverage14_2_2_2_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_3_3_4 : ((colLists 4 4 24).all (fun tail => both (2::2::2::2::2::2::2::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_3_3 : ((colLists 5 3 28).all (fun tail => both (2::2::2::2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage14_2_2_2_2_2_2_2_3_3_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_3 : ((colLists 6 3 31).all (fun tail => both (2::2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2 : ((colLists 7 2 34).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_2_2
  · exact coverage14_2_2_2_2_2_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_3_3_4 : ((colLists 5 4 26).all (fun tail => both (2::2::2::2::2::2::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_3_3 : ((colLists 6 3 30).all (fun tail => both (2::2::2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage14_2_2_2_2_2_2_3_3_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_3 : ((colLists 7 3 33).all (fun tail => both (2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2 : ((colLists 8 2 36).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_2
  · exact coverage14_2_2_2_2_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_3_3_4 : ((colLists 6 4 28).all (fun tail => both (2::2::2::2::2::3::3::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_3_3 : ((colLists 7 3 32).all (fun tail => both (2::2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · decide +kernel
  · exact coverage14_2_2_2_2_2_3_3_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_3 : ((colLists 8 3 35).all (fun tail => both (2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2 : ((colLists 9 2 38).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2
  · exact coverage14_2_2_2_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2 : ((colLists 10 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2 : ((colLists 11 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2 : ((colLists 12 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2 : ((colLists 13 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage14 : ((colLists 14 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2_2_2_2_3 : ((colLists 3 3 23).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::3::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2_2_2_2_4 : ((colLists 3 4 22).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2_2_2_2 : ((colLists 4 2 26).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage15_2_2_2_2_2_2_2_2_2_2_2_3
  · exact coverage15_2_2_2_2_2_2_2_2_2_2_2_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2_2_2_4 : ((colLists 4 4 24).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2_2_2 : ((colLists 5 2 28).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · exact coverage15_2_2_2_2_2_2_2_2_2_2_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2_2_4 : ((colLists 5 4 26).all (fun tail => both (2::2::2::2::2::2::2::2::2::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2_2 : ((colLists 6 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · exact coverage15_2_2_2_2_2_2_2_2_2_4
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2_4 : ((colLists 6 4 28).all (fun tail => both (2::2::2::2::2::2::2::2::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2 : ((colLists 7 2 32).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · exact coverage15_2_2_2_2_2_2_2_2_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2 : ((colLists 8 2 34).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2 : ((colLists 9 2 36).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2 : ((colLists 10 2 38).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2 : ((colLists 11 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2 : ((colLists 12 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2 : ((colLists 13 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2 : ((colLists 14 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage15 : ((colLists 15 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2_2_2_2_2_2_2_3 : ((colLists 3 3 21).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::2::3::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2_2_2_2_2_2_2 : ((colLists 4 2 24).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · decide +kernel
  · exact coverage16_2_2_2_2_2_2_2_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2_2_2_2_2_2 : ((colLists 5 2 26).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2_2_2_2_2 : ((colLists 6 2 28).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2_2_2_2 : ((colLists 7 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2_2_2 : ((colLists 8 2 32).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2_2 : ((colLists 9 2 34).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2 : ((colLists 10 2 36).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2 : ((colLists 11 2 38).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2 : ((colLists 12 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2 : ((colLists 13 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2 : ((colLists 14 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2 : ((colLists 15 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage16 : ((colLists 16 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2_2_2_2_2_2_2_2_2_2_3 : ((colLists 4 3 21).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::2::3::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2_2_2_2_2_2_2_2_2_2_4 : ((colLists 4 4 20).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::2::4::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2_2_2_2_2_2_2_2_2_2 : ((colLists 5 2 24).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage17_2_2_2_2_2_2_2_2_2_2_2_2_3
  · exact coverage17_2_2_2_2_2_2_2_2_2_2_2_2_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2_2_2_2_2_2_2_2_2 : ((colLists 6 2 26).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage17_2_2_2_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2_2_2_2_2_2_2_2 : ((colLists 7 2 28).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage17_2_2_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2_2_2_2_2_2_2 : ((colLists 8 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage17_2_2_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2_2_2_2_2_2 : ((colLists 9 2 32).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage17_2_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2_2_2_2_2 : ((colLists 10 2 34).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage17_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2_2_2_2 : ((colLists 11 2 36).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage17_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2_2_2 : ((colLists 12 2 38).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage17_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2_2 : ((colLists 13 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage17_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2_2 : ((colLists 14 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage17_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2_2 : ((colLists 15 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage17_2_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage17_2 : ((colLists 16 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage17_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage17 : ((colLists 17 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage17_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2_2_2_2_2_2_2_2_2_2_2_3 : ((colLists 5 3 21).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::2::3::tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2_2_2_2_2_2_2_2_2_2_2 : ((colLists 6 2 24).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · decide +kernel
  · exact coverage18_2_2_2_2_2_2_2_2_2_2_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2_2_2_2_2_2_2_2_2_2 : ((colLists 7 2 26).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage18_2_2_2_2_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2_2_2_2_2_2_2_2_2 : ((colLists 8 2 28).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage18_2_2_2_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2_2_2_2_2_2_2_2 : ((colLists 9 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage18_2_2_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2_2_2_2_2_2_2 : ((colLists 10 2 32).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage18_2_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2_2_2_2_2_2 : ((colLists 11 2 34).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage18_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2_2_2_2_2 : ((colLists 12 2 36).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage18_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2_2_2_2 : ((colLists 13 2 38).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage18_2_2_2_2_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2_2_2 : ((colLists 14 2 40).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage18_2_2_2_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2_2 : ((colLists 15 2 42).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage18_2_2_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2_2 : ((colLists 16 2 44).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage18_2_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage18_2 : ((colLists 17 2 46).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage18_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage18 : ((colLists 18 2 48).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage18_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage19 : ((colLists 19 2 48).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage20 : ((colLists 20 2 48).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage21 : ((colLists 21 2 48).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage22 : ((colLists 22 2 48).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage23 : ((colLists 23 2 48).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage24 : ((colLists 24 2 48).all (fun tail => both (tail)))=true := by decide +kernel

end ToroidalSide48Numeric

namespace ToroidalSide48Numeric
open ToroidalSide48Counts ToroidalSide48Profiles
private theorem all_widths (w : ℕ) (lo : 7 ≤ w) (hi : w ≤ 24) :
    ((colLists w 2 48).all both)=true := by
  interval_cases w
  · exact coverage7
  · exact coverage8
  · exact coverage9
  · exact coverage10
  · exact coverage11
  · exact coverage12
  · exact coverage13
  · exact coverage14
  · exact coverage15
  · exact coverage16
  · exact coverage17
  · exact coverage18
  · exact coverage19
  · exact coverage20
  · exact coverage21
  · exact coverage22
  · exact coverage23
  · exact coverage24

private theorem cover (c r : List ℕ) (mass : c.sum=48) (parts : ∀a∈c,2 ≤ a)
    (f : ℕ) (hf : f∈[12,13]) (row : r∈shapes f) :
    target c.length r=true ∨ (∃p∈plans,p.fits c r) ∨ (∃o : List ℕ,o.Perm c ∧ bound o < f) ∨
      (r=[8,7] ∧ ∃o∈exceptionCols,o.Perm c) := by
  let d := c.mergeSort (fun x y => decide (x ≤ y))
  have perm : d.Perm c := List.mergeSort_perm _ _
  have sorted : d.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) c
  have dm := perm.sum_eq.trans mass
  have dp (a : ℕ) (ha : a∈d) := parts a (perm.mem_iff.mp ha)
  have size := under d 2 dp
  have nz : d.length≠0 := by
    intro h
    have e := List.length_eq_zero_iff.mp h
    simp [e] at dm
  have domain : d∈colLists d.length 2 48 := dm ▸ col_mem d 2 sorted dp
  by_cases exception : d∈exceptionCols
  · have checked := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp exceptionTable d exception) f hf) r row
    rcases Bool.or_eq_true_iff.mp checked with standard|special
    · rcases Bool.or_eq_true_iff.mp standard with direct|used
      · exact Or.inl (perm.length_eq ▸ direct)
      · obtain ⟨p,hp,matchPlan⟩ := List.any_eq_true.mp used
        obtain ⟨width,shape,domain,score⟩ := of_decide_eq_true matchPlan
        exact Or.inr (Or.inl ⟨p,hp,width.trans perm.length_eq,shape,
          fun a ha => domain a (perm.mem_iff.mpr ha),(perm.map p.limit).sum_eq ▸ score⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨of_decide_eq_true special,d,exception,perm⟩))
  have pair : both d=true := by
    by_cases low : d.length ≤ 6
    · apply Bool.or_eq_true_iff.mpr
      right
      unfold valid better fast
      generalize e : d.length=w at *
      interval_cases w <;> rfl
    · exact List.all_eq_true.mp (all_widths d.length (by omega) (by omega)) d domain
  obtain ⟨h12,h13⟩ := Bool.and_eq_true_iff.mp
    ((Bool.or_eq_true_iff.mp pair).resolve_left (fun h => exception (of_decide_eq_true h)))
  have step : valid f d=true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact h12
    · exact h13
  rcases Bool.or_eq_true_iff.mp step with plan|order
  · obtain ⟨cap,all⟩ := Bool.and_eq_true_iff.mp plan
    have t := List.all_eq_true.mp (List.all_eq_true.mp rowTable f hf) d.length (List.mem_range.mpr (by omega))
    simp only [cap,Bool.not_true,Bool.false_or] at t
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp t r row) with yes|used
    · exact Or.inl (perm.length_eq ▸ yes)
    · obtain ⟨p,hp,pr⟩ := List.any_eq_true.mp used
      obtain ⟨mem,matchWidth⟩ := List.mem_filter.mp hp
      obtain ⟨dom,limit⟩ := of_decide_eq_true (fast_sound hf (by omega) d dm all p hp)
      exact Or.inr (Or.inl ⟨p,mem,(of_decide_eq_true matchWidth).1.trans perm.length_eq,
        of_decide_eq_true pr,fun a ha => dom a (perm.mem_iff.mpr ha),(perm.map p.limit).sum_eq ▸ limit⟩)
  · obtain ⟨js,jsmem,ok⟩ := List.any_eq_true.mp order
    exact Or.inr (Or.inr (Or.inl ⟨_,(validRanks hf d js (by omega) jsmem).trans perm,of_decide_eq_true ok⟩))

/-- A minimum-hole arrangement either admits one of the horizontal packings,
a certified change of one column, or a column order with strictly fewer holes. -/
theorem dispatch (c r : List ℕ) (mass : c.sum=48) (parts : ∀a∈c,2 ≤ a)
    (small : ∀a∈r,2 ≤ a) (sorted : r.Pairwise (·≥·)) (budget : cost r ≤ 13) :
    target c.length r=true ∨ (∃p∈plans,p.fits c r) ∨ (∃o : List ℕ,o.Perm c ∧ bound o < cost r) ∨
      (r=[8,7] ∧ ∃o∈exceptionCols,o.Perm c) := by
  rcases classify r small sorted budget with direct|⟨value,row⟩|⟨value,row⟩
  · exact Or.inl (by simp [target,direct])
  · rw [value]
    exact cover c r mass parts 12 (by decide) row
  · rw [value]
    exact cover c r mass parts 13 (by decide) row

end ToroidalSide48Numeric

namespace ToroidalSide48Hist
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide48Profiles
abbrev K := Fin 48

/-- Cardinalities encoded as a dense vector, with zero outside its range. -/
def tab (q : ℕ) (f : ℕ → ℕ) := (List.range q).map f

theorem tab_at (q : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (tab q f).getD k 0=if k < q then f k else 0 := by
  by_cases h : k < q
  · rw [if_pos h,List.getD_eq_getElem _ _ (by simpa [tab] using h)]
    simp [tab]
  · rw [if_neg h,List.getD_eq_default _ _ (by simpa [tab] using Nat.le_of_not_gt h)]

theorem tab_total (q : ℕ) (f : ℕ → ℕ) : (tab q f).sum=∑ k∈range q, f k := by
  have eq : (List.range q).toFinset=range q := by ext k; simp
  simpa only [tab,eq] using (List.sum_toFinset f (List.nodup_range (n:=q))).symm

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

theorem body_mass (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) :
    r.sum=∑ y∈univ.filter (fun y=>2 ≤ t y),t y := by
  let S := univ.filter (fun y => 2 ≤ t y)
  exact order.sum_eq.trans ((Multiset.sum_map_toList S.val t).trans (Finset.sum_map_val S t))

theorem singles_count (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) (total : (∑ y,t y)=48) :
    (level t 1).card=48-r.sum := by
  have split (y : K) : (if t y=1 then 1 else 0)+(if 2 ≤ t y then t y else 0)=t y := by
    split_ifs <;> omega
  have all := sum_congr (s₁ := (univ : Finset K)) rfl (fun y _ => split y)
  rw [sum_add_distrib,←card_filter,←sum_filter,←body_mass t r order,total] at all
  change (univ.filter (fun y=>t y=1)).card=48-r.sum
  omega

theorem point_upper (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t))
    (sorted : r.Pairwise (·≥·)) (non : r≠[]) (y : K) : t y ≤ r.headD 0 := by
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil non
  have head := order.mem_iff.mp (List.mem_cons_self : a∈a::l)
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp head
  have lower : 2 ≤ a := eq ▸ (mem_filter.mp (mem_toList.mp hz)).2
  change t y ≤ a
  by_cases body : 2 ≤ t y
  · have hy := order.mem_iff.mpr (List.mem_map.mpr ⟨y,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,body⟩),rfl⟩)
    rcases List.mem_cons.mp hy with h|h
    · omega
    · exact (List.pairwise_cons.mp sorted).1 _ h
  · omega

/-- Distinct occupied rows of the same column contribute at most one incidence
per body row, and each body row contributes at least one unit of excess. -/
theorem body_inc_bound (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) :
    (univ.filter (fun y => 2 ≤ t y)).card ≤ cost r := by
  let S := univ.filter (fun y => 2 ≤ t y)
  have amt := (order.map (·-1)).sum_eq
  have e : cost r=∑ y∈S,(t y-1) := by
    unfold cost
    rw [amt,List.map_map]
    exact (Multiset.sum_map_toList S.val _).trans (Finset.sum_map_val S _)
  change S.card ≤ _
  rw [e]
  calc
    _ = ∑ _y∈S, 1 := by simp
    _ ≤ _ := sum_le_sum (fun y hy => by have := (mem_filter.mp hy).2; omega)

end ToroidalSide48Hist

namespace ToroidalSide48Vectors
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide48Hist
open ToroidalSide48Profiles ToroidalSide48Numeric
abbrev K := Fin 48

theorem level_vanish {t : K → ℕ} {k : ℕ} (small : ∀ y,t y < k) :
    (level t k).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have equ := (mem_filter.mp hy).2
  exact (small y).ne equ

theorem old_at (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t))
    (total : (∑ y,t y)=48) (ex : cost r=(level t 0).card)
    (cap : ∀y,t y ≤ r.headD 0) (k : ℕ) :
    (old r).getD k 0=(level t k).card := by
  cases k with
  | zero => exact ex
  | succ k =>
    cases k with
    | zero => exact (singles_count t r order total).symm
    | succ k =>
      change (tab (r.headD 0-1) (fun i => r.count (i+2))).getD k 0=_
      rw [tab_at]
      split
      · exact body_count t r order _ (by omega)
      · exact (level_vanish (fun y => by have := cap y; omega)).symm

def ix (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K) :=
  tab (r.headD 0-1) (fun j => inc A v c (j+2))

theorem ix_allowed (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v))) :
    ix r A v c ∈ box (body r) := by
  apply mem_box_map
  intro k _
  rw [body_count _ _ order _ (by omega)]
  exact inc_le A v c _

private theorem sum_range_offset (m : ℕ) (f : ℕ → ℕ) :
    (tab (m+2) f).sum=f 0 + f 1 + (tab m (fun j => f (j+2))).sum := by
  simp only [tab,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons]
  simp [Function.comp_def,Nat.add_assoc]

theorem incidence_mass (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) :
    (A c).card = inc A v c 1+(ix r A v c).sum := by
  have val (y : K) : ToroidalSide40Reshift.base A v c y ≤ load A v y :=
    card_le_card (erase_subset _ _)
  let q := r.headD 0
  have full := hits_total (ToroidalSide40Reshift.base A v c) (range (q+1)) (A c) (v c)
    (fun y => mem_range.mpr (Nat.lt_succ_of_le ((val y).trans (cap y))))
  simp_rw [original_hits] at full
  have vanish : inc A v c (q+1)=0 := Nat.eq_zero_of_le_zero ((inc_le A v c _).trans
    (level_vanish (fun y => Nat.lt_succ_of_le (cap y))).le)
  rw [sum_range_succ,vanish,Nat.add_zero] at full
  have sq : (tab q (fun k => inc A v c (k+1))).sum=(A c).card := (tab_total _ _).trans full
  have succ : q=q-1+1 := by change r.headD 0=_; omega
  conv_lhs at sq => rw [succ]
  simp only [tab,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map] at sq
  exact sq.symm

theorem own_at (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) (k : ℕ) :
    (own (A c).card (ix r A v c)).getD k 0=inc A v c k := by
  have full := incidence_mass r A v c pos cap
  cases k with
  | zero => exact (inc_zero A v c).symm
  | succ k =>
    cases k with
    | zero => change (A c).card-(ix r A v c).sum=inc A v c 1; omega
    | succ k =>
      change (tab _ _).getD k 0=inc A v c (k+2)
      rw [tab_at]
      split
      · rfl
      · exact (Nat.eq_zero_of_le_zero ((inc_le _ _ _ _).trans
          (level_vanish (fun y => by have := cap y; omega)).le)).symm

/-- The body incidences of one physical column never exceed the number of body rows. -/
theorem body_capacity (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v))) :
    (ix r A v c).sum ≤ cost r := by
  let q := r.headD 0-1
  let t := load A v
  let Src := (univ.filter (fun y=>2 ≤ t y)).filter (fun y=>c∈row A univ v y)
  have fibers (k : ℕ) : inc A v c (k+2)=(Src.filter (fun y=>t y-2=k)).card := by
    apply congrArg Finset.card
    ext y
    simp only [Src,inc,level,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,h⟩; exact ⟨⟨by change 2 ≤ load A v y; omega,h⟩,by change load A v y-2=k; omega⟩
    · rintro ⟨⟨b,h⟩,e⟩; exact ⟨by change t y=_; omega,h⟩
  calc
    _ = ∑ k∈range q, inc A v c (k+2) := tab_total _ _
    _ = (Src.filter (fun y=>t y-2∈range q)).card := by simp_rw [fibers]; apply sum_card_fiberwise_eq_card_filter
    _ ≤ Src.card := card_filter_le _ _
    _ ≤ _ := (card_filter_le _ _).trans (body_inc_bound t r order)

end ToroidalSide48Vectors

namespace ToroidalSide48Returned
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide48Hist ToroidalSide48Vectors
open ToroidalSide48Profiles
namespace N
export ToroidalSide48Numeric (body old own atLevels base after shape bounds score witness target Plan)
end N
abbrev K := Fin 48

def hitvec (q : ℕ) (f : K→ℕ) (S : Finset K) (t : K) :=
  tab q (fun k => hits (level f k) S t)

theorem base_at (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v)))
    (total : (∑y, load A v y)=48) (ex : cost r=(level (load A v) 0).card)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) (k : ℕ) :
    (N.base r (A c).card (ix r A v c)).getD k 0=(level (ToroidalSide40Reshift.base A v c) k).card := by
  have ol := old_at _ r order total ex cap
  have ow := own_at r A v c pos cap
  have size : (N.old r).length=r.headD 0+1 := by
    simp only [ToroidalSide48Numeric.old,ToroidalSide48Numeric.body,List.length_append,
      List.length_cons,List.length_nil,List.length_map,List.length_range]
    omega
  change (tab (N.old r).length _).getD k 0=_
  rw [tab_at]
  split
  · simp only [ol,ow]; exact (base_count A v c k).symm
  · apply Eq.symm
    apply level_vanish
    intro y
    have le : ToroidalSide40Reshift.base A v c y ≤ load A v y := card_le_card (erase_subset _ _)
    have := cap y
    omega

theorem actual_shift (f : K→ℕ) (S : Finset K) (B : List ℕ) (M : List ℕ) (b : ℕ)
    (nodup : M.Nodup) (cover : ∀y,f y < B.length)
    (base_ok : ∀k,B.getD k 0=(level f k).card) :
    ∃ t : K, N.score S.card B (hitvec B.length f S t) M b := by
  let E := level f 0
  let U := univ.filter (fun y => f y∈M.toFinset)
  obtain ⟨t,score⟩ := choose_score S E U b
  let h := hitvec B.length f S t
  have hv (k : ℕ) : h.getD k 0=hits (level f k) S t := by
    change (tab _ _).getD k 0=_
    rw [tab_at]
    split
    · rfl
    · have z : (level f k).card=0 := level_vanish (fun y => by have := cover y; omega)
      exact (Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans z.le)).symm
  have hU : N.atLevels M h=hits U S t := by
    unfold ToroidalSide48Numeric.atLevels
    simp_rw [hv]
    rw [←List.sum_toFinset _ nodup]
    exact hits_levels _ _ _ _
  have bU : N.atLevels M B=U.card := by
    unfold ToroidalSide48Numeric.atLevels
    simp_rw [base_ok]
    rw [←List.sum_toFinset _ nodup]
    exact card_levels _ _
  refine ⟨t,?_⟩
  change S.card*B.getD 0 0+48*b*N.atLevels M h ≤ 48*h.getD 0 0+S.card*b*N.atLevels M B
  rw [base_ok,hv,hU,bU]
  simpa only [Fintype.card_fin] using score

theorem physical_hits (f : K→ℕ) (S : Finset K) (t : K) (B : List ℕ) (sing : ℕ)
    (cover : ∀y,f y < B.length) (base_ok : ∀k,B.getD k 0=(level f k).card)
    (empty_hits : hits (level f 0) S t ≤ sing) :
    hitvec B.length f S t∈ToroidalSide48Numeric.vectors (N.bounds B sing) S.card := by
  have h := ToroidalSide48Numeric.mem_vectors_map (List.range B.length) (fun k=>hits (level f k) S t)
    (fun k=>if k=0 then min sing (B.getD k 0) else B.getD k 0) (by
      intro k hk
      have less : hits (level f k) S t ≤ B.getD k 0 := (card_filter_le _ _).trans (base_ok k).ge
      split
      · next eq => subst k; exact Nat.le_min.mpr ⟨empty_hits,less⟩
      · exact less)
  have mass : (hitvec B.length f S t).sum=S.card := (tab_total _ _).trans
    (hits_total _ _ _ _ (fun y => mem_range.mpr (cover y)))
  change hitvec B.length f S t ∈ ToroidalSide48Numeric.vectors (N.bounds B sing) (hitvec B.length f S t).sum at h
  rwa [mass] at h

theorem after_at (f : K→ℕ) (S : Finset K) (t : K) (B : List ℕ)
    (cover : ∀ y,f y < B.length) (base_ok : ∀k,B.getD k 0=(level f k).card) (k : ℕ) :
    (N.after B (hitvec B.length f S t)).getD k 0=(level (added f S t) k).card := by
  let h := hitvec B.length f S t
  have hv (j : ℕ) : h.getD j 0=hits (level f j) S t := by
    change (tab _ _).getD j 0=_
    rw [tab_at]
    split
    · rfl
    · have z : (level f j).card=0 := level_vanish (fun y => by have := cover y; omega)
      exact (Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans z.le)).symm
  change (tab (B.length+1) _).getD k 0=_
  rw [tab_at]
  split
  · next hk =>
    change B.getD k 0-h.getD k 0+(if k=0 then 0 else h.getD (k-1) 0)=_
    rw [base_ok,hv]
    cases k with
    | zero => have := zero_transition f S t; simp only [if_true,Nat.add_zero]; omega
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,hv]
      have := succ_transition f S t k
      have le : hits (level f (k+1)) S t ≤ (level f (k+1)).card := card_filter_le _ _
      omega
  · apply Eq.symm
    apply level_vanish
    intro y
    have := cover y
    unfold added
    split <;> omega

end ToroidalSide48Returned

namespace ToroidalSide48Reify
open Finset ToroidalSide40Reshift ToroidalSide48Hist
abbrev K := Fin 48

private def block (xs : List ℕ) (k : ℕ) := if 2 ≤ k then List.replicate (xs.getD k 0) k else []

private def expand (xs : List ℕ) (q : ℕ) := (List.range q).reverse.flatMap (block xs)

private theorem expand_succ (xs : List ℕ) (q : ℕ) :
    expand xs (q+1)=block xs q ++ expand xs q := by simp [expand,List.range_succ]

private theorem block_val (xs : List ℕ) {k a : ℕ} (ha : a∈block xs k) : a=k := by
  unfold block at ha
  split at ha
  · exact (List.mem_replicate.mp ha).2
  · simp at ha

private theorem in_expand (xs : List ℕ) {q a : ℕ} (ha : a∈expand xs q) : a < q := by
  obtain ⟨k,mem,hit⟩ := List.mem_flatMap.mp ha
  rw [block_val xs hit]
  exact List.mem_range.mp (List.mem_reverse.mp mem)

private theorem expand_sorted (xs : List ℕ) (q : ℕ) : (expand xs q).Pairwise (·≥·) := by
  induction q with
  | zero => simp [expand]
  | succ q ih =>
    rw [expand_succ,List.pairwise_append]
    refine ⟨?_,ih,?_⟩
    · unfold block; split <;> simp
    · intro a ha b hb
      rw [block_val xs ha]
      exact (in_expand xs hb).le

private theorem expand_count (xs : List ℕ) (q k : ℕ) :
    (expand xs q).count k=if 2 ≤ k ∧ k < q then xs.getD k 0 else 0 := by
  induction q with
  | zero => simp [expand]
  | succ q ih =>
    rw [expand_succ,List.count_append,ih]
    by_cases eq : q=k
    · subst q
      by_cases active : 2 ≤ k <;> simp [block,active]
    · have step : (2 ≤ k ∧ k < q+1) ↔ (2 ≤ k ∧ k < q) := by omega
      simp only [step]
      by_cases active : 2 ≤ q <;> simp [block,active,List.count_replicate,eq]

theorem shape_sorted (xs : List ℕ) : (ToroidalSide48Numeric.shape xs).Pairwise (·≥·) := expand_sorted xs _

theorem shape_order (xs : List ℕ) (t : K→ℕ) (ok : ∀k,xs.getD k 0=(level t k).card) :
    (ToroidalSide48Numeric.shape xs).Perm ((univ.filter (fun y=>2 ≤ t y)).toList.map t) := by
  let l := (univ.filter (fun y=>2 ≤ t y)).toList.map t
  change (expand xs xs.length).Perm l
  apply List.perm_iff_count.mpr
  intro k
  rw [expand_count]
  by_cases body : 2 ≤ k
  · rw [body_count t l (List.Perm.refl _) k body,←ok]
    by_cases inside : k < xs.length
    · simp [inside,body]
    · simp [inside]
  · have absent (h : k∈l) : False := by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact body (mem_filter.mp (mem_toList.mp hy)).2
    simp [body,List.count_eq_zero_of_not_mem absent]

end ToroidalSide48Reify

namespace ToroidalSide48Physical
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide48Hist
open ToroidalSide48Vectors ToroidalSide48Returned ToroidalSide48Reify ToroidalSide48Numeric
open ToroidalSide48Profiles
abbrev K := Fin 48

private theorem choose_column (p : Plan) (hp : p∈plans) (A : K → Finset K) (v : K→K)
    (C : Finset K) (inside : ∀y,row A univ v y⊆C)
    (cols : List ℕ) (cs : cols.Perm (C.toList.map (fun c=>(A c).card)))
    (order : p.rows.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)))
    (demand : (cols.map p.limit).sum < p.demand) :
    ∃c∈C,p.limit (A c).card < (p.watch.map (inc A v c)).sum := by
  have lim : (cols.map p.limit).sum=∑ c∈C,p.limit (A c).card := by
    rw [(cs.map p.limit).sum_eq,List.map_map]
    exact (Multiset.sum_map_toList C.val _).trans (Finset.sum_map_val C _)
  have count (ks : List ℕ) (yes : ∀ k∈ks,2 ≤ k) :
      (∑ c∈C, (ks.map (inc A v c)).sum)=(ks.map (fun k=>k*p.rows.count k)).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons,List.sum_cons,sum_add_distrib]
      rw [ih (fun j hj=>yes j (by simp [hj])),column_sum A v C inside k,
        body_count _ _ order k (yes k (by simp))]
  by_contra! fail
  have upper := sum_le_sum (s:=C) (fun i hi=>fail i hi)
  rw [count _ (plan_rows p hp).2,←lim] at upper
  exact demand.not_ge upper

/-- Apply the checked finite certificate to actual rows and a new shift of one column. -/
theorem of_plan (p : Plan) (hp : p∈plans) (A : K → Finset K) (v : K→K)
    (total : (∑y,load A v y)=48) (C : Finset K) (inside : ∀y,row A univ v y⊆C)
    (cols : List ℕ) (cs : cols.Perm (C.toList.map (fun c=>(A c).card)))
    (fit : p.fits cols p.rows)
    (order : p.rows.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)))
    (sorted : p.rows.Pairwise (·≥·)) (ex : cost p.rows=(level (load A v) 0).card)
    (opt : ∀w:K→K,(level (load A v) 0).card≤(level (load A w) 0).card) :
    ∃ w : K→K, ∃ r : List ℕ, r.Perm ((univ.filter (fun y=>2 ≤ load A w y)).toList.map (load A w)) ∧
      r.Pairwise (·≥·) ∧ target cols.length r=true := by
  classical
  obtain ⟨c,hc,high⟩ := choose_column p hp A v C inside cols cs order fit.2.2.2
  have colmem : (A c).card∈p.sizes := fit.2.2.1 _ (cs.mem_iff.mpr
    (List.mem_map.mpr ⟨c,mem_toList.mpr hc,rfl⟩))
  let r := p.rows
  let s := (A c).card
  let a := ix r A v c
  let B := ToroidalSide48Numeric.base r s a
  let f := ToroidalSide40Reshift.base A v c
  have cap (y : K) : load A v y ≤ r.headD 0 := point_upper _ r order sorted (plan_rows p hp).1 _
  have pos : 1 ≤ r.headD 0 := by
    obtain ⟨a,l,e⟩ := List.exists_cons_of_ne_nil (plan_rows p hp).1
    have mem := order.mem_iff.mp (e ▸ List.mem_cons_self : a∈p.rows)
    obtain ⟨y,hy,h⟩ := List.mem_map.mp mem
    have := (mem_filter.mp (mem_toList.mp hy)).2
    change 1 ≤ p.rows.headD 0; rw [e]; change 1 ≤ a; omega
  have full : s=inc A v c 1+a.sum := incidence_mass r A v c pos cap
  have own (k : ℕ) : (ToroidalSide48Numeric.own s a).getD k 0=inc A v c k := own_at r A v c pos cap k
  have single : (level (load A v) 1).card=48-r.sum := singles_count _ r order total
  have lower := singleton_capacity A v c opt
  simp only [Fintype.card_fin] at lower
  have inc1 : inc A v c 1 ≤ 48-r.sum := (inc_le A v c 1).trans_eq single
  have body : a.sum ≤ cost r := body_capacity r A v c order
  have eligible : eligible p s a := by
    refine ⟨by omega,?_,?_,?_,?_⟩
    · change s-a.sum ≤ 48-r.sum; omega
    · change s-cost r ≤ s-a.sum; omega
    · rw [show s-a.sum=inc A v c 1 by omega,ex]; exact lower
    · change p.limit s < (p.watch.map (fun k => (ToroidalSide48Numeric.own s a).getD k 0)).sum
      simp only [own]; exact high
  have accepted := local_shift p hp s colmem a (ix_allowed r A v c order) eligible
  have B_at (k : ℕ) : B.getD k 0=(level f k).card := base_at r A v c order total ex pos cap k
  have Bwide : B.length=r.headD 0+1 := by
    simp only [B,ToroidalSide48Numeric.base,ToroidalSide48Numeric.old,ToroidalSide48Numeric.body,
      List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range]; omega
  have cover (y : K) : f y < B.length := by
    rw [Bwide]
    exact Nat.lt_succ_of_le ((card_le_card (erase_subset _ _)).trans (cap y))
  let wb := witness p s a
  obtain ⟨t,ht⟩ := actual_shift f (A c) B wb.1 wb.2 (witness_nodup p s a) cover B_at
  have h0 := (optimal_hits A v c t opt).trans (original_hits A v c 0).le
  change hits (level f 0) (A c) t ≤ inc A v c 1 at h0
  have hmem := physical_hits f (A c) t B (s-a.sum) cover B_at (by omega)
  let counts := after B (hitvec B.length f (A c) t)
  have yes := accepted _ hmem ht
  let w := Function.update v c t
  have loadw : load A w = added f (A c) t := funext (row_update A v c t)
  refine ⟨w,shape counts,shape_order counts _ ?_,shape_sorted counts,?_⟩
  · intro k
    rw [loadw]
    exact after_at _ _ _ _ cover B_at k
  · rw [←fit.1]
    exact yes

end ToroidalSide48Physical

namespace ToroidalSide48
open Finset ToroidalThreeHorizontal ToroidalSmallColumns ToroidalSide48Numeric
open ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide48Horizontal
open ToroidalSide48Profiles ToroidalSide48Counts

theorem horizontal (R : K → Finset K) (s C : Finset K) (r : List ℕ)
    (order : r.Perm (s.toList.map (fun i => (R i).card)))
    (ok : target C.card r=true) (inside : ∀ i∈s,R i⊆C) : Placed R s := by
  classical
  let size := fun i => (R i).card
  have lift : Relation.Comp (fun shape ids => shape=List.map size ids) List.Perm r s.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨ids,shape,perm⟩ := lift
  have nd := perm.nodup_iff.mpr s.nodup_toList
  have setEq := (List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset
  have support (i) (hi:i∈ids) := inside i (Finset.mem_toList.mp (perm.mem_iff.mp hi))
  have place (h : Placed R ids.toFinset) : Placed R s := setEq ▸ h
  have cap (k : ℕ) (hk:k∈r) : k ≤ C.card := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (order.mem_iff.mp hk)
    exact card_le_card (inside i (Finset.mem_toList.mp hi))
  have head : r.headD 0 ≤ C.card := by
    cases r with
    | nil => simp
    | cons a tail => exact cap a (List.mem_cons_self ..)
  simp only [target,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at ok
  rcases ok with safe|long|greedy|packed
  · apply place
    apply from_shared R C C.card le_rfl ids nd support
    rw [←shape]
    exact safe_implies_shared C.card [] r safe
  · omega
  · exact place (from_shared R C C.card le_rfl ids nd support (shape ▸ greedy))
  · exact place (from_packed R C ids r nd support shape.symm packed)

/-- Any paired 48-mark board on which some column rotations leave at most
thirteen rows empty admits a column transversal. -/
theorem low (A : K → Finset K) (mass : (∑i,(A i).card)=48)
    (paired : ∀i,(A i).Nonempty → 2≤(A i).card)
    (quick : ∃v : K→K,(level (load A v) 0).card ≤ 13) :
    ∃ w : K→K, Placed (row A univ w) (univ.filter (fun y=>2 ≤ load A w y)) := by
  classical
  let C := univ.filter (fun i=>(A i).Nonempty)
  obtain ⟨sum,two⟩ := ToroidalProfilePacking.columns A mass paired
  let c := C.toList.map (fun i=>(A i).card)
  have cp : c.Perm (C.toList.map (fun i=>(A i).card)) := List.Perm.refl _
  let holes (w : K→K) := (level (load A w) 0).card
  obtain ⟨initial,ceiling⟩ := quick
  change holes initial ≤ 13 at ceiling
  let attained (k : ℕ) := ∃z : K→K, holes z=k
  have existsCount : ∃k,attained k := ⟨holes initial,initial,rfl⟩
  obtain ⟨v,mine⟩ := Nat.find_spec existsCount
  have opt (w : K→K) : holes v ≤ holes w := mine.trans_le (Nat.find_min' existsCount ⟨w,rfl⟩)
  have cap := (opt initial).trans ceiling
  have inside (w : K→K) (y : K) : row A univ w y ⊆ C := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,⟨_,(mem_filter.mp hi).2⟩⟩
  have rowsum : (∑ y,load A v y)=48 := (row_sum A univ v).trans mass
  obtain ⟨r,order,small,sorted,ex⟩ := ToroidalProfilePacking.summarize (load A v) rowsum
  change cost r=holes v at ex
  have width : c.length=C.card := by simpa [C] using cp.length_eq
  rcases dispatch c r (cp.sum_eq.trans sum) (fun k hk=>two k (cp.mem_iff.mp hk))
      small sorted (ex.le.trans cap) with direct | ⟨p,hp,fit⟩ | ⟨o,op,better⟩ | ⟨er,o,oc,op⟩
  · exact ⟨v,horizontal _ _ _ _ order (width ▸ direct) (fun i _=>inside v i)⟩
  · have same := fit.2.1
    obtain ⟨w,r',ord,pw,accept⟩ := ToroidalSide48Physical.of_plan p hp A v rowsum C (inside v) c cp
      (show p.fits c p.rows by rw [same]; exact fit) (same.symm ▸ order) (same.symm ▸ sorted) (same.symm ▸ ex) opt
    exact ⟨w,horizontal _ _ _ _ ord (width ▸ accept) (fun i _=>inside w i)⟩
  · obtain ⟨w,low⟩ := ToroidalSide35Empty.of_support_order A C o
      (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩) (op.trans cp)
    change holes w ≤ bound o at low
    have best := opt w
    omega

  · subst r
    exact ToroidalSide48Repair.from_profile A v C o (inside v) (op.trans cp) oc order

end ToroidalSide48

/-- A physical column placement with at most 13 empty rows suffices on side 48. -/
theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro A mass paired
  dsimp only
  intro quick
  exact ToroidalSide48.low A mass paired quick

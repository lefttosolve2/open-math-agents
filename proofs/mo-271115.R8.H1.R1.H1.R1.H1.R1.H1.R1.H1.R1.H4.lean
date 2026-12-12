import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Column rotations leave at most fifteen empty rows. The proof records
the 782 sorted partitions that can need fourteen, including the five that
can need fifteen.
Credit: @Katsurado
-/
namespace ToroidalSmallColumns
open Finset
variable {K I : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] [DecidableEq I]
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
    ∃ v : I → K, (emptyIn R E cols.toFinset v).card ≤
      curve (Fintype.card K) E.card (cols.map (fun i => (R i).card)) := by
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
    ∃ v : I → K, (univ.filter (fun y => (row R s v y).card = 0)).card ≤
      curve (Fintype.card K) (Fintype.card K) sizes := by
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
    ∃ v : I → K, (univ.filter (fun y => (row R univ v y).card = 0)).card ≤
      curve (Fintype.card K) (Fintype.card K) sizes := by
  obtain ⟨v,bound⟩ := of_size_order R s sizes order
  have same (y : K) : row R univ v y = row R s v y := by
    ext i
    simp only [row,mem_filter,mem_univ,true_and]
    exact ⟨fun hy => ⟨support i ⟨y-v i,hy⟩,hy⟩, And.right⟩
  exact ⟨v,by simpa only [same] using bound⟩

end ToroidalSide35Empty

namespace ToroidalProfilePacking
open Finset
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


namespace ToroidalSide49Counts

def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s=>e*(49-s)/49) 49

def exceptional : List (List ℕ) := [[7,7,7,7,7,7,7],[7,7,7,8,10,10],[7,10,10,10,12],[8,8,8,8,8,9],[9,10,10,10,10]]

def fourteenLists : ℕ → ℕ → List (List ℕ)
  | 3, 14 => [[14,14,21],[14,16,19]]
  | 3, 16 => [[16,16,17]]
  | 4, 2 => [[2,14,14,19]]
  | 4, 3 => [[3,14,16,16]]
  | 4, 4 => [[4,13,16,16]]
  | 4, 5 => [[5,12,14,18],[5,12,15,17],[5,12,16,16],[5,14,14,16],[5,14,15,15]]
  | 4, 6 => [[6,8,14,21],[6,8,16,19],[6,10,12,21],[6,10,14,19],[6,10,15,18],[6,10,16,17],[6,12,12,19],[6,12,13,18],[6,12,14,17],[6,12,15,16],[6,13,13,17],[6,13,14,16],[6,13,15,15],[6,14,14,15]]
  | 4, 7 => [[7,7,14,21],[7,9,15,18],[7,10,14,18],[7,10,15,17],[7,10,16,16],[7,12,12,18],[7,12,13,17],[7,12,14,16],[7,12,15,15],[7,13,13,16],[7,13,14,15],[7,14,14,14]]
  | 4, 8 => [[8,8,12,21],[8,8,13,20],[8,8,14,19],[8,8,16,17],[8,9,13,19],[8,9,15,17],[8,9,16,16],[8,10,10,21],[8,10,12,19],[8,10,14,17],[8,10,15,16],[8,11,13,17],[8,11,14,16],[8,11,15,15],[8,12,12,17],[8,12,13,16],[8,12,14,15],[8,13,13,15],[8,13,14,14]]
  | 4, 9 => [[9,10,10,20],[9,10,12,18],[9,10,13,17],[9,10,14,16],[9,10,15,15],[9,11,11,18],[9,11,12,17],[9,11,13,16],[9,11,14,15],[9,12,12,16],[9,12,13,15],[9,12,14,14],[9,13,13,14]]
  | 4, 10 => [[10,10,10,19],[10,10,11,18],[10,10,12,17],[10,10,13,16],[10,10,14,15],[10,11,11,17],[10,11,12,16],[10,11,13,15],[10,11,14,14],[10,12,12,15],[10,12,13,14],[10,13,13,13]]
  | 4, 11 => [[11,11,11,16],[11,11,12,15],[11,11,13,14],[11,12,12,14],[11,12,13,13]]
  | 4, 12 => [[12,12,12,13]]
  | 5, 2 => [[2,5,12,14,16],[2,5,14,14,14],[2,7,10,15,15],[2,7,12,14,14],[2,8,8,12,19],[2,8,8,14,17],[2,8,10,10,19],[2,8,10,12,17],[2,8,11,14,14],[2,8,12,13,14],[2,8,13,13,13],[2,9,10,10,18],[2,9,10,12,16],[2,9,12,13,13],[2,10,10,10,17],[2,10,10,11,16],[2,10,10,12,15],[2,10,11,11,15],[2,11,11,11,14]]
  | 5, 3 => [[3,6,10,12,18],[3,6,10,14,16],[3,6,10,15,15],[3,6,12,12,16],[3,6,12,14,14],[3,7,13,13,13],[3,8,8,14,16],[3,8,10,12,16],[3,8,10,14,14],[3,8,12,12,14],[3,8,12,13,13],[3,9,11,12,14],[3,10,10,10,16],[3,10,10,11,15],[3,10,10,12,14],[3,10,10,13,13],[3,10,11,12,13],[3,10,12,12,12]]
  | 5, 4 => [[4,5,11,14,15],[4,5,12,14,14],[4,6,11,14,14],[4,6,13,13,13],[4,7,9,14,15],[4,7,10,14,14],[4,7,12,12,14],[4,7,12,13,13],[4,8,8,14,15],[4,8,9,14,14],[4,8,11,11,15],[4,8,11,12,14],[4,9,10,12,14],[4,9,10,13,13],[4,9,11,11,14],[4,9,11,12,13],[4,9,12,12,12],[4,10,10,10,15],[4,10,10,12,13],[4,11,11,11,12]]
  | 5, 5 => [[5,5,7,14,18],[5,5,7,16,16],[5,5,10,12,17],[5,5,10,13,16],[5,5,10,14,15],[5,5,11,14,14],[5,5,12,12,15],[5,5,12,13,14],[5,5,13,13,13],[5,6,8,14,16],[5,6,8,15,15],[5,6,10,10,18],[5,6,10,12,16],[5,6,10,13,15],[5,6,10,14,14],[5,6,12,12,14],[5,6,12,13,13],[5,7,7,12,18],[5,7,7,14,16],[5,7,7,15,15],[5,7,8,13,16],[5,7,8,14,15],[5,7,9,14,14],[5,7,10,10,17],[5,7,10,11,16],[5,7,10,12,15],[5,7,10,13,14],[5,7,11,11,15],[5,7,11,12,14],[5,7,11,13,13],[5,7,12,12,13],[5,8,8,8,20],[5,8,8,12,16],[5,8,8,13,15],[5,8,8,14,14],[5,8,10,10,16],[5,8,10,11,15],[5,8,10,12,14],[5,8,10,13,13],[5,8,11,11,14],[5,8,11,12,13],[5,8,12,12,12],[5,9,9,12,14],[5,9,9,13,13],[5,9,10,10,15],[5,9,10,12,13],[5,10,10,10,14],[5,10,10,11,13],[5,10,10,12,12],[5,10,11,11,12],[5,11,11,11,11]]
  | 5, 6 => [[6,6,6,10,21],[6,6,6,12,19],[6,6,6,13,18],[6,6,6,14,17],[6,6,6,15,16],[6,6,7,12,18],[6,6,7,13,17],[6,6,7,14,16],[6,6,7,15,15],[6,6,8,8,21],[6,6,8,10,19],[6,6,8,12,17],[6,6,8,13,16],[6,6,8,14,15],[6,6,9,10,18],[6,6,9,11,17],[6,6,9,12,16],[6,6,9,13,15],[6,6,9,14,14],[6,6,10,10,17],[6,6,10,11,16],[6,6,10,12,15],[6,6,10,13,14],[6,6,11,11,15],[6,6,11,12,14],[6,6,11,13,13],[6,6,12,12,13],[6,7,7,12,17],[6,7,7,13,16],[6,7,7,14,15],[6,7,8,12,16],[6,7,8,13,15],[6,7,8,14,14],[6,7,9,10,17],[6,7,9,12,15],[6,7,9,13,14],[6,7,10,10,16],[6,7,10,11,15],[6,7,10,12,14],[6,7,10,13,13],[6,7,11,11,14],[6,7,11,12,13],[6,7,12,12,12],[6,8,8,8,19],[6,8,8,10,17],[6,8,8,11,16],[6,8,8,12,15],[6,8,8,13,14],[6,8,9,10,16],[6,8,9,11,15],[6,8,9,12,14],[6,8,9,13,13],[6,8,10,10,15],[6,8,10,11,14],[6,8,10,12,13],[6,8,11,11,13],[6,8,11,12,12],[6,9,9,10,15],[6,9,9,11,14],[6,9,9,12,13],[6,9,10,10,14],[6,9,10,11,13],[6,9,10,12,12],[6,9,11,11,12],[6,10,10,10,13],[6,10,10,11,12],[6,10,11,11,11]]
  | 5, 7 => [[7,7,7,7,21],[7,7,7,9,19],[7,7,7,10,18],[7,7,7,11,17],[7,7,7,12,16],[7,7,7,13,15],[7,7,7,14,14],[7,7,8,9,18],[7,7,8,10,17],[7,7,8,11,16],[7,7,8,12,15],[7,7,8,13,14],[7,7,9,9,17],[7,7,9,10,16],[7,7,9,11,15],[7,7,9,12,14],[7,7,9,13,13],[7,7,10,10,15],[7,7,10,11,14],[7,7,10,12,13],[7,7,11,11,13],[7,7,11,12,12],[7,8,8,9,17],[7,8,8,10,16],[7,8,8,11,15],[7,8,8,12,14],[7,8,8,13,13],[7,8,9,9,16],[7,8,9,10,15],[7,8,9,11,14],[7,8,9,12,13],[7,8,10,10,14],[7,8,10,11,13],[7,8,10,12,12],[7,8,11,11,12],[7,9,9,9,15],[7,9,9,10,14],[7,9,9,11,13],[7,9,9,12,12],[7,9,10,10,13],[7,9,10,11,12],[7,9,11,11,11],[7,10,10,10,12],[7,10,10,11,11]]
  | 5, 8 => [[8,8,8,8,17],[8,8,8,9,16],[8,8,8,10,15],[8,8,8,11,14],[8,8,8,12,13],[8,8,9,9,15],[8,8,9,10,14],[8,8,9,11,13],[8,8,9,12,12],[8,8,10,10,13],[8,8,10,11,12],[8,8,11,11,11],[8,9,9,9,14],[8,9,9,10,13],[8,9,9,11,12],[8,9,10,10,12],[8,9,10,11,11],[8,10,10,10,11]]
  | 5, 9 => [[9,9,9,9,13],[9,9,9,10,12],[9,9,9,11,11],[9,9,10,10,11],[9,10,10,10,10]]
  | 6, 2 => [[2,2,5,12,14,14],[2,2,10,10,10,15],[2,3,8,8,14,14],[2,5,7,7,14,14],[2,5,7,10,10,15],[2,5,8,8,12,14],[2,5,8,8,13,13],[2,5,10,10,10,12],[2,5,10,10,11,11],[2,6,6,10,10,15],[2,6,8,8,12,13],[2,6,8,11,11,11],[2,6,9,10,10,12],[2,6,9,10,11,11],[2,6,10,10,10,11],[2,7,7,7,9,17],[2,7,7,7,10,16],[2,7,7,7,11,15],[2,7,7,7,12,14],[2,7,7,8,10,15],[2,7,7,8,11,14],[2,7,7,9,9,15],[2,7,7,9,10,14],[2,7,7,9,12,12],[2,7,7,10,10,13],[2,7,7,10,11,12],[2,7,7,11,11,11],[2,7,8,9,9,14],[2,7,8,10,10,12],[2,7,8,10,11,11],[2,7,9,9,10,12],[2,7,9,9,11,11],[2,7,9,10,10,11],[2,7,10,10,10,10],[2,8,8,8,8,15],[2,8,8,8,9,14],[2,8,8,8,10,13],[2,8,8,8,11,12],[2,8,8,9,9,13],[2,8,8,9,10,12],[2,8,8,10,10,11],[2,8,9,10,10,10],[2,9,9,9,9,11],[2,9,9,9,10,10]]
  | 6, 3 => [[3,3,10,10,10,13],[3,3,10,10,11,12],[3,4,10,10,10,12],[3,5,6,10,10,15],[3,5,6,10,12,13],[3,5,8,10,10,13],[3,5,9,10,10,12],[3,5,10,10,10,11],[3,6,6,6,10,18],[3,6,6,6,12,16],[3,6,6,6,14,14],[3,6,6,8,10,16],[3,6,6,8,12,14],[3,6,6,9,11,14],[3,6,6,10,10,14],[3,6,6,10,11,13],[3,6,6,10,12,12],[3,6,7,10,10,13],[3,6,7,10,11,12],[3,6,8,8,8,16],[3,6,8,8,10,14],[3,6,8,8,12,12],[3,6,8,9,11,12],[3,6,8,10,10,12],[3,6,9,9,10,12],[3,6,9,9,11,11],[3,6,9,10,10,11],[3,6,10,10,10,10],[3,7,7,10,10,12],[3,7,7,10,11,11],[3,7,8,8,9,14],[3,7,8,8,10,13],[3,7,8,9,9,13],[3,7,8,9,11,11],[3,7,8,10,10,11],[3,7,9,9,9,12],[3,7,9,9,10,11],[3,7,9,10,10,10],[3,8,8,8,8,14],[3,8,8,8,9,13],[3,8,8,8,10,12],[3,8,8,9,9,12],[3,8,8,10,10,10],[3,8,9,9,9,11],[3,9,9,9,9,10]]
  | 6, 4 => [[4,4,8,11,11,11],[4,5,5,7,14,14],[4,5,5,10,12,13],[4,5,7,7,12,14],[4,5,7,11,11,11],[4,5,10,10,10,10],[4,6,6,8,11,14],[4,6,6,10,10,13],[4,6,6,11,11,11],[4,6,7,10,10,12],[4,6,8,8,8,15],[4,6,8,8,9,14],[4,6,8,9,11,11],[4,6,9,9,10,11],[4,6,9,10,10,10],[4,7,7,7,7,17],[4,7,7,7,8,16],[4,7,7,7,9,15],[4,7,7,7,10,14],[4,7,7,7,12,12],[4,7,7,8,8,15],[4,7,7,8,9,14],[4,7,7,9,10,12],[4,7,7,9,11,11],[4,7,7,10,10,11],[4,7,8,8,8,14],[4,7,8,8,9,13],[4,7,8,10,10,10],[4,7,9,9,9,11],[4,7,9,9,10,10],[4,8,8,8,8,13],[4,8,8,8,9,12],[4,9,9,9,9,9]]
  | 6, 5 => [[5,5,5,5,12,17],[5,5,5,5,13,16],[5,5,5,5,14,15],[5,5,5,6,14,14],[5,5,5,7,10,17],[5,5,5,7,12,15],[5,5,5,7,13,14],[5,5,5,8,10,16],[5,5,5,8,12,14],[5,5,5,8,13,13],[5,5,5,9,12,13],[5,5,5,10,10,14],[5,5,5,10,11,13],[5,5,5,10,12,12],[5,5,5,11,11,12],[5,5,6,7,10,16],[5,5,6,7,12,14],[5,5,6,8,10,15],[5,5,6,10,10,13],[5,5,6,10,11,12],[5,5,6,11,11,11],[5,5,7,7,7,18],[5,5,7,7,10,15],[5,5,7,7,11,14],[5,5,7,7,12,13],[5,5,7,8,8,16],[5,5,7,8,10,14],[5,5,7,8,12,12],[5,5,7,9,9,14],[5,5,7,10,10,12],[5,5,7,10,11,11],[5,5,8,8,8,15],[5,5,8,8,10,13],[5,5,8,10,10,11],[5,5,9,9,9,12],[5,5,9,10,10,10],[5,6,6,6,10,16],[5,6,6,6,12,14],[5,6,6,6,13,13],[5,6,6,7,10,15],[5,6,6,7,12,13],[5,6,6,8,8,16],[5,6,6,8,10,14],[5,6,6,8,12,12],[5,6,6,9,10,13],[5,6,6,10,10,12],[5,6,6,10,11,11],[5,6,7,7,8,16],[5,6,7,7,10,14],[5,6,7,7,12,12],[5,6,7,8,8,15],[5,6,7,8,10,13],[5,6,7,9,10,12],[5,6,7,10,10,11],[5,6,8,8,8,14],[5,6,8,8,10,12],[5,6,8,10,10,10],[5,6,9,9,9,11],[5,6,9,9,10,10],[5,7,7,7,7,16],[5,7,7,7,8,15],[5,7,7,7,9,14],[5,7,7,7,10,13],[5,7,7,7,11,12],[5,7,7,8,8,14],[5,7,7,8,10,12],[5,7,7,8,11,11],[5,7,7,9,9,12],[5,7,7,9,10,11],[5,7,7,10,10,10],[5,7,8,8,8,13],[5,7,8,8,10,11],[5,7,8,9,9,11],[5,7,8,9,10,10],[5,7,9,9,9,10],[5,8,8,8,8,12],[5,8,8,8,10,10],[5,8,9,9,9,9]]
  | 6, 6 => [[6,6,6,6,6,19],[6,6,6,6,7,18],[6,6,6,6,8,17],[6,6,6,6,9,16],[6,6,6,6,10,15],[6,6,6,6,11,14],[6,6,6,6,12,13],[6,6,6,7,7,17],[6,6,6,7,8,16],[6,6,6,7,9,15],[6,6,6,7,10,14],[6,6,6,7,11,13],[6,6,6,7,12,12],[6,6,6,8,8,15],[6,6,6,8,9,14],[6,6,6,8,10,13],[6,6,6,8,11,12],[6,6,6,9,9,13],[6,6,6,9,10,12],[6,6,6,9,11,11],[6,6,6,10,10,11],[6,6,7,7,7,16],[6,6,7,7,8,15],[6,6,7,7,9,14],[6,6,7,7,10,13],[6,6,7,7,11,12],[6,6,7,8,8,14],[6,6,7,8,9,13],[6,6,7,8,10,12],[6,6,7,8,11,11],[6,6,7,9,9,12],[6,6,7,9,10,11],[6,6,7,10,10,10],[6,6,8,8,8,13],[6,6,8,8,9,12],[6,6,8,8,10,11],[6,6,8,9,9,11],[6,6,8,9,10,10],[6,6,9,9,9,10],[6,7,7,7,7,15],[6,7,7,7,8,14],[6,7,7,7,9,13],[6,7,7,7,10,12],[6,7,7,7,11,11],[6,7,7,8,8,13],[6,7,7,8,9,12],[6,7,7,8,10,11],[6,7,7,9,9,11],[6,7,7,9,10,10],[6,7,8,8,8,12],[6,7,8,8,9,11],[6,7,8,8,10,10],[6,7,8,9,9,10],[6,7,9,9,9,9],[6,8,8,8,8,11],[6,8,8,8,9,10],[6,8,8,9,9,9]]
  | 6, 7 => [[7,7,7,7,7,14],[7,7,7,7,8,13],[7,7,7,7,9,12],[7,7,7,7,10,11],[7,7,7,8,8,12],[7,7,7,8,9,11],[7,7,7,8,10,10],[7,7,7,9,9,10],[7,7,8,8,8,11],[7,7,8,8,9,10],[7,7,8,9,9,9],[7,8,8,8,8,10],[7,8,8,8,9,9]]
  | 6, 8 => [[8,8,8,8,8,9]]
  | 7, 2 => [[2,2,5,10,10,10,10],[2,2,6,9,10,10,10],[2,2,7,7,9,10,12],[2,2,7,7,10,10,11],[2,2,7,8,10,10,10],[2,2,7,9,9,10,10],[2,2,8,8,8,8,13],[2,3,7,7,10,10,10],[2,3,8,8,8,8,12],[2,3,8,8,8,10,10],[2,5,5,5,10,10,12],[2,5,5,7,10,10,10],[2,5,5,8,8,8,13],[2,5,6,6,10,10,10],[2,5,7,7,7,7,14],[2,5,7,7,7,10,11],[2,5,7,7,8,10,10],[2,5,8,8,8,8,10],[2,6,6,6,6,10,13],[2,6,6,6,9,10,10],[2,6,7,7,7,10,10],[2,6,7,8,8,9,9],[2,6,8,8,8,8,9],[2,7,7,7,7,7,12],[2,7,7,7,7,8,11],[2,7,7,7,7,9,10],[2,7,7,7,8,8,10],[2,7,7,7,8,9,9],[2,7,7,8,8,8,9],[2,7,8,8,8,8,8]]
  | 7, 3 => [[3,3,3,10,10,10,10],[3,3,6,6,10,10,11],[3,3,6,7,10,10,10],[3,3,7,9,9,9,9],[3,4,6,6,10,10,10],[3,5,5,6,10,10,10],[3,5,6,6,6,10,13],[3,5,6,6,9,10,10],[3,5,7,7,7,10,10],[3,6,6,6,6,6,16],[3,6,6,6,6,8,14],[3,6,6,6,6,9,13],[3,6,6,6,6,10,12],[3,6,6,6,6,11,11],[3,6,6,6,7,10,11],[3,6,6,6,8,8,12],[3,6,6,6,8,9,11],[3,6,6,6,8,10,10],[3,6,6,6,9,9,10],[3,6,6,7,7,10,10],[3,6,6,8,8,8,10],[3,6,7,8,8,8,9],[3,6,8,8,8,8,8],[3,7,7,7,7,7,11],[3,7,7,7,7,8,10],[3,7,7,7,7,9,9],[3,7,7,7,8,8,9],[3,7,7,8,8,8,8]]
  | 7, 4 => [[4,4,7,7,7,10,10],[4,4,8,8,8,8,9],[4,5,5,5,5,12,13],[4,5,5,5,10,10,10],[4,5,5,7,7,7,14],[4,5,7,7,7,7,12],[4,5,7,7,7,9,10],[4,5,8,8,8,8,8],[4,6,6,6,6,10,11],[4,6,6,6,7,10,10],[4,6,6,8,8,8,9],[4,6,7,7,8,8,9],[4,6,7,8,8,8,8],[4,7,7,7,7,7,10],[4,7,7,7,7,8,9],[4,7,7,7,8,8,8]]
  | 7, 5 => [[5,5,5,5,5,7,17],[5,5,5,5,5,8,16],[5,5,5,5,5,10,14],[5,5,5,5,5,11,13],[5,5,5,5,5,12,12],[5,5,5,5,6,10,13],[5,5,5,5,6,11,12],[5,5,5,5,7,7,15],[5,5,5,5,7,8,14],[5,5,5,5,7,10,12],[5,5,5,5,7,11,11],[5,5,5,5,8,8,13],[5,5,5,5,8,10,11],[5,5,5,5,9,10,10],[5,5,5,6,6,10,12],[5,5,5,6,6,11,11],[5,5,5,6,7,7,14],[5,5,5,6,7,10,11],[5,5,5,6,8,10,10],[5,5,5,7,7,7,13],[5,5,5,7,7,8,12],[5,5,5,7,7,10,10],[5,5,5,7,9,9,9],[5,5,5,8,8,8,10],[5,5,6,6,6,10,11],[5,5,6,6,7,10,10],[5,5,6,7,7,7,12],[5,5,6,7,8,8,10],[5,5,7,7,7,7,11],[5,5,7,7,7,8,10],[5,5,7,7,7,9,9],[5,5,7,8,8,8,8],[5,6,6,6,6,6,14],[5,6,6,6,6,7,13],[5,6,6,6,6,8,12],[5,6,6,6,6,9,11],[5,6,6,6,6,10,10],[5,6,6,6,7,7,12],[5,6,6,6,7,9,10],[5,6,6,6,8,8,10],[5,6,6,7,7,8,10],[5,6,6,8,8,8,8],[5,6,7,7,7,7,10],[5,6,7,7,8,8,8],[5,7,7,7,7,7,9],[5,7,7,7,7,8,8]]
  | 7, 6 => [[6,6,6,6,6,6,13],[6,6,6,6,6,7,12],[6,6,6,6,6,8,11],[6,6,6,6,6,9,10],[6,6,6,6,7,7,11],[6,6,6,6,7,8,10],[6,6,6,6,7,9,9],[6,6,6,6,8,8,9],[6,6,6,7,7,7,10],[6,6,6,7,7,8,9],[6,6,6,7,8,8,8],[6,6,7,7,7,7,9],[6,6,7,7,7,8,8],[6,7,7,7,7,7,8]]
  | 7, 7 => [[7,7,7,7,7,7,7]]
  | 8, 2 => [[2,2,5,8,8,8,8,8],[2,2,7,7,7,7,7,10],[2,2,7,7,7,7,8,9],[2,2,7,7,7,8,8,8],[2,3,7,7,7,7,8,8],[2,5,5,5,5,5,10,12],[2,5,5,5,5,7,10,10],[2,5,5,5,8,8,8,8],[2,5,7,7,7,7,7,7],[2,6,6,6,6,6,6,11],[2,6,6,6,6,6,7,10]]
  | 8, 3 => [[3,6,6,6,6,6,6,10],[3,6,6,6,6,6,7,9],[3,6,6,6,6,6,8,8]]
  | 8, 4 => [[4,5,5,5,5,5,10,10],[4,5,5,7,7,7,7,7],[4,6,6,6,6,6,6,9]]
  | 8, 5 => [[5,5,5,5,5,5,5,14],[5,5,5,5,5,5,6,13],[5,5,5,5,5,5,7,12],[5,5,5,5,5,5,8,11],[5,5,5,5,5,5,9,10],[5,5,5,5,5,6,6,12],[5,5,5,5,5,6,7,11],[5,5,5,5,5,6,8,10],[5,5,5,5,5,7,7,10],[5,5,5,5,5,8,8,8],[5,5,5,5,6,6,6,11],[5,5,5,5,6,6,7,10],[5,5,5,5,7,7,7,8],[5,5,5,6,6,6,6,10],[5,5,5,6,7,7,7,7],[5,5,6,6,6,6,6,9],[5,6,6,6,6,6,6,8],[5,6,6,6,6,6,7,7]]
  | 8, 6 => [[6,6,6,6,6,6,6,7]]
  | 9, 2 => [[2,5,5,5,5,5,5,5,12],[2,5,5,5,5,5,5,7,10],[2,5,6,6,6,6,6,6,6]]
  | 9, 4 => [[4,5,5,5,5,5,5,5,10]]
  | 9, 5 => [[5,5,5,5,5,5,5,5,9],[5,5,5,5,5,5,5,6,8],[5,5,5,5,5,5,5,7,7],[5,5,5,5,5,5,6,6,7],[5,5,5,5,5,6,6,6,6]]
  | 10, 2 => [[2,5,5,5,5,5,5,5,5,7]]
  | 10, 4 => [[4,5,5,5,5,5,5,5,5,5]]
  | _, _ => []

def fourteen (c : List ℕ) : Prop := c∈fourteenLists c.length (c.headD 0)
instance (c : List ℕ) : Decidable (fourteen c) := inferInstanceAs (Decidable (c∈fourteenLists c.length (c.headD 0)))

private def rankOrders : ℕ → List (List ℕ)
  | 3 => [[0,1,2],[2,0,1]]
  | 4 => [[0,3,2,1],[2,3,0,1],[0,1,3,2],[0,3,1,2],[0,2,3,1],[1,2,0,3],[1,2,3,0],[1,0,2,3],[3,1,2,0]]
  | 5 => [[1,3,4,0,2],[2,4,0,1,3],[0,4,3,2,1],[1,4,2,0,3],[1,4,0,3,2],[4,2,3,0,1],[1,3,4,2,0],[3,4,0,1,2],[0,3,1,2,4],[3,2,0,4,1],[3,4,1,0,2],[0,4,3,1,2],[2,4,1,0,3],[0,4,1,2,3],[2,3,4,1,0],[3,2,0,1,4],[4,2,3,1,0],[4,3,1,2,0],[1,3,0,4,2],[2,3,4,0,1],[4,3,2,0,1],[2,4,1,3,0],[0,3,2,4,1],[0,4,2,1,3],[2,0,3,1,4],[2,1,3,4,0],[4,0,1,3,2],[4,1,0,2,3],[4,1,3,2,0]]
  | 6 => [[5,3,4,1,0,2],[5,2,0,3,1,4],[4,2,5,3,0,1],[5,0,4,1,2,3],[4,5,0,2,3,1],[5,2,0,1,3,4],[3,4,1,5,2,0],[4,5,2,0,1,3],[1,2,3,5,0,4],[4,5,0,2,1,3],[3,5,0,4,1,2],[4,5,2,1,3,0],[5,1,2,3,0,4],[0,5,3,2,1,4],[3,4,0,2,1,5],[5,3,1,0,2,4],[1,2,3,5,4,0],[4,3,2,1,0,5],[5,2,4,3,1,0],[4,2,3,5,1,0],[1,5,0,4,3,2],[1,2,4,5,3,0],[1,4,2,0,3,5],[4,2,1,5,0,3],[5,3,4,1,2,0],[0,5,2,3,4,1],[1,2,4,0,3,5],[2,4,5,1,3,0],[5,1,2,4,0,3],[0,2,4,1,5,3],[1,2,4,5,0,3],[1,5,3,0,2,4],[2,5,3,1,0,4],[4,5,3,1,0,2],[5,1,2,0,3,4],[5,4,0,3,2,1],[1,5,3,4,0,2],[2,1,5,0,3,4],[2,4,3,1,0,5],[3,4,2,5,0,1],[4,2,1,0,3,5],[4,5,3,1,2,0],[5,0,2,4,1,3],[5,2,1,4,3,0],[5,2,3,1,4,0],[5,2,3,4,1,0],[5,2,4,0,1,3],[5,4,1,3,2,0],[0,3,1,4,2,5],[1,2,5,3,0,4],[1,2,5,4,0,3],[1,2,5,4,3,0],[2,1,3,0,5,4],[3,0,4,5,2,1],[3,0,5,2,1,4],[3,1,4,5,0,2],[4,2,1,3,0,5],[4,2,5,3,1,0],[4,3,1,0,5,2],[4,3,2,0,1,5],[4,3,2,0,5,1],[4,5,0,3,1,2],[4,5,1,3,0,2],[4,5,2,3,0,1],[5,0,2,1,3,4],[5,0,4,2,3,1],[5,1,3,2,4,0],[5,2,0,1,4,3],[5,2,0,4,1,3],[5,2,3,0,1,4],[5,3,0,1,2,4],[5,3,1,2,0,4]]
  | 7 => [[6,5,3,4,1,0,2],[6,4,0,5,2,3,1],[2,3,6,0,4,1,5],[5,1,6,4,2,0,3],[6,2,3,4,5,0,1],[1,5,3,6,4,2,0],[6,4,5,2,1,3,0],[6,3,4,5,1,2,0],[0,6,5,4,3,2,1],[4,6,1,0,2,3,5],[6,2,3,4,0,1,5],[6,1,3,0,4,5,2],[0,5,2,3,4,1,6],[4,2,3,0,1,5,6],[2,3,5,6,4,0,1],[5,6,4,2,3,1,0],[3,6,0,4,5,2,1],[5,4,2,6,3,0,1],[0,3,4,1,6,2,5],[1,6,5,2,0,3,4],[2,3,4,5,6,0,1],[3,5,1,6,2,0,4],[4,1,5,6,2,3,0],[5,4,3,0,6,2,1],[6,4,3,2,0,1,5],[6,5,1,3,2,4,0],[6,1,4,5,2,3,0],[6,3,0,1,4,2,5],[6,5,0,2,3,1,4],[3,1,4,2,6,5,0],[6,2,3,0,4,5,1],[6,4,0,1,5,2,3],[6,4,3,0,5,1,2],[6,5,0,1,2,3,4],[0,2,5,4,1,3,6],[1,2,3,4,6,0,5],[1,2,4,5,0,3,6],[1,2,6,4,5,3,0],[2,1,3,4,0,6,5],[2,3,4,0,5,1,6],[3,1,0,4,2,5,6],[6,3,4,1,5,2,0],[6,5,0,1,3,4,2],[6,5,2,3,0,1,4],[6,5,4,0,2,1,3],[6,5,4,3,1,2,0],[1,2,3,5,4,0,6],[2,1,0,5,3,4,6],[2,3,4,5,0,6,1],[3,1,6,4,2,5,0],[4,5,2,0,6,3,1],[5,0,2,3,1,4,6],[5,2,3,0,1,4,6],[5,4,2,0,3,6,1],[5,6,4,2,1,0,3],[6,1,3,4,5,2,0],[6,2,1,5,3,0,4],[6,4,1,2,5,3,0],[6,4,5,0,2,1,3],[6,5,2,0,3,1,4],[6,5,2,3,1,0,4],[1,2,6,0,5,3,4],[1,2,6,3,5,0,4],[2,1,3,0,4,5,6],[2,1,3,4,5,0,6],[2,3,6,4,0,1,5],[3,0,4,1,6,5,2],[3,1,4,5,6,2,0],[3,1,6,0,4,5,2],[3,2,4,5,1,6,0],[3,2,4,6,0,1,5],[4,0,2,1,3,5,6],[4,0,5,1,3,6,2],[4,1,5,0,6,2,3],[4,2,6,3,0,1,5],[4,3,2,0,5,6,1],[4,5,6,3,2,0,1],[5,0,6,1,2,4,3],[5,0,6,3,1,4,2],[5,4,6,3,1,0,2],[5,6,4,1,2,0,3],[6,0,4,2,5,1,3],[6,0,5,1,2,4,3],[6,2,3,0,1,4,5],[6,2,3,0,4,1,5],[6,2,4,5,0,1,3],[6,3,4,0,1,2,5],[6,3,5,4,0,1,2],[6,3,5,4,1,2,0],[6,4,0,3,1,2,5],[6,4,0,5,2,1,3],[6,5,0,1,2,4,3],[6,5,0,4,2,1,3],[6,5,2,1,3,0,4]]
  | 8 => [[6,2,7,0,5,4,1,3],[6,7,2,0,3,5,4,1],[6,3,5,7,1,2,0,4],[7,1,4,2,5,6,3,0],[7,5,3,0,6,4,1,2],[7,2,3,4,5,0,1,6],[6,2,7,3,4,5,0,1],[2,7,5,1,6,3,4,0],[4,5,6,0,1,2,3,7],[7,4,0,5,6,2,1,3],[4,5,6,7,2,1,3,0],[3,4,5,6,7,2,0,1],[6,5,7,4,3,2,0,1],[4,3,5,0,6,7,1,2],[2,3,4,6,7,1,5,0],[2,5,0,7,4,3,6,1],[2,3,5,4,1,6,0,7],[6,1,5,7,2,4,3,0],[2,3,4,0,1,6,7,5],[2,3,4,5,6,0,1,7],[1,2,3,7,4,6,0,5],[2,3,4,0,7,5,1,6],[4,3,5,6,2,7,0,1],[7,4,6,5,3,0,1,2],[7,3,4,0,5,6,1,2],[7,6,2,0,3,4,5,1],[7,6,4,0,2,3,5,1],[2,3,0,4,5,6,1,7],[7,5,3,6,4,2,0,1],[3,4,5,6,0,1,2,7],[6,1,2,3,0,4,5,7],[6,3,4,0,1,5,7,2],[6,3,4,5,7,0,1,2],[6,4,1,5,0,2,3,7],[7,1,3,4,6,2,5,0],[7,4,5,0,6,2,3,1],[3,4,5,6,0,2,7,1],[5,6,0,7,3,4,1,2],[6,1,2,3,4,7,5,0],[7,6,3,0,4,2,5,1],[2,3,7,4,5,1,6,0],[2,3,7,4,6,0,5,1],[3,1,4,5,0,6,2,7],[4,1,5,2,7,3,6,0],[4,1,5,6,7,2,3,0],[4,5,0,1,7,3,6,2],[4,5,2,0,1,6,7,3],[5,1,6,2,3,7,4,0],[5,1,6,2,7,3,4,0],[5,2,3,4,6,7,1,0],[5,6,2,3,7,1,4,0],[6,1,2,5,7,3,4,0],[6,1,7,2,4,3,5,0],[6,4,5,7,0,1,2,3],[6,5,2,0,7,3,4,1],[6,5,3,0,4,7,1,2],[7,0,5,6,3,1,4,2],[7,2,3,4,5,1,0,6],[7,5,3,4,6,2,0,1],[7,5,6,0,1,3,2,4],[7,5,6,3,0,1,4,2],[7,6,4,2,5,3,0,1],[7,6,5,2,3,1,4,0]]
  | 9 => [[2,8,6,3,7,5,1,4,0],[8,4,7,5,6,2,1,0,3],[6,3,7,0,1,8,4,5,2],[6,7,8,2,0,3,4,5,1],[6,7,5,8,3,1,2,4,0],[7,8,1,2,6,5,0,3,4],[7,8,5,0,4,6,1,2,3],[7,4,5,0,1,6,8,2,3],[3,4,5,8,6,7,2,0,1],[7,8,5,4,6,3,0,1,2],[4,5,6,7,0,8,3,1,2],[7,6,0,1,2,4,5,8,3],[7,4,0,8,5,1,2,3,6],[8,6,7,0,3,4,5,1,2],[8,7,1,4,0,5,2,3,6],[4,5,6,7,8,3,2,0,1],[7,8,2,0,1,3,4,5,6],[8,5,2,6,0,3,4,7,1],[2,1,7,0,5,6,4,8,3],[4,5,6,7,0,3,8,1,2],[8,7,5,0,1,2,3,4,6],[6,4,7,2,5,8,3,0,1],[8,1,6,2,3,4,5,7,0],[2,3,0,4,5,6,7,1,8],[2,3,0,4,5,6,7,8,1],[2,3,4,5,0,6,8,7,1],[3,4,0,5,6,7,1,8,2],[4,3,5,6,7,8,0,1,2],[4,5,6,0,7,8,3,1,2],[4,5,6,7,0,2,3,8,1],[7,3,4,0,8,5,6,1,2],[8,2,3,6,7,4,5,0,1],[8,3,4,5,6,7,0,1,2],[8,6,1,2,3,4,5,7,0],[8,7,1,2,3,4,5,6,0]]
  | 10 => [[9,2,8,5,0,6,7,1,3,4],[7,5,2,8,3,9,6,0,4,1],[8,3,0,9,5,2,7,4,6,1],[9,3,7,5,8,6,4,0,1,2],[6,7,0,1,8,9,5,2,3,4],[9,6,0,1,2,3,7,5,8,4],[9,8,1,6,7,2,3,4,5,0],[6,5,7,0,1,2,8,4,9,3],[9,8,4,0,5,6,7,1,2,3],[1,2,3,4,5,6,7,8,0,9],[7,3,8,4,0,1,5,6,9,2],[8,4,5,0,1,2,6,3,7,9],[9,2,3,4,0,1,5,6,7,8],[0,1,2,3,4,5,9,6,7,8],[1,2,3,4,5,6,7,8,9,0],[6,7,0,8,1,2,9,3,4,5],[8,1,2,3,4,5,6,7,9,0],[9,1,2,3,4,5,6,7,0,8],[9,3,4,5,6,7,0,1,2,8]]
  | 11 => [[9,7,8,0,1,5,10,6,2,3,4],[9,6,2,10,3,0,7,8,1,4,5],[9,6,10,8,7,4,5,0,1,2,3],[9,8,6,0,1,2,7,10,3,4,5],[8,9,3,4,0,1,2,5,6,10,7],[5,6,7,8,0,9,4,10,1,2,3],[7,5,8,6,0,1,9,10,2,3,4],[2,3,4,5,6,0,1,7,8,9,10]]
  | 12 => [[10,8,0,1,2,3,4,5,9,11,6,7],[11,6,7,0,1,2,8,9,10,3,4,5],[10,7,8,0,1,2,3,11,5,9,6,4],[0,2,3,6,5,8,1,10,9,4,11,7],[11,0,1,2,9,3,4,5,6,7,8,10]]
  | 13 => [[6,5,11,0,3,4,1,7,2,12,9,10,8],[12,9,10,0,1,2,11,8,3,4,5,6,7]]
  | 14 => [[1,9,12,10,2,7,8,13,0,11,6,4,5,3],[12,13,10,0,1,2,11,3,4,5,6,7,8,9],[13,10,11,0,1,2,12,8,9,3,4,5,6,7],[11,9,12,10,0,1,13,2,3,4,5,6,7,8]]
  | 15 => [[0,2,1,10,12,9,7,4,6,5,13,11,14,8,3],[6,7,8,9,0,1,2,3,10,14,11,12,13,4,5]]
  | 16 => [[0,15,5,4,8,9,7,2,6,3,11,12,1,14,13,10],[13,14,11,15,0,1,2,3,7,8,9,10,12,4,5,6]]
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

private def remaining (e a : ℕ) := e*(49-a)/49

private def cut (cap a : ℕ) : ℕ :=
  if 49 ≤ a then 49 else min 49 ((49*(cap+1)-1)/(49-a))

private theorem cut_ok (cap a : ℕ) : remaining (cut cap a) a ≤ cap := by
  by_cases big : 49 ≤ a
  · simp [remaining,Nat.sub_eq_zero_of_le big]
  · have pos : 0<49-a := by omega
    have low : cut cap a ≤ (49*(cap+1)-1)/(49-a) := by simp [cut,big]
    have prod := (Nat.le_div_iff_mul_le pos).mp low
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<49)).mpr (by omega)

private theorem cut_bad {a cap e : ℕ} (bad : cap < remaining e a) : cut cap a < e := by
  by_contra! small
  have upper : remaining e a ≤ remaining (cut cap a) a :=
    Nat.div_le_div_right (Nat.mul_le_mul_right (49-a) small)
  exact (not_lt_of_ge (upper.trans (cut_ok cap a))) bad

private theorem bound_reverse_cons (a : ℕ) (t : List ℕ) :
    bound (a::t).reverse=remaining (bound t.reverse) a := by
  simp [bound,remaining,List.reverse_cons,List.foldl_append]

private theorem bound_one (a : ℕ) : bound [a]=49-a := by
  simp [bound]

/-- Enumerate only those sorted tails whose reverse order still exceeds cap. -/
private def sparse : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,s,cap => if s=0 ∧ cap<49 then [[]] else []
  | 1,lo,s,cap => if lo ≤ s ∧ cap<49-s then [[s]] else []
  | 2,lo,s,cap =>
    (List.range (s/2+1-lo)).filterMap (fun j=>
      let x := lo+j
      let y := s-x
      if cap < remaining (49-y) x then some [x,y] else none)
  | n+3,lo,s,cap => (List.range (s/(n+3)+1-lo)).flatMap (fun j=>
    let x := lo+j
    (sparse (n+2) x (s-x) (cut cap x)).map (x::·))

private theorem sparse_mem (c : List ℕ) (lo : ℕ) (order : c.Pairwise (·≤·))
    (parts : ∀ a∈c,lo ≤ a) (cap : ℕ) (bad : cap < bound c.reverse) :
    c∈sparse c.length lo c.sum cap := by
  induction c generalizing lo cap with
  | nil =>
    change cap<49 at bad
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
      have b : cap<49-x := by simpa [bound,remaining] using bad
      simp [sparse,lb,b]
    | cons y ys =>
      cases ys with
      | nil =>
        have b : cap < remaining (49-y) x := by simpa only [List.reverse_singleton,bound_one] using bad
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

private theorem rankOK (w : ℕ) :
    (rankOrders w).all (fun ix=>decide (ix.Perm (List.range w)))=true := by
  by_cases small : w<25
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

private def pick (c : List ℕ) : ℕ→List ℕ
  | 0 => c.reverse
  | j+1 => ordered c j

private theorem pick_perm (c : List ℕ) (k : ℕ) : (pick c k).Perm c := by
  cases k with
  | zero => exact List.reverse_perm c
  | succ k => exact ordered_perm c k

private def Good (c : List ℕ) : Prop :=
  ∃o : List ℕ, o.Perm c ∧ bound o ≤ 15 ∧
    (14 ≤ bound o → fourteen c) ∧ (15 ≤ bound o → c∈exceptional)

private def tagTest (c : List ℕ) (i : ℕ) : Bool :=
  let e := bound (pick c (i/3))
  if i%3=0 then decide (e ≤ 13) else if i%3=1 then
    decide (e ≤ 14) && decide (fourteen c)
  else decide (e ≤ 15) && decide (c∈exceptional)

private theorem exceptional_high (c : List ℕ) (h : c∈exceptional) : fourteen c := by
  have all : exceptional.all (fun t=>decide (fourteen t))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all c h)

private theorem tag_sound (c : List ℕ) (i : ℕ) (ok : tagTest c i=true) : Good c := by
  refine ⟨_,pick_perm c (i/3),?_⟩
  unfold tagTest at ok
  split at ok
  · have h := of_decide_eq_true ok
    exact ⟨by omega,by omega,by omega⟩
  · split at ok
    · obtain ⟨small,listed⟩ := Bool.and_eq_true_iff.mp ok
      have h := of_decide_eq_true small
      exact ⟨by omega,fun _=>of_decide_eq_true listed,by omega⟩
    · obtain ⟨small,listed⟩ := Bool.and_eq_true_iff.mp ok
      have high := of_decide_eq_true listed
      exact ⟨of_decide_eq_true small,fun _=>exceptional_high _ high,fun _=>high⟩

private def tagged (b : ℕ) (f : List ℕ→List ℕ) : ℕ→List (List ℕ)→Bool
  | _, [] => true
  | z, t::ts => tagTest (f t) (z%b) && tagged b f (z/b) ts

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
private theorem sw0 : ∀t∈sparse 0 2 49 13, Good (t) := by
  exact passTags 3 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw1 : ∀t∈sparse 1 2 49 13, Good (t) := by
  exact passTags 3 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw2 : ∀t∈sparse 2 2 49 13, Good (t) := by
  exact passTags 3 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw3 : ∀t∈sparse 3 2 49 13, Good (t) := by
  exact passTags 9 0x22b4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw4 : ∀t∈sparse 4 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<11 at hk
  interval_cases k
  · exact passTags 30 0x1de30c52481 (by decide +kernel)
  · exact passTags 30 0x7fe99cbc47d03cc8c115ea07894fdca9979 (by decide +kernel)
  · exact passTags 30 0xb56b (by decide +kernel)
  · exact passTags 30 0xb1ca73ab251b5e7194d5b (by decide +kernel)
  · exact passTags 30 0xdd5578af987cee728ea3e174445c13e7e51ada71381 (by decide +kernel)
  · exact passTags 30 0x384504be15affbcc53d05be4d7231f (by decide +kernel)
  · exact passTags 30 0xa9f22ef69c400c0bd4184056a1be213a633 (by decide +kernel)
  · exact passTags 30 0xe4e2e4faeb427ebb (by decide +kernel)
  · exact passTags 30 0xfdeb0f4bf1b209 (by decide +kernel)
  · exact passTags 30 0xcc92b (by decide +kernel)
  · exact passTags 30 0xa (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw5_2 : ∀t∈sparse 4 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<10 at hk
  interval_cases k
  · exact passTags 90 0x21bef5 (by decide +kernel)
  · exact passTags 90 0x17677b59303c120e0b401527270245 (by decide +kernel)
  · exact passTags 90 0x2397666f (by decide +kernel)
  · exact passTags 90 0x13963ea7145a587850a6fc03c0b0a240775a8645 (by decide +kernel)
  · exact passTags 90 0x1faf04f (by decide +kernel)
  · exact passTags 90 0x2a79f1794c173b32a37907390e3fe4fe3e209 (by decide +kernel)
  · exact passTags 90 0xe35cc2849b036f01630de69efcfc8047222e79c (by decide +kernel)
  · exact passTags 90 0x1c18df99092e66f33c0300 (by decide +kernel)
  · exact passTags 90 0x82b057e6b86df (by decide +kernel)
  · exact passTags 90 0x3ba7f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw5_3 : ∀t∈sparse 4 3 46 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<9 at hk
  interval_cases k
  · exact passTags 90 0x3bdce87810338b294819e934e310bbe9ccc67605079d1967b1ffb26168a11422845 (by decide +kernel)
  · exact passTags 90 0x809305c568092e6eb087653b2273fdabcc821e45 (by decide +kernel)
  · exact passTags 90 0x13d1b64e8d92c0e3418d88abbd1a8e4cd10f7c0b0e47d742eea9a3a476898939a8151422845 (by decide +kernel)
  · exact passTags 90 0x113a3948efbb52f265b9e6a5fc80f73c562e45 (by decide +kernel)
  · exact passTags 90 0x3ecc66fff1dc27a45a784beee7f64cd1f2424d57319d1ea560845 (by decide +kernel)
  · exact passTags 90 0x2858b157b6ba34cb04a15c370cd5e907038465 (by decide +kernel)
  · exact passTags 90 0x4f1c3e2c92e17aff6de7d09 (by decide +kernel)
  · exact passTags 90 0x7d4b488a47 (by decide +kernel)
  · exact passTags 90 0xba6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw5_4 : ∀t∈sparse 4 4 45 15, Good (4::t) := by
  apply forkSparse
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact passTags 90 0xca79b5 (by decide +kernel)
  · exact passTags 90 0x2a7a0817c4094f8a994b60cc841f1ca72e365 (by decide +kernel)
  · exact passTags 90 0x164caf963 (by decide +kernel)
  · exact passTags 90 0xa4e58f065cdb26d52150d07d567990d (by decide +kernel)
  · exact passTags 90 0x2b7d877d2c3b12c (by decide +kernel)
  · exact passTags 90 0xac074b760ded7360ee (by decide +kernel)
  · exact passTags 90 0x3193 (by decide +kernel)
  · exact passTags 90 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw5_5 : ∀t∈sparse 4 5 44 15, Good (5::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact passTags 90 0x49a6645766f5206756a801a1e42e50cd4d4b8539de920d30af22f16e106be (by decide +kernel)
  · exact passTags 90 0x28591ce25bf5c2bbefb0bdde833309250fbdea (by decide +kernel)
  · exact passTags 90 0x6fc35aa0a8ce3887faa4fd7951b68fb1fda10249a24 (by decide +kernel)
  · exact passTags 90 0x1d3b62b665dd56d2b9b49d348c7739 (by decide +kernel)
  · exact passTags 90 0x153cf5e2fdeeb23f9 (by decide +kernel)
  · exact passTags 90 0xb3fa7 (by decide +kernel)
  · exact passTags 90 0x4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw5_6 : ∀t∈sparse 4 6 43 15, Good (6::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 90 0x4bf728e49d2752b6291e969a029049ab8d7f0acb90067751119e50 (by decide +kernel)
  · exact passTags 90 0x1bf0d6ad85ff566de2d987f91b69185f61ec2c8d1e5 (by decide +kernel)
  · exact passTags 90 0x2a0bebd1ed00f047352d76159 (by decide +kernel)
  · exact passTags 90 0x2bfd57f2c11c (by decide +kernel)
  · exact passTags 90 0x1fff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw5 : ∀t∈sparse 5 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact sw5_2
  · exact sw5_3
  · exact sw5_4
  · exact sw5_5
  · exact sw5_6
  · exact passTags 90 0x7b3dc96b28febab182a982ec3aa8df1f29c438a1769403aa1ab1406074eba948baf2348a83 (by decide +kernel)
  · exact passTags 90 0x917fa85ed49ee932060592ae1619b (by decide +kernel)
  · exact passTags 90 0x7dd81c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_2_2 : ∀t∈sparse 4 2 45 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<10 at hk
  interval_cases k
  · exact passTags 219 0x4d3d75312 (by decide +kernel)
  · exact passTags 219 0x0 (by decide +kernel)
  · exact passTags 219 0x1e3040e (by decide +kernel)
  · exact passTags 219 0x94a2baaac9b2911d832e24b7a664c88f3213a7a4ce59 (by decide +kernel)
  · exact passTags 219 0x9aa5b858756 (by decide +kernel)
  · exact passTags 219 0xee9f11164f54380448b4d34969244e6235fdb7 (by decide +kernel)
  · exact passTags 219 0xcf7bf7dcd3164fb6e (by decide +kernel)
  · exact passTags 219 0x3c7ecdc6dee5034237a7ad2 (by decide +kernel)
  · exact passTags 219 0x328420 (by decide +kernel)
  · exact passTags 219 0x12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_2_3 : ∀t∈sparse 4 3 44 15, Good (2::3::t) := by
  apply forkSparse
  intro k hk
  change k<9 at hk
  interval_cases k
  · exact passTags 219 0x1e30411 (by decide +kernel)
  · exact passTags 219 0x18e12137352d10b0951944b79e15b6c3c6564ad1af17 (by decide +kernel)
  · exact passTags 219 0x98c990a493890e82279fe64e24598713d708538fbe34e8fb89298b9ff7bae3a0183f0390f (by decide +kernel)
  · exact passTags 219 0x2b0d0310932ec74fc91aec0ccd6bbd43fdd02f73f6876e (by decide +kernel)
  · exact passTags 219 0xc704ea26ccd1fb98f828a7bdb81f2cc7e31164925ca6df8cdee1 (by decide +kernel)
  · exact passTags 219 0x2b8cc5297167dbc20840cf514058a997f3ae8 (by decide +kernel)
  · exact passTags 219 0x819dd856ca44e13b1c0 (by decide +kernel)
  · exact passTags 219 0x3d79868 (by decide +kernel)
  · exact passTags 219 0x6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_2_4 : ∀t∈sparse 4 4 43 16, Good (2::4::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact passTags 219 0x9b0d0597558 (by decide +kernel)
  · exact passTags 219 0x6a6af512adc70678d6243acffe8d74cf5ed1cf015dba43 (by decide +kernel)
  · exact passTags 219 0x60d1a247e72b546b2 (by decide +kernel)
  · exact passTags 219 0x7c489131fd36f58c8854cc62e316819ef92510084591 (by decide +kernel)
  · exact passTags 219 0x50d720f1b266ba7 (by decide +kernel)
  · exact passTags 219 0x101e079fffd6ea15 (by decide +kernel)
  · exact passTags 219 0x4f1670 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_2_5 : ∀t∈sparse 4 5 42 16, Good (2::5::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 219 0x23c57fd1bfae6743dc682d33d3edcc4730adb02922a36f728f69f1006c0022ee893dcc2f82 (by decide +kernel)
  · exact passTags 219 0x31330d138505fe8c4ebdc4895fa8e726164b6aeee7bec493b0e29b18 (by decide +kernel)
  · exact passTags 219 0xd3fa85fb4112b0b47888ab454d591bae7466043eddea72 (by decide +kernel)
  · exact passTags 219 0xeeaadb0a1dbb1db9c2aaaafd (by decide +kernel)
  · exact passTags 219 0xcfe569c943b59 (by decide +kernel)
  · exact passTags 219 0x604 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_2 : ∀t∈sparse 5 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact sw6_2_2
  · exact sw6_2_3
  · exact sw6_2_4
  · exact sw6_2_5
  · exact passTags 219 0x44764b91e68d0cd5199498cb07abe2224aee43ba25af654e1e180489c72ac2d38b3ca6951cfc4a6ac54313 (by decide +kernel)
  · exact passTags 219 0x209ed6af1431fcdee7e86938360b1e428eed1c2dd8b5b51ca1841b59680fd50719 (by decide +kernel)
  · exact passTags 219 0x53fd7e060e653d120845 (by decide +kernel)
  · exact passTags 219 0x373 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_3_3 : ∀t∈sparse 4 3 43 15, Good (3::3::t) := by
  apply forkSparse
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact passTags 219 0x6384412e3248f87644b453a928bcea4829a34b29ae1e (by decide +kernel)
  · exact passTags 219 0x14810743213a1ca26a2b50ddd826cb2e46d2a7cc65c5de9c3524474973fe46d0fe36c727c848d6be4 (by decide +kernel)
  · exact passTags 219 0xafb39742359e15263ae2cac4a38e21122dffc8a60ee55bbb57e8d80f4ffc02d446c2eda50f42f384133da5ac (by decide +kernel)
  · exact passTags 219 0x42bb16b93485028949562ab11fd518c4593037a0ec770ec1a8fe73939a29f01af2 (by decide +kernel)
  · exact passTags 219 0xd531e1c20e3c222a82fcaa46d6ace2febeeaf55f492b45514af (by decide +kernel)
  · exact passTags 219 0x24f4bee5e4a51426e691c3ae3985a6c (by decide +kernel)
  · exact passTags 219 0x102b05f6a02ef90 (by decide +kernel)
  · exact passTags 219 0x13c33f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_3_4 : ∀t∈sparse 4 4 42 16, Good (3::4::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact passTags 219 0x1548976a3a7d8d470f8c9dc9143c93597aabd20160c8b0 (by decide +kernel)
  · exact passTags 219 0x3df06dc3b23707269d671280504daf65d48d7c57e64d8b5134816d7694285c77aa82fbdeb9 (by decide +kernel)
  · exact passTags 219 0x30aaf03e8ee4c046e339266d162014fbbe0e15f8eb0ed21e574dbbbb (by decide +kernel)
  · exact passTags 219 0x3fa83de2f51e78856dbe83f4cdf8f24049c86e73479153 (by decide +kernel)
  · exact passTags 219 0x16390d35c3339a5e8a8555868 (by decide +kernel)
  · exact passTags 219 0xaa7027b9dc051 (by decide +kernel)
  · exact passTags 219 0x1723 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_3_5 : ∀t∈sparse 4 5 41 16, Good (3::5::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 219 0x118a61366d6cb67ef0d30e2dc7e92fd09696358bdb10456fa17608fbd63a8694c978dc5f08564fb4c0f (by decide +kernel)
  · exact passTags 219 0x30a4dc611eca91ad0c117189f8e5459017fa1a66a5cbe7a4b60c81a1e9a090 (by decide +kernel)
  · exact passTags 219 0x21ff0e6f25b1e9eebab073f3005af4cf409aeb3b (by decide +kernel)
  · exact passTags 219 0x4ee01d1af3e557d8b44a708 (by decide +kernel)
  · exact passTags 219 0xe786f9205 (by decide +kernel)
  · exact passTags 219 0x4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_3 : ∀t∈sparse 5 3 46 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact sw6_3_3
  · exact sw6_3_4
  · exact sw6_3_5
  · exact passTags 219 0x3818731edd3f037d90b220d801481ddfb3646c775eee06af824840067eb0fe29a7a60f5c61a99ec9d703856815da72f651dd995d9a91d123bd05dc (by decide +kernel)
  · exact passTags 219 0x11c428259e53219a3192e87b78cda6bbdef8781f284e7add12b6 (by decide +kernel)
  · exact passTags 219 0x14a84ffa21aee30889 (by decide +kernel)
  · exact passTags 219 0x4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_4_5 : ∀t∈sparse 4 5 40 17, Good (4::5::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 219 0x2807d295c4dcc7309badbe63 (by decide +kernel)
  · exact passTags 219 0xba6c7eb1616798e74c55f774ffe00a56add0c34f1095a5540858 (by decide +kernel)
  · exact passTags 219 0x18bf7e5a120bb4598162d978b5c95ba5fe4a (by decide +kernel)
  · exact passTags 219 0x1058b37af88fdfd02730 (by decide +kernel)
  · exact passTags 219 0x204c9c9f (by decide +kernel)
  · exact passTags 219 0x16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_4 : ∀t∈sparse 5 4 45 15, Good (4::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 219 0x359e9648d4e2216e256dcea73f64ec77c748fd63ecfb60da10d943920732ccf60da0ded32524c16448ec84847c2953b828301f269 (by decide +kernel)
  · exact sw6_4_5
  · exact passTags 219 0x2611b43bfb44352eb5887745f78cd169023242ce5d4c5fd8a9e1b7b66b9 (by decide +kernel)
  · exact passTags 219 0x21496c4170799a6a501caa42c2801b17dfe8a7dd5e57 (by decide +kernel)
  · exact passTags 219 0x16096bf84a06 (by decide +kernel)
  · exact passTags 219 0x7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_5_5 : ∀t∈sparse 4 5 39 17, Good (5::5::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 219 0x260f6ef3659d3068b691a07d79849b9b393d57bcefd12210d75f24df089 (by decide +kernel)
  · exact passTags 219 0x11c428b365211d72a1ef643237fe6ddfaf5c9d46faab8907fe1e (by decide +kernel)
  · exact passTags 219 0x630a1cab98e52ebe2f9965d88deab9 (by decide +kernel)
  · exact passTags 219 0x173d13e6af43980 (by decide +kernel)
  · exact passTags 219 0x32b00 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6_5 : ∀t∈sparse 5 5 44 15, Good (5::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw6_5_5
  · exact passTags 219 0x140201425d202ae08baa201a3181ce3714681b0bc49f346fe7de43ffeb2bc0cdd2d6240697a609e7c54ac (by decide +kernel)
  · exact passTags 219 0x486785ea49b6b260654199f832fda685cb (by decide +kernel)
  · exact passTags 219 0x2aba7c603 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw6 : ∀t∈sparse 6 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact sw6_2
  · exact sw6_3
  · exact sw6_4
  · exact sw6_5
  · exact passTags 219 0xa846748399a8ae464224b359cbd0d71f5b5aded46641a4872d16f372b226afb051bbcca2911c878d26584203237d85bec083be2cb695d (by decide +kernel)
  · exact passTags 219 0x278321060905bf999e83688e (by decide +kernel)
  · exact passTags 219 0x2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_2_2 : ∀t∈sparse 4 2 43 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<9 at hk
  interval_cases k
  · exact passTags 285 0x42b2545 (by decide +kernel)
  · exact passTags 285 0x0 (by decide +kernel)
  · exact passTags 285 0x52a9d6538f5 (by decide +kernel)
  · exact passTags 285 0x1f042a64ade6bb51dcd8289276d7ed3b9068060dd48a698ae (by decide +kernel)
  · exact passTags 285 0xe351d23edcfa7c656 (by decide +kernel)
  · exact passTags 285 0x3fd3cd48cd21c20ca4f6805224b56fb5507fd23aa598f0 (by decide +kernel)
  · exact passTags 285 0x394b448e56224143 (by decide +kernel)
  · exact passTags 285 0x3fcef78576f12637 (by decide +kernel)
  · exact passTags 285 0x2180e2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_2_5 : ∀t∈sparse 4 5 40 17, Good (2::2::5::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 285 0x6cda5104061233ad225e29279f (by decide +kernel)
  · exact passTags 285 0x620a57085c03ae21ae82363008d54a2e93aa08f551889f2106314b (by decide +kernel)
  · exact passTags 285 0x298cada9607464099400e64825c56208244660 (by decide +kernel)
  · exact passTags 285 0x186afd835cf34845898b (by decide +kernel)
  · exact passTags 285 0x3e4b959e (by decide +kernel)
  · exact passTags 285 0x7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_2 : ∀t∈sparse 5 2 45 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact sw7_2_2_2
  · exact passTags 285 0x258212303fae11dd6550350b97f3 (by decide +kernel)
  · exact passTags 285 0x30762684bfacf492bacb1e4017b94884156507ffb67344064834aa7b15411f9a1b475ffa8810433d6c4bae43d9b3f14c82fe1e872db8e2 (by decide +kernel)
  · exact sw7_2_2_5
  · exact passTags 285 0x1b63cb551d2ea5267924f5f296245fea178eaa1d3e0c29007d83a0a85ee4eb (by decide +kernel)
  · exact passTags 285 0x4bc3527e07b1f45a777922710fd901f3fba810cbc9c5b4 (by decide +kernel)
  · exact passTags 285 0x33a0d573005c (by decide +kernel)
  · exact passTags 285 0x1e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_3_4 : ∀t∈sparse 4 4 40 17, Good (2::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact passTags 285 0x5d538d6bdc808dbf972340c5c49bb39cf2433eff766b9639c95f0a4637fa4582a3 (by decide +kernel)
  · exact passTags 285 0x571ae0c89b4d5ca6bf81dc0038 (by decide +kernel)
  · exact passTags 285 0x31052b842e01d71c5d44f1d8b218ef6f03ef4d3959adc168a2996d (by decide +kernel)
  · exact passTags 285 0x14eba87901f20b175749abde20619dbeb89d20 (by decide +kernel)
  · exact passTags 285 0x17b9a5667a1c4a3ad616 (by decide +kernel)
  · exact passTags 285 0xc6ec7a2 (by decide +kernel)
  · exact passTags 285 0x9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_3_5 : ∀t∈sparse 4 5 39 17, Good (2::3::5::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 285 0xe2f3f43c2a441ba030363e40e41f291aa1622aa7a5bb27227dd1cc2a7d1f5f (by decide +kernel)
  · exact passTags 285 0x620a56e4d5107839cf6ce907fe9a861ef62a6b37fdab1979e22ad2 (by decide +kernel)
  · exact passTags 285 0x2d2b52ddab2900a774f14358cf415856 (by decide +kernel)
  · exact passTags 285 0x1326417b6c9b8f00 (by decide +kernel)
  · exact passTags 285 0xbad32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_3 : ∀t∈sparse 5 3 44 15, Good (2::3::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 285 0xa69ce30b160fd4d4ccca7ac34e75e7a63ee43bb78ee9ecf600fc3afcaa7e494a125ace027d6bcb706e8fe4eccc4861d3f92eaf183eda3 (by decide +kernel)
  · exact sw7_2_3_4
  · exact sw7_2_3_5
  · exact passTags 285 0x9b1c556e5f20fb8071ffe2182cd2217a9d42a59354deeef8a3f4f2145e066992f39e0f1c5599241c6eca2271f (by decide +kernel)
  · exact passTags 285 0x21d6d0e05f466af7ee5d074bfb79916cca086 (by decide +kernel)
  · exact passTags 285 0xe5bc7c6bd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_4 : ∀t∈sparse 5 4 43 16, Good (2::4::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 285 0x13a295d4413cf787ff2a14c39d239fec8bdf6c5172db60a7587ddd2fc0da387a2cf3748a1508d36105a008fbe36d41e0 (by decide +kernel)
  · exact passTags 285 0xd30df7d831e33397b1032e42fc04a6e81ae59331dad62f654888e991b1e5c8c0235d52d0abdf44b68d8c2e3fca6e9b8336824350af3469551a976a10f3 (by decide +kernel)
  · exact passTags 285 0x48a5ac173fbe66586b84fb3cc5c239ceae7b447f2f0548da1aea31ab4b1cc6f9493b0bf (by decide +kernel)
  · exact passTags 285 0xbcc57b1c6d0eb5ed075b7e933d2100 (by decide +kernel)
  · exact passTags 285 0x2a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_5_5 : ∀t∈sparse 4 5 37 18, Good (2::5::5::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 285 0x1e88b8fdaf7d8e1f9278462d11a0045077654c63fa6cef06167dac1 (by decide +kernel)
  · exact passTags 285 0xb60995c612093aa7e3159db54c12032c3ea2ec4a0a (by decide +kernel)
  · exact passTags 285 0x40b5bfa8a4d33762ca5a175 (by decide +kernel)
  · exact passTags 285 0xeb12706596 (by decide +kernel)
  · exact passTags 285 0x9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2_5 : ∀t∈sparse 5 5 42 16, Good (2::5::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw7_2_5_5
  · exact passTags 285 0x26e4c1fff897c8f4052e64e2740d709bdd6efc667789f784accbe0e33266fc149ba29 (by decide +kernel)
  · exact passTags 285 0xfe75f932763fe21daf661f (by decide +kernel)
  · exact passTags 285 0xa06 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_2 : ∀t∈sparse 6 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw7_2_2
  · exact sw7_2_3
  · exact sw7_2_4
  · exact sw7_2_5
  · exact passTags 285 0x26a76266816673b502af8475e21acfbe0462de445aa939b1b519b5c162c6368924d249 (by decide +kernel)
  · exact passTags 285 0xd5563915ec459 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_3_3 : ∀t∈sparse 4 3 40 17, Good (3::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact passTags 285 0x5c333e844ebf5368ad (by decide +kernel)
  · exact passTags 285 0xbaa7b170d15311efaf801f839164402aa0ea123b552908a2101df6a4540b0c330a (by decide +kernel)
  · exact passTags 285 0x2ba5f183848acb2e3b4fe1c497 (by decide +kernel)
  · exact passTags 285 0x156a017a083fe16309fd06b3bc4e9530516a52e891c3776ad468f45 (by decide +kernel)
  · exact passTags 285 0x531958fa9c543bc8bf2c50d2d551a380cb4621 (by decide +kernel)
  · exact passTags 285 0x68db22640efaef16ff6e (by decide +kernel)
  · exact passTags 285 0x10b7eb40 (by decide +kernel)
  · exact passTags 285 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_3_4 : ∀t∈sparse 4 4 39 17, Good (3::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 285 0x152450d421b1481b31e5f2a2269c54decf70854c7777ae2d7a495518f8487b9ee6f4055b3cd771126624a1732bf (by decide +kernel)
  · exact passTags 285 0x4b4cc8b3ca14f079f4fc47bd390e13dd807c0c9e2cabe3e79c1fea55ec3201 (by decide +kernel)
  · exact passTags 285 0x31052b842e01d71c5d44f1d8b218ef6f03ef4d3959adc168a2996d (by decide +kernel)
  · exact passTags 285 0xf0e7058b2e9f717514cc82f03c31b90 (by decide +kernel)
  · exact passTags 285 0x66182c1fd386f48 (by decide +kernel)
  · exact passTags 285 0x3bb35 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_3_5 : ∀t∈sparse 4 5 38 17, Good (3::3::5::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 285 0x1cd7499ba3bf6d004c3abf6d2882dc4c0c4d54521dad18e483002a7744b2ad018b3de0e (by decide +kernel)
  · exact passTags 285 0x2386f3362d17f29b27b052d1e1b404f10adf4568c11424d8 (by decide +kernel)
  · exact passTags 285 0xc25ef77ea7bdd0d8dd06957fdfb (by decide +kernel)
  · exact passTags 285 0x77a02ddf928d9 (by decide +kernel)
  · exact passTags 285 0xd68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_3 : ∀t∈sparse 5 3 43 15, Good (3::3::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw7_3_3_3
  · exact sw7_3_3_4
  · exact sw7_3_3_5
  · exact passTags 285 0x1159f37b02cd45dd785643a3132e42cb85d8593be7e09ebd4e412a54a48e11c6feec4a63cb468e3e (by decide +kernel)
  · exact passTags 285 0x120442d0c0af10cf8416466fc7fc38 (by decide +kernel)
  · exact passTags 285 0xa39cfe (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_4_4 : ∀t∈sparse 4 4 38 18, Good (3::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 285 0x8f5bd23dee0ee283658c0050ffe641ca452eb2f4493258827c03a439102ad336d7fa076b17 (by decide +kernel)
  · exact passTags 285 0x4b1218cd1cd833041ee2f0b2b1e2774c (by decide +kernel)
  · exact passTags 285 0x19bf855a2cc2b8832af604b71e6b2a65ee1fcc86c7 (by decide +kernel)
  · exact passTags 285 0xc25ef77f25d53377bb9986801b2 (by decide +kernel)
  · exact passTags 285 0x5cfe3323d0041 (by decide +kernel)
  · exact passTags 285 0x10c2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_4_5 : ∀t∈sparse 4 5 37 18, Good (3::4::5::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 285 0xc414ae10b8075c7174ee969076a71cd35cdc3e3172e82d4eb30648 (by decide +kernel)
  · exact passTags 285 0x1ce4ab5e0c2c5bd03d328e3fa5d6af8f19e49d232bb (by decide +kernel)
  · exact passTags 285 0x27957bfe6d76357b73b850ed (by decide +kernel)
  · exact passTags 285 0x4534ca615a (by decide +kernel)
  · exact passTags 285 0xc (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_4 : ∀t∈sparse 5 4 42 16, Good (3::4::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw7_3_4_4
  · exact sw7_3_4_5
  · exact passTags 285 0x20781599139e44add9330bfb2d33b8a894957d84550ebddcccbc25fa3feaab0507107 (by decide +kernel)
  · exact passTags 285 0x2be5eb6342571779e7642c (by decide +kernel)
  · exact passTags 285 0x10c2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3_5 : ∀t∈sparse 5 5 41 16, Good (3::5::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 285 0x287f71f39d5f0bf0e00f3b2b585dda633eaedebbc620a180f742857281739eca5d111a438f3926111ef2a84775a8a63cda6742344922207c4cb824bd4268a0f625 (by decide +kernel)
  · exact passTags 285 0x2dce51cc6044edcfcf0ad6f2051767eab69fcb2fc16d05e802488ce (by decide +kernel)
  · exact passTags 285 0x71a9fb466a5fd60b9 (by decide +kernel)
  · exact passTags 285 0x27 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_3 : ∀t∈sparse 6 3 46 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw7_3_3
  · exact sw7_3_4
  · exact sw7_3_5
  · exact passTags 285 0x9d69f6aac1f0d92f9a53f4d0f8d31b8846eb4dd908d39d3b974d1ced0828 (by decide +kernel)
  · exact passTags 285 0x62a815df4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_4_4 : ∀t∈sparse 5 4 41 17, Good (4::4::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 285 0x217b252f5c84aefc27ae0ef187bb942cb0f3de4fb02f0b5e8cc736fc9a1aa99e3aa88115d19059de0a1f22cf71c6b86149497819369a9689122598476f (by decide +kernel)
  · exact passTags 285 0x60848be5aee042fa0e861975f0f66bfbc997 (by decide +kernel)
  · exact passTags 285 0x2500730a14bbe734248b7a7b7a11e3021b75125fa3497d84aa1 (by decide +kernel)
  · exact passTags 285 0x114a64623ca921aa75b (by decide +kernel)
  · exact passTags 285 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_4_5 : ∀t∈sparse 5 5 40 17, Good (4::5::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 285 0x14f395306de28455b9d447cc3ea21ae5d509e3a9da13562659ea2779c0e59564be921d5032393f6cc1 (by decide +kernel)
  · exact passTags 285 0x60329018150cf4796f0a85dfe821fe28b05b4b83b0f9a5 (by decide +kernel)
  · exact passTags 285 0x42ee25e66351 (by decide +kernel)
  · exact passTags 285 0x7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_4 : ∀t∈sparse 6 4 45 15, Good (4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw7_4_4
  · exact sw7_4_5
  · exact passTags 285 0x63aa9c8ddb99d5fe8e2f8063277eeb92c39 (by decide +kernel)
  · exact passTags 285 0x621622 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_5_5 : ∀t∈sparse 5 5 39 17, Good (5::5::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 285 0x130eef0e70253c456b6a3816d72aae484651a7cb70b3b074a4ceb1c43108e4af929e78d5b260ae553708a5a7489041 (by decide +kernel)
  · exact passTags 285 0xf296930e94d94c133b77480f628a5e4af50e (by decide +kernel)
  · exact passTags 285 0x65acc5563 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7_5 : ∀t∈sparse 6 5 44 15, Good (5::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw7_5_5
  · exact passTags 285 0x54d24a9f045a99ae8ebd3b5b34e0217d0dff (by decide +kernel)
  · exact passTags 285 0x478 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw7 : ∀t∈sparse 7 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw7_2
  · exact sw7_3
  · exact sw7_4
  · exact sw7_5
  · exact passTags 285 0xea0e1706d071cb3cc584818b1525 (by decide +kernel)
  · exact passTags 285 0x2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_2_2_2 : ∀t∈sparse 4 2 41 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<9 at hk
  interval_cases k
  · exact passTags 192 0xb91a45b243 (by decide +kernel)
  · exact passTags 192 0x0 (by decide +kernel)
  · exact passTags 192 0x4d4a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x0 (by decide +kernel)
  · exact passTags 192 0x18746e3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x8b471bda4818603b269ae2859355116c903 (by decide +kernel)
  · exact passTags 192 0x39f78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x243 (by decide +kernel)
  · exact passTags 192 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_2_2 : ∀t∈sparse 5 2 43 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact sw8_2_2_2_2
  · exact passTags 192 0x9f87445b243 (by decide +kernel)
  · exact passTags 192 0x4ee272b0cb5f22e3d36463e8f69e28359cd116c90c101571ed3c506b39a22d9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0xb36ce1b0a71a2ed669c9f55ff394f1b7af20f8c90c0fb0f0f070823180bded8b1f5b726e2d637c6b0f5b72b5794055c7b4f141cf7d3e2c90f (by decide +kernel)
  · exact passTags 192 0x16737cee0f2a3a547739a21253c8842c22d511b6c304055c7b4f141ace688b6486 (by decide +kernel)
  · exact passTags 192 0x1044954cf32b0e52955e0eaaca85b (by decide +kernel)
  · exact passTags 192 0xf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_2_3 : ∀t∈sparse 5 3 42 17, Good (2::2::3::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 192 0x0 (by decide +kernel)
  · exact passTags 192 0x55126ec4a602ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x0 (by decide +kernel)
  · exact passTags 192 0x6e142c536582325a134f141ad42226d212 (by decide +kernel)
  · exact passTags 192 0x5cc7ec963d2751864 (by decide +kernel)
  · exact passTags 192 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_2_4 : ∀t∈sparse 5 4 41 17, Good (2::2::4::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 192 0x44aa780b26bad43826aa24320d3c330ed40ef395f6c80ab8f69e28359cd12678c6d44cd00d33bd4a3f322d921b32c95f3608a0d673816c243 (by decide +kernel)
  · exact passTags 192 0x6dd6c1173ede869eb74f141acd7445b243 (by decide +kernel)
  · exact passTags 192 0x3173107dd53ce43018fd1c8040660a70868bcde688b6486 (by decide +kernel)
  · exact passTags 192 0x51d1dcfe0b38f684f (by decide +kernel)
  · exact passTags 192 0xf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_2_5 : ∀t∈sparse 5 5 40 17, Good (2::2::5::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 192 0x17c12b74379502131d704a05bc53140dfc970883c6b0f44612b1f4157f3ef59484b92deb7188 (by decide +kernel)
  · exact passTags 192 0x5822b148b4d006767392f355e82e784685cd116cb46 (by decide +kernel)
  · exact passTags 192 0x72eafeb969e (by decide +kernel)
  · exact passTags 192 0x7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_2 : ∀t∈sparse 6 2 45 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw8_2_2_2
  · exact sw8_2_2_3
  · exact sw8_2_2_4
  · exact sw8_2_2_5
  · exact passTags 192 0x11123a54219dad28d5cbd0968905526c915 (by decide +kernel)
  · exact passTags 192 0x24304 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_3_3 : ∀t∈sparse 5 3 41 17, Good (2::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 192 0x5508b53f0f505573b95bd7399bd116c9 (by decide +kernel)
  · exact passTags 192 0x226c2ecf72ff6936982e102c7b4f141ace688b6486080ab8f69e28359cd116c90c101571ed3c506b39a22d9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x612fc63b68a02ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x3194497447b7fecc5025e171e1460fc1781bcecd11516c9 (by decide +kernel)
  · exact passTags 192 0x1d153b1673445b243 (by decide +kernel)
  · exact passTags 192 0x3c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_3_4_4 : ∀t∈sparse 4 4 36 19, Good (2::3::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 192 0xb2ada9bb7fecd6c90c101571ed3c50f5c709e39218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x1d60ffe039a22d9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x45a38ded9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x39f78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x145b243 (by decide +kernel)
  · exact passTags 192 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_3_4 : ∀t∈sparse 5 4 40 17, Good (2::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw8_2_3_4_4
  · exact passTags 192 0xd400609f2d6792a046c9ab78784d101571ed3c506b39a22d9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x58403974d2ee91cc3336ba0ef253868be4cd116cb46 (by decide +kernel)
  · exact passTags 192 0x3903445b243 (by decide +kernel)
  · exact passTags 192 0xf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_3_5 : ∀t∈sparse 5 5 39 17, Good (2::3::5::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 192 0x78c0276e3b9be165abe991e2602724e7775488805f962ed3c506b39a22d9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x173684a4f368ab0402dc4bbf031116cb4f (by decide +kernel)
  · exact passTags 192 0x97f45b243 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_3 : ∀t∈sparse 6 3 44 15, Good (2::3::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw8_2_3_3
  · exact sw8_2_3_4
  · exact sw8_2_3_5
  · exact passTags 192 0x5cda2131fbedb686fc69403330216d8e1 (by decide +kernel)
  · exact passTags 192 0x102 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_4_4 : ∀t∈sparse 5 4 39 18, Good (2::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 192 0x26b9923d32e17b811c1ee6035be9fc02287032688b6486080ab8f69e28359cd116c90c101571ed3c506b39a22d9218202ae3da8582834a745b243 (by decide +kernel)
  · exact passTags 192 0x3b6fa687445b243 (by decide +kernel)
  · exact passTags 192 0x7a2a4679ef141ace688b6486 (by decide +kernel)
  · exact passTags 192 0x6c743dcdb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2_4 : ∀t∈sparse 6 4 43 16, Good (2::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw8_2_4_4
  · exact passTags 192 0x77339f210be295b375930098d5dd71ed3c5bfff93b2a94b0244ae3da78a090cfb670fde1cc35c23108a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x1d106a8c3cf141ace688b6486 (by decide +kernel)
  · exact passTags 192 0x6f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_2 : ∀t∈sparse 7 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw8_2_2
  · exact sw8_2_3
  · exact sw8_2_4
  · exact passTags 192 0x55f34adfc653dde6b4324b54042af1997fe525828e6af021063eb31678c1f0619f45795fc00a0554f1c5e11355115b9c1498db445b243 (by decide +kernel)
  · exact passTags 192 0x1715cad901d0c1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_3_3_4 : ∀t∈sparse 4 4 36 19, Good (3::3::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 192 0xb2ada9bb7fecd6c90c101571ed3c506b39a22d9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x1d60ffe039a22d9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x45a38ded9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0xade5d00d691cd116c9 (by decide +kernel)
  · exact passTags 192 0xdedb243 (by decide +kernel)
  · exact passTags 192 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_3_3 : ∀t∈sparse 5 3 40 17, Good (3::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 192 0x2cebef56e9a9123b35bb49fb77c3ea31ed3c506b80d0982f48b8cf98697a0e2b90045b24304055c7b4f141ace688b6486080ab8f5d096ce6889bd83 (by decide +kernel)
  · exact sw8_3_3_3_4
  · exact passTags 192 0x7f362eff0e1ffb625642f5b91a18c11fc5170785e0c19346fe18a02ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x84340a88e57598a6090876273d3307ab4359e1516c9 (by decide +kernel)
  · exact passTags 192 0x44860a23689 (by decide +kernel)
  · exact passTags 192 0x12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_3_4_4 : ∀t∈sparse 4 4 35 19, Good (3::3::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 192 0x3888f2b45379eff59cd116c90c101571ed3c506b39a22d9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x6f8c4b875ad3c506b39a22d9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0xa511e8202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x401b1673fad16c9 (by decide +kernel)
  · exact passTags 192 0x10e243 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_3_4 : ∀t∈sparse 5 4 39 17, Good (3::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw8_3_3_4_4
  · exact passTags 192 0x2d3d4422ddd581a25c3a7aacb695658de2dd5d3c50398fe9a348ab39a22d9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x1d0be2a488c4181a57f618c7040416cb4f (by decide +kernel)
  · exact passTags 192 0x5b9a23692 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_3 : ∀t∈sparse 6 3 43 15, Good (3::3::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw8_3_3_3
  · exact sw8_3_3_4
  · exact passTags 192 0x1ef7a4ad2c6b45370ad8dd7fde499c9553b714bc84807fa5d72dfb90890e136d5fbc4e29942038ecf02db2eb33c5a78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x1e9163f505bba5ac3f9c79ed4 (by decide +kernel)
  · exact passTags 192 0x63 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_4_4_4 : ∀t∈sparse 4 4 34 20, Good (3::4::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 192 0x1a9bd68f0547d6db07cce84506b960072b618202ae3da78a0d682745b243 (by decide +kernel)
  · exact passTags 192 0x1608bfe82b39a22d9218202ae3da78a0d673445b243 (by decide +kernel)
  · exact passTags 192 0x249630ee779f141e5f94e47b46 (by decide +kernel)
  · exact passTags 192 0x3c1d26de7d486 (by decide +kernel)
  · exact passTags 192 0xfd5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_4_4 : ∀t∈sparse 5 4 38 18, Good (3::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw8_3_4_4_4
  · exact passTags 192 0xba44b2c9b73637a992babffb2d810c29d0277a0d673445b240273445b243 (by decide +kernel)
  · exact passTags 192 0x61dc84190c43e2c31ad32a136486 (by decide +kernel)
  · exact passTags 192 0xc03e4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3_4 : ∀t∈sparse 6 4 42 16, Good (3::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw8_3_4_4
  · exact passTags 192 0x49b2111651d65028ebbe6b572422a6a4d62b8c113cbf3bdab927ab0d5d35e99ed962c6860f6a04dccb445b243 (by decide +kernel)
  · exact passTags 192 0x3d7efb6823e8327dfd5 (by decide +kernel)
  · exact passTags 192 0x9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_3 : ∀t∈sparse 7 3 46 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw8_3_3
  · exact sw8_3_4
  · exact passTags 192 0xe3b9099392461557295a6b9c0f48402bc37f84143feb488fdbc1bcd6ccb86080ab8f69e2e9ddcd116c9 (by decide +kernel)
  · exact passTags 192 0x2f39490c1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_4_4_4 : ∀t∈sparse 5 4 37 19, Good (4::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 192 0x3cf51e44ca01274df762799be29ae1cb223435ce89ab8f69e28359cd116c90c10577a22a75d9b11a22d9218202ae3da78a0d67345d590c (by decide +kernel)
  · exact passTags 192 0x1eabb934a85502b3a64edc4bbf003445b243 (by decide +kernel)
  · exact passTags 192 0x30e8dc277a6ce688b6486 (by decide +kernel)
  · exact passTags 192 0x28c5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_4_4 : ∀t∈sparse 6 4 41 17, Good (4::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw8_4_4_4
  · exact passTags 192 0xa57e9eb560234f141ad7f854688c (by decide +kernel)
  · exact passTags 192 0x92082688b6486 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8_4 : ∀t∈sparse 7 4 45 15, Good (4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw8_4_4
  · exact passTags 192 0x1843c8d57bb6e855f89aa78f7e951820350894ea6ddfe33b7eb8f03011d (by decide +kernel)
  · exact passTags 192 0x129901 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw8 : ∀t∈sparse 8 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw8_2
  · exact sw8_3
  · exact sw8_4
  · exact passTags 192 0x6f22f1a7cfd571527b508e9b4cdc76bd76af355b6733516c90c1 (by decide +kernel)
  · exact passTags 192 0x1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2_2_2 : ∀t∈sparse 5 2 41 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact passTags 108 0x67cd740f0a862ab3f39c7b0a0519e3373793394325a0983aeefb7f0a18a655caa034b4a9d5fc467810ca515885fb37 (by decide +kernel)
  · exact passTags 108 0x664c791700c69ebe30fc7868293a (by decide +kernel)
  · exact passTags 108 0x11c0f1cb1ad896ecd36f9d9e7e263853cfff70964dbbf3b0fa0122459b7dd909834142f48459b66958dc8991f1a515885fb37 (by decide +kernel)
  · exact passTags 108 0x2b5af0a64c4479efef40718613e717 (by decide +kernel)
  · exact passTags 108 0x9c51a202f62bddfe31cb1c170d840c444fc553fb37 (by decide +kernel)
  · exact passTags 108 0x573a34a753af85a (by decide +kernel)
  · exact passTags 108 0x15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2_2_3 : ∀t∈sparse 5 3 40 18, Good (2::2::2::3::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 108 0x0 (by decide +kernel)
  · exact passTags 108 0x1b8df553f77b37e647f283b84892321b689351f (by decide +kernel)
  · exact passTags 108 0x0 (by decide +kernel)
  · exact passTags 108 0x340cb (by decide +kernel)
  · exact passTags 108 0x0 (by decide +kernel)
  · exact passTags 108 0x1b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2_2_4 : ∀t∈sparse 5 4 39 18, Good (2::2::2::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 108 0x12b29c9996ed69d8327e5611ad1eeb14ac30da31809464788a81a46bad57ee5e33b304c50ea98029b8354e03eb17b6a8a4f85fb37 (by decide +kernel)
  · exact passTags 108 0x587f596d2bbbb (by decide +kernel)
  · exact passTags 108 0x320cca0148d91edbf41c17 (by decide +kernel)
  · exact passTags 108 0xe270e881 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2_2 : ∀t∈sparse 6 2 43 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw9_2_2_2_2
  · exact sw9_2_2_2_3
  · exact sw9_2_2_2_4
  · exact passTags 108 0xdd4fcbeb9513e7d7fd79fef12eec3964755d8d12a93ffdb4f3d755451e59860e5d4bdc3c0aa94f49be77 (by decide +kernel)
  · exact passTags 108 0xaf9bcb89b6267fe0b1f19f (by decide +kernel)
  · exact passTags 108 0x3c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2_3 : ∀t∈sparse 6 3 42 17, Good (2::2::3::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 108 0x0 (by decide +kernel)
  · exact passTags 108 0x1e57703d87503c64aa5a82d02ab325d14d07bb7b002bb8fb38cc3b37 (by decide +kernel)
  · exact passTags 108 0x89f7 (by decide +kernel)
  · exact passTags 108 0x53a98e8e0e3d2431f (by decide +kernel)
  · exact passTags 108 0x18 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2_4_4 : ∀t∈sparse 5 4 37 19, Good (2::2::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 108 0x12b3abf84e114c2cb5b28e34a12879987108a8b8d8c3a8eda8833542f14e22f05bc0ec430ec5350d0c4ec0b530fe2a0f1f (by decide +kernel)
  · exact passTags 108 0x1b502bcf38bf371462b054f330a91497 (by decide +kernel)
  · exact passTags 108 0x2375be329c1c4c4db7 (by decide +kernel)
  · exact passTags 108 0x3d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2_4 : ∀t∈sparse 6 4 41 17, Good (2::2::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw9_2_2_4_4
  · exact passTags 108 0x358d04260194e352af98e671d (by decide +kernel)
  · exact passTags 108 0xd1c557a319f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_2 : ∀t∈sparse 7 2 45 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw9_2_2_2
  · exact sw9_2_2_3
  · exact sw9_2_2_4
  · exact passTags 108 0x5e74f39e47f9f18025ea4ce9d745491d77a54bdbdf4836f5047d (by decide +kernel)
  · exact passTags 108 0xbc5c2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_3_3_4 : ∀t∈sparse 5 4 37 19, Good (2::3::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 108 0x62d61ead7166b1be40ae675ed8bc5bdd6bc7c0a388aefc02ea1de6062f9fe10e56ed42ca0b5d4ef40991f1a515885fb37 (by decide +kernel)
  · exact passTags 108 0x121f35bc4f710b18f7a972d49e89fb37 (by decide +kernel)
  · exact passTags 108 0x23705580a2e799ce37 (by decide +kernel)
  · exact passTags 108 0x28e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_3_3 : ∀t∈sparse 6 3 41 17, Good (2::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 108 0x329e52429bf73658fbc7fb3fc6ebb7e92f1e54b307bb1a515885fb37 (by decide +kernel)
  · exact sw9_2_3_3_4
  · exact passTags 108 0x11ce243629d6b6f51f6885fb37 (by decide +kernel)
  · exact passTags 108 0x15d9e3cba807 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_3_4_4 : ∀t∈sparse 5 4 36 19, Good (2::3::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 108 0x3217a963b9d6e1221d535d6de08faa00ffe7dabef53893d5072386cab44f9542ad2a134335a98c1cb5d4ef40991f1a515885fb37 (by decide +kernel)
  · exact passTags 108 0x256e8d7259c33fd041f9305969a2626066c12b085fb37 (by decide +kernel)
  · exact passTags 108 0xc71e52c1c8ed37 (by decide +kernel)
  · exact passTags 108 0x21 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_3_4 : ∀t∈sparse 6 4 40 17, Good (2::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw9_2_3_4_4
  · exact passTags 108 0x36f6e383f610f651e0f9f23896081745d9645f815b37 (by decide +kernel)
  · exact passTags 108 0x7a51be27 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_3 : ∀t∈sparse 7 3 44 15, Good (2::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw9_2_3_3
  · exact sw9_2_3_4
  · exact passTags 108 0x1bb6144348722acaeafb15e782e59b423ff287f67057 (by decide +kernel)
  · exact passTags 108 0x657 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_4_4 : ∀t∈sparse 6 4 39 18, Good (2::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 108 0xf2eb1ebd378733eb158e53b7097eec2d34cbaf694686dfed755c3e84801bd37cf972a39a79382b7db28064b420adefe3b04da06918fe7 (by decide +kernel)
  · exact passTags 108 0x6a5100792b10d5227f (by decide +kernel)
  · exact passTags 108 0x19de8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2_4 : ∀t∈sparse 7 4 43 16, Good (2::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw9_2_4_4
  · exact passTags 108 0xf5c8a1e28de9d3d9e6f176ca64fa32cdc (by decide +kernel)
  · exact passTags 108 0xc (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_2 : ∀t∈sparse 8 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw9_2_2
  · exact sw9_2_3
  · exact sw9_2_4
  · exact passTags 108 0x186442f46afa0af3ae6e39ed9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_3_3_3 : ∀t∈sparse 5 3 37 19, Good (3::3::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact passTags 108 0x60e2f5383a84db8ed5889fbca39ed18fab24c2b (by decide +kernel)
  · exact passTags 108 0x1ea903af93a73352a33ae984a2d309db208e3885db40f3ea8add5a8cd65db20850484355019da23607e248151408353f87 (by decide +kernel)
  · exact passTags 108 0x87cb81eee63b0e529b2cd180e27de037 (by decide +kernel)
  · exact passTags 108 0x1cd5491ee67c4248007 (by decide +kernel)
  · exact passTags 108 0x7aa (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_3_3_4 : ∀t∈sparse 5 4 36 19, Good (3::3::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 108 0x63b895f9a146014716ea84623dfa300c20c689eff02f5b0fd6d8080e8509bc603b7189688180b107f64ebdd952bb0ea5c3c3ab37 (by decide +kernel)
  · exact passTags 108 0x4ad353d837512ce7ec66f3ed30171cec27517dcead237 (by decide +kernel)
  · exact passTags 108 0x18e3ca45fa3f66b (by decide +kernel)
  · exact passTags 108 0x6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_3_3 : ∀t∈sparse 6 3 40 17, Good (3::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw9_3_3_3_3
  · exact sw9_3_3_3_4
  · exact passTags 108 0xb15d4f600aac1e9858b6558b0ee321fd6a7e621cabe (by decide +kernel)
  · exact passTags 108 0x31c910fa (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_3_4_4 : ∀t∈sparse 5 4 35 19, Good (3::3::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 108 0xc30767c55eaa7b72aa101869cfe5e82f55b4e703c2f7bb7611dde2f653f5f23d3187de8fbcf12a79c5ba20af37 (by decide +kernel)
  · exact passTags 108 0x93a302283b720a2ad44e01e70f9023859b5ae7 (by decide +kernel)
  · exact passTags 108 0x14b8f669ab (by decide +kernel)
  · exact passTags 108 0x6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_3_4 : ∀t∈sparse 6 4 39 17, Good (3::3::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw9_3_3_4_4
  · exact passTags 108 0x990dfaf851cabd9609bc8839850e31ac3258f2 (by decide +kernel)
  · exact passTags 108 0x5e602 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_3 : ∀t∈sparse 7 3 43 15, Good (3::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw9_3_3_3
  · exact sw9_3_3_4
  · exact passTags 108 0x7ae450f507f625fd44d63a52d3886a26e (by decide +kernel)
  · exact passTags 108 0x48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_4_4_4 : ∀t∈sparse 5 4 34 20, Good (3::4::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 108 0x21534aaf03df650da2d9dd6c69e9904e528b0c5a15b833dd92065a8bd49a6a00f7e9aef26e (by decide +kernel)
  · exact passTags 108 0x2b62e97ef29e8337051e1113778696 (by decide +kernel)
  · exact passTags 108 0x344366ca (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_4_4 : ∀t∈sparse 6 4 38 18, Good (3::4::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw9_3_4_4_4
  · exact passTags 108 0xecf49204ff812b14ef762ae818602c (by decide +kernel)
  · exact passTags 108 0x51c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3_4 : ∀t∈sparse 7 4 42 16, Good (3::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw9_3_4_4
  · exact passTags 108 0xa9828e7caa55e7720036ccb (by decide +kernel)
  · exact passTags 108 0x4b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_3 : ∀t∈sparse 8 3 46 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw9_3_3
  · exact sw9_3_4
  · exact passTags 108 0x3b4a4f0c65b81bbf66e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9_4 : ∀t∈sparse 8 4 45 15, Good (4::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact passTags 108 0xf0b71445383da99e232e1545915516f132b0bb6370408099480d2047b399613edec2452261dfc4e833fc161406f10206d51d28168b5db (by decide +kernel)
  · exact passTags 108 0xaa520b725 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw9 : ∀t∈sparse 9 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw9_2
  · exact sw9_3
  · exact sw9_4
  · exact passTags 108 0x2083b36d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2_2_2_2_2 : ∀t∈sparse 4 2 37 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<8 at hk
  interval_cases k
  · exact passTags 60 0x168033e645a9c44dc27 (by decide +kernel)
  · exact passTags 60 0x2ae7 (by decide +kernel)
  · exact passTags 60 0x39497e7343b7033f69bfae444dc27 (by decide +kernel)
  · exact passTags 60 0x25b5127 (by decide +kernel)
  · exact passTags 60 0x1161995149a5eb26489097d27 (by decide +kernel)
  · exact passTags 60 0x6000c04f5375f7527 (by decide +kernel)
  · exact passTags 60 0x25b5127 (by decide +kernel)
  · exact passTags 60 0x9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2_2_2_2 : ∀t∈sparse 5 2 39 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw10_2_2_2_2_2_2
  · exact passTags 60 0x3a6aaf7203d4517bdb38eed0b98287040e (by decide +kernel)
  · exact passTags 60 0x79e1ad87c905f63ec40b54320226e74ed7563a85bf554dc3973fde45b62a89dfa6f34604fccf0d000fb2d2ac64e (by decide +kernel)
  · exact passTags 60 0xf8b22421567 (by decide +kernel)
  · exact passTags 60 0x16de9b7e41a7be7ea54 (by decide +kernel)
  · exact passTags 60 0x25c2417 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2_2_2_4 : ∀t∈sparse 5 4 37 19, Good (2::2::2::2::4::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 60 0x52c7fa468156404a083fe9a078e389b3625f1e1b069ca11ef80d63fe510c2869dd70c1609f30f8e5f7527 (by decide +kernel)
  · exact passTags 60 0xf49fc25d778aa67e45f3e437527 (by decide +kernel)
  · exact passTags 60 0x34e85e953887ad1b (by decide +kernel)
  · exact passTags 60 0x22e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2_2_2 : ∀t∈sparse 6 2 41 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw10_2_2_2_2_2
  · exact passTags 60 0x12912771de44e841fcf869a48d776b863ef4cc69571513c35 (by decide +kernel)
  · exact sw10_2_2_2_2_4
  · exact passTags 60 0x3b5adaff6d1e4226de5ebe (by decide +kernel)
  · exact passTags 60 0x105d0fbdfda (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2_2_3 : ∀t∈sparse 6 3 40 18, Good (2::2::2::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 60 0xaae5 (by decide +kernel)
  · exact passTags 60 0x173573935dab3e1d95f1fdabf8a689e9649c34115b1e5f7527 (by decide +kernel)
  · exact passTags 60 0x0 (by decide +kernel)
  · exact passTags 60 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2_2_4 : ∀t∈sparse 6 4 39 18, Good (2::2::2::4::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 60 0x253f3926bb0ac1dddba9e67d548e3459e8c9f3b1f032e3c761b25dcc02471e079fec6405a419e36a9f74115b1e5f7527 (by decide +kernel)
  · exact passTags 60 0x1a709ead38771567 (by decide +kernel)
  · exact passTags 60 0x8448 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2_2 : ∀t∈sparse 7 2 43 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw10_2_2_2_2
  · exact sw10_2_2_2_3
  · exact sw10_2_2_2_4
  · exact passTags 60 0x2a5e8f2dba5cb4397804b786873127 (by decide +kernel)
  · exact passTags 60 0x24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2_3 : ∀t∈sparse 7 3 42 17, Good (2::2::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 60 0x25b5127 (by decide +kernel)
  · exact passTags 60 0xb4dd8bad6af57d108f84d3db2ab9d4bdd30d49c34115b1e5f7527 (by decide +kernel)
  · exact passTags 60 0x0 (by decide +kernel)
  · exact passTags 60 0x6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_2 : ∀t∈sparse 8 2 45 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw10_2_2_2
  · exact sw10_2_2_3
  · exact passTags 60 0x1950ee3e0d432f917ca04152b8ac90acf4325879a79bb023e0df7bd5ad27fcde6a70d0456c797dd49c34115b1e733c61 (by decide +kernel)
  · exact passTags 60 0x45fbe57cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_3_3 : ∀t∈sparse 7 3 41 17, Good (2::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 60 0x3b16f42b4522a90f05c23eb4fdd23034223f21557dd49c34115b2c8454e7 (by decide +kernel)
  · exact passTags 60 0x7ea8ff329dcba12636ed50e9b7346821984b42f9c0b628e7ed5875201dd4e9270d0456c797dd49c34115b1e5f7527 (by decide +kernel)
  · exact passTags 60 0x66f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2_3 : ∀t∈sparse 8 3 44 15, Good (2::3::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw10_2_3_3
  · exact passTags 60 0xd5656090d13ca8fc079960c9fab6c75a966a556b426013162ff2e38e8f729de924d0456c797dd49c34115b1e5f7527 (by decide +kernel)
  · exact passTags 60 0x96cc3e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_2 : ∀t∈sparse 9 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw10_2_2
  · exact sw10_2_3
  · exact passTags 60 0xfc33c5c96abf37c1762738d53d8bdb877ef214115b1e5f7527 (by decide +kernel)
  · exact passTags 60 0xbf5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_3_3_3_3 : ∀t∈sparse 6 3 37 19, Good (3::3::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 60 0x17e78193afe4b384202ccbc22720e50540e2ed822ab122ac166ce40 (by decide +kernel)
  · exact passTags 60 0x84398dfcbf6947e7b79baf169b2bbdf42e48d7e521d912bd56c797dd49c34115b1e5f7527 (by decide +kernel)
  · exact passTags 60 0x6000c04f5375f7527 (by decide +kernel)
  · exact passTags 60 0x15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_3_3_3 : ∀t∈sparse 7 3 40 17, Good (3::3::3::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw10_3_3_3_3
  · exact passTags 60 0xa30a5868b3bb510a5155b54b2c0d1abbf98fbb84761d89f4656b9b192695ffb86e0a49c34115b1e5f7527 (by decide +kernel)
  · exact passTags 60 0x4f1b41de9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_3_3 : ∀t∈sparse 8 3 43 15, Good (3::3::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw10_3_3_3
  · exact passTags 60 0x6a5e0103ed5fd68a54109b601780e92862e70f9bc4e23bee09b87dd49c34115b1e5f7527 (by decide +kernel)
  · exact passTags 60 0xab9c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10_3 : ∀t∈sparse 9 3 46 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw10_3_3
  · exact passTags 60 0x1fc5d1aef8637e6c73ca19dce4cfa599005f32f11e5a735b5cc36d209be (by decide +kernel)
  · exact passTags 60 0x36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw10 : ∀t∈sparse 10 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw10_2
  · exact sw10_3
  · exact passTags 60 0xc5a86df2e1875492ec33ece76d7d4915638c68ce (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2_2_2_2_2_2_2 : ∀t∈sparse 4 2 35 20, Good (2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact passTags 27 0xfcdfa6a52f40989ae7c88a8 (by decide +kernel)
  · exact passTags 27 0x19435b (by decide +kernel)
  · exact passTags 27 0x2d018e18c638ef2911e0a126bc (by decide +kernel)
  · exact passTags 27 0x127ab0faffa874c527 (by decide +kernel)
  · exact passTags 27 0x1f2f0aa78f6c450cb20 (by decide +kernel)
  · exact passTags 27 0x79665c690 (by decide +kernel)
  · exact passTags 27 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2_2_2_2_2_2 : ∀t∈sparse 5 2 37 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw11_2_2_2_2_2_2_2
  · exact passTags 27 0x4bf29fc9ce8013954e2b0ff15d7 (by decide +kernel)
  · exact passTags 27 0x196bff46751993adfa5d47b644320b3de7560edc61f6411f7ebf43e1aa4a0933276c4 (by decide +kernel)
  · exact passTags 27 0x12628cd26b2a6c213cb2284 (by decide +kernel)
  · exact passTags 27 0x247609331da8f (by decide +kernel)
  · exact passTags 27 0xa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2_2_2_2_2 : ∀t∈sparse 6 2 39 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw11_2_2_2_2_2_2
  · exact passTags 27 0x16fea1b241b8b284e873bbfc5d0c1148843e18e32 (by decide +kernel)
  · exact passTags 27 0x3dea2ac293dcfc6010b0f7ae079c43a0e7aa0da2a5d21f8a5c2dcccde0956d01685226a2b5dc8 (by decide +kernel)
  · exact passTags 27 0x2c6872e1a662b (by decide +kernel)
  · exact passTags 27 0x8df (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2_2_2_2 : ∀t∈sparse 7 2 41 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw11_2_2_2_2_2
  · exact passTags 27 0xecc67f580b8bd0c36ffe6aa15514db09edb68aa0fb501f42 (by decide +kernel)
  · exact passTags 27 0x15be0a197404ece17263d2e3fd5843624236d7b2aff66b304eecda9648d20faf7e6b3bbaac2 (by decide +kernel)
  · exact passTags 27 0x1e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2_2_2 : ∀t∈sparse 8 2 43 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw11_2_2_2_2
  · exact passTags 27 0xfcdfa6a52f40989ae7c9187 (by decide +kernel)
  · exact passTags 27 0x14e66e0a0881a866e3f9cb055d8cb6c8034d4 (by decide +kernel)
  · exact passTags 27 0x2b5f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2_2 : ∀t∈sparse 9 2 45 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw11_2_2_2
  · exact passTags 27 0x247609331da8f (by decide +kernel)
  · exact passTags 27 0x2bfbb7b3b780fe0004163e1a99edb775 (by decide +kernel)
  · exact passTags 27 0x18 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_2 : ∀t∈sparse 10 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw11_2_2
  · exact passTags 27 0x8e1ab0445bfa33772c12714df57b09b0bda22c3324f390ec94b408489a6621375756ade (by decide +kernel)
  · exact passTags 27 0x24d052e1c4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_3_3 : ∀t∈sparse 9 3 43 15, Good (3::3::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact passTags 27 0x3f9dd1b2c53dd2998cce8610e3a7219b015a5d0923f5af07281e18c3c3c4582f22522edf7b0 (by decide +kernel)
  · exact passTags 27 0x3611e259be9011780d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11_3 : ∀t∈sparse 10 3 46 14, Good (3::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw11_3_3
  · exact passTags 27 0x6aaf27af67f3b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw11 : ∀t∈sparse 11 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw11_2
  · exact sw11_3
  · exact passTags 27 0x8fe1af4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2_2_2_2_2_2_2 : ∀t∈sparse 4 2 33 21, Good (2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact passTags 18 0x43e806e84b52107b3bde052d2d2d (by decide +kernel)
  · exact passTags 18 0x1085cd82ce6aad2d (by decide +kernel)
  · exact passTags 18 0x3c5c77eaed9e4789fc5392d2d2d (by decide +kernel)
  · exact passTags 18 0x1a77538056c3c0052d2d (by decide +kernel)
  · exact passTags 18 0x6708aad (by decide +kernel)
  · exact passTags 18 0x5168d (by decide +kernel)
  · exact passTags 18 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2_2_2_2_2_2 : ∀t∈sparse 5 2 35 20, Good (2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact sw12_2_2_2_2_2_2_2_2
  · exact passTags 18 0x2fb15b96db5a4b7cd402d2d2d (by decide +kernel)
  · exact passTags 18 0x11716734a25e37a50e93312c047780aad2d2d2d2d (by decide +kernel)
  · exact passTags 18 0x1a77538056c3c0052d2d (by decide +kernel)
  · exact passTags 18 0x5b95ed (by decide +kernel)
  · exact passTags 18 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2_2_2_2_2 : ∀t∈sparse 6 2 37 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw12_2_2_2_2_2_2_2
  · exact passTags 18 0xdc83842df1b0933672b9bca490f68d2d2d2d2d (by decide +kernel)
  · exact passTags 18 0x3fb92c1666f9ef4c042e908f6a4ab2d328dc4a392d2d2d2d2d2d (by decide +kernel)
  · exact passTags 18 0x1690693a6b530 (by decide +kernel)
  · exact passTags 18 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2_2_2_2 : ∀t∈sparse 7 2 39 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw12_2_2_2_2_2_2
  · exact passTags 18 0x21128b3569430887621ed (by decide +kernel)
  · exact passTags 18 0xac1fb0eca4605f7165a2af776d2d2d (by decide +kernel)
  · exact passTags 18 0xab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2_2_2 : ∀t∈sparse 8 2 41 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw12_2_2_2_2_2
  · exact passTags 18 0x281d2c7e50cb (by decide +kernel)
  · exact passTags 18 0xc7f24afee757d8a82e61e69d2d2d (by decide +kernel)
  · exact passTags 18 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2_2 : ∀t∈sparse 9 2 43 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw12_2_2_2_2
  · exact passTags 18 0xde (by decide +kernel)
  · exact passTags 18 0x154f5ee1d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2_2 : ∀t∈sparse 10 2 45 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw12_2_2_2
  · exact passTags 18 0x39 (by decide +kernel)
  · exact passTags 18 0x670d307 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12_2 : ∀t∈sparse 11 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw12_2_2
  · exact passTags 18 0xeb077a6db86f2d (by decide +kernel)
  · exact passTags 18 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw12 : ∀t∈sparse 12 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw12_2
  · exact passTags 18 0x1dc64f7e8bf733572ad6f (by decide +kernel)
  · exact passTags 18 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2_2_2_2_2_2_2 : ∀t∈sparse 4 2 31 22, Good (2::2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 9 0x1ce48dca5fa6216fb2fba9d35 (by decide +kernel)
  · exact passTags 9 0x1404ea653fa1292aea (by decide +kernel)
  · exact passTags 9 0x18a8cac554 (by decide +kernel)
  · exact passTags 9 0x277fdf4cb5770 (by decide +kernel)
  · exact passTags 9 0xf650b8 (by decide +kernel)
  · exact passTags 9 0x111 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2_2_2_2_2_2 : ∀t∈sparse 5 2 33 21, Good (2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw13_2_2_2_2_2_2_2_2_2
  · exact passTags 9 0xa0b754b5b40c19fd5397e0a78e (by decide +kernel)
  · exact passTags 9 0x10408fc1d5cd72ced4ad8f86e0 (by decide +kernel)
  · exact passTags 9 0x4638a96bed45 (by decide +kernel)
  · exact passTags 9 0x207 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2_2_2_2_2 : ∀t∈sparse 6 2 35 20, Good (2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw13_2_2_2_2_2_2_2_2
  · exact passTags 9 0x23dfe30ddc5d27a2d5b0c3 (by decide +kernel)
  · exact passTags 9 0x1545390b939b3bbd990 (by decide +kernel)
  · exact passTags 9 0x30a7a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2_2_2_2 : ∀t∈sparse 7 2 37 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw13_2_2_2_2_2_2_2
  · exact passTags 9 0x7cd68286fb2 (by decide +kernel)
  · exact passTags 9 0x3901ff7a5231ee3b356b (by decide +kernel)
  · exact passTags 9 0x1e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2_2_2 : ∀t∈sparse 8 2 39 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw13_2_2_2_2_2_2
  · exact passTags 9 0x1e (by decide +kernel)
  · exact passTags 9 0xf650b8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2_2 : ∀t∈sparse 9 2 41 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw13_2_2_2_2_2
  · exact passTags 9 0x1e (by decide +kernel)
  · exact passTags 9 0x1b5e4d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2_2 : ∀t∈sparse 10 2 43 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw13_2_2_2_2
  · exact passTags 9 0x0 (by decide +kernel)
  · exact passTags 9 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2_2 : ∀t∈sparse 11 2 45 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw13_2_2_2
  · exact passTags 9 0x0 (by decide +kernel)
  · exact passTags 9 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13_2 : ∀t∈sparse 12 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw13_2_2
  · exact passTags 9 0x39 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw13 : ∀t∈sparse 13 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw13_2
  · exact passTags 9 0x1b5e50 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2_2_2_2_2_2_2 : ∀t∈sparse 4 2 29 23, Good (2::2::2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact passTags 15 0x194957397720 (by decide +kernel)
  · exact passTags 15 0x99aa7b5782b271ba606f619893 (by decide +kernel)
  · exact passTags 15 0x179b786ea63713 (by decide +kernel)
  · exact passTags 15 0x1af6fa8ed1f0 (by decide +kernel)
  · exact passTags 15 0x2a330 (by decide +kernel)
  · exact passTags 15 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2_2_2_2_2_2 : ∀t∈sparse 5 2 31 22, Good (2::2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact sw14_2_2_2_2_2_2_2_2_2_2
  · exact passTags 15 0x36b76ab6a4cc3c0a735812b2e8b55cf87c76ed6c79 (by decide +kernel)
  · exact passTags 15 0x17b4c1c5dfae6 (by decide +kernel)
  · exact passTags 15 0x1f12012ec (by decide +kernel)
  · exact passTags 15 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2_2_2_2_2 : ∀t∈sparse 6 2 33 21, Good (2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw14_2_2_2_2_2_2_2_2_2
  · exact passTags 15 0x6236d6eea7f56d534b75a8d1e94c4cf3d (by decide +kernel)
  · exact passTags 15 0xd4302e7ccef7acfe9af37 (by decide +kernel)
  · exact passTags 15 0x2d3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2_2_2_2 : ∀t∈sparse 7 2 35 20, Good (2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw14_2_2_2_2_2_2_2_2
  · exact passTags 15 0x205bf9c57c (by decide +kernel)
  · exact passTags 15 0x22eaa73 (by decide +kernel)
  · exact passTags 15 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2_2_2 : ∀t∈sparse 8 2 37 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw14_2_2_2_2_2_2_2
  · exact passTags 15 0x2d3 (by decide +kernel)
  · exact passTags 15 0x22eaa76 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2_2 : ∀t∈sparse 9 2 39 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw14_2_2_2_2_2_2
  · exact passTags 15 0x0 (by decide +kernel)
  · exact passTags 15 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2_2 : ∀t∈sparse 10 2 41 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw14_2_2_2_2_2
  · exact passTags 15 0x0 (by decide +kernel)
  · exact passTags 15 0x6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2_2 : ∀t∈sparse 11 2 43 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw14_2_2_2_2
  · exact passTags 15 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2_2 : ∀t∈sparse 12 2 45 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw14_2_2_2
  · exact passTags 15 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14_2 : ∀t∈sparse 13 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw14_2_2
  · exact passTags 15 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw14 : ∀t∈sparse 14 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw14_2
  · exact passTags 15 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2_2_2_2_2_2_2 : ∀t∈sparse 5 2 29 23, Good (2::2::2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact passTags 9 0x20111fb4ce3c16014e0c6 (by decide +kernel)
  · exact passTags 9 0xbe355d51f8072e02dbaba65e795226a1d6525 (by decide +kernel)
  · exact passTags 9 0x1637ed9b2612f3 (by decide +kernel)
  · exact passTags 9 0x567f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2_2_2_2_2_2 : ∀t∈sparse 6 2 31 22, Good (2::2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact sw15_2_2_2_2_2_2_2_2_2_2
  · exact passTags 9 0x21da5f6be6b4c7206238bccc3077af002db5076e (by decide +kernel)
  · exact passTags 9 0x30a7a (by decide +kernel)
  · exact passTags 9 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2_2_2_2_2 : ∀t∈sparse 7 2 33 21, Good (2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw15_2_2_2_2_2_2_2_2_2
  · exact passTags 9 0x1a086a456c8866b66d8b42b6fbc7c (by decide +kernel)
  · exact passTags 9 0x1b5e4d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2_2_2_2 : ∀t∈sparse 8 2 35 20, Good (2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw15_2_2_2_2_2_2_2_2
  · exact passTags 9 0xddef20eff7 (by decide +kernel)
  · exact passTags 9 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2_2_2 : ∀t∈sparse 9 2 37 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw15_2_2_2_2_2_2_2
  · exact passTags 9 0x567f (by decide +kernel)
  · exact passTags 9 0x6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2_2 : ∀t∈sparse 10 2 39 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2_2_2_2_2_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2_2 : ∀t∈sparse 11 2 41 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2_2_2_2_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2_2 : ∀t∈sparse 12 2 43 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2_2_2_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2_2 : ∀t∈sparse 13 2 45 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2_2_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15_2 : ∀t∈sparse 14 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw15 : ∀t∈sparse 15 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw15_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2_2_2_2_2_2_2 : ∀t∈sparse 6 2 29 23, Good (2::2::2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact passTags 9 0x2e47d95ef9d60beefba23db714f1 (by decide +kernel)
  · exact passTags 9 0xea4bbc70d0cb9c69d9e5586eda05f (by decide +kernel)
  · exact passTags 9 0x1b5e4d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2_2_2_2_2_2 : ∀t∈sparse 7 2 31 22, Good (2::2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw16_2_2_2_2_2_2_2_2_2_2
  · exact passTags 9 0x335d6dd98d991eff7714bc22 (by decide +kernel)
  · exact passTags 9 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2_2_2_2_2 : ∀t∈sparse 8 2 33 21, Good (2::2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact sw16_2_2_2_2_2_2_2_2_2
  · exact passTags 9 0x707b22e170bff01 (by decide +kernel)
  · exact passTags 9 0x3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2_2_2_2 : ∀t∈sparse 9 2 35 20, Good (2::2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2_2_2_2_2_2
  · exact passTags 9 0x204 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2_2_2 : ∀t∈sparse 10 2 37 19, Good (2::2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2_2_2_2_2
  · exact passTags 9 0x6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2_2 : ∀t∈sparse 11 2 39 18, Good (2::2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2_2_2_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2_2 : ∀t∈sparse 12 2 41 17, Good (2::2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2_2_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2_2 : ∀t∈sparse 13 2 43 16, Good (2::2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2_2 : ∀t∈sparse 14 2 45 15, Good (2::2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16_2 : ∀t∈sparse 15 2 47 14, Good (2::t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw16 : ∀t∈sparse 16 2 49 13, Good (t) := by
  apply forkSparse
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact sw16_2
  · exact passTags 9 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw17 : ∀t∈sparse 17 2 49 13, Good (t) := by
  exact passTags 6 0x103bde73886804bd75e97a099999999999999 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw18 : ∀t∈sparse 18 2 49 13, Good (t) := by
  exact passTags 6 0x4dd90999 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw19 : ∀t∈sparse 19 2 49 13, Good (t) := by
  exact passTags 6 0x15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw20 : ∀t∈sparse 20 2 49 13, Good (t) := by
  exact passTags 3 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw21 : ∀t∈sparse 21 2 49 13, Good (t) := by
  exact passTags 3 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw22 : ∀t∈sparse 22 2 49 13, Good (t) := by
  exact passTags 3 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw23 : ∀t∈sparse 23 2 49 13, Good (t) := by
  exact passTags 3 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem sw24 : ∀t∈sparse 24 2 49 13, Good (t) := by
  exact passTags 3 0x0 (by decide +kernel)

private theorem audited (w : ℕ) (small : w ≤ 24) : ∀t∈sparse w 2 49 13, Good t := by
  interval_cases w
  · exact sw0
  · exact sw1
  · exact sw2
  · exact sw3
  · exact sw4
  · exact sw5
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

theorem choose (l : List ℕ) (sum : l.sum=49) (parts : ∀x∈l,2 ≤ x) :
    ∃o c : List ℕ,o.Perm l ∧ c.Perm l ∧ bound o ≤ 15 ∧
      (14 ≤ bound o → fourteen c) ∧ (15 ≤ bound o → c∈exceptional) := by
  let c := l.mergeSort (fun x y=>decide (x ≤ y))
  have perm : c.Perm l := List.mergeSort_perm _ _
  have sort : c.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) l
  have two (x : ℕ) (hx : x∈c) : 2 ≤ x := parts x (perm.mem_iff.mp hx)
  have total : c.sum=49 := perm.sum_eq.trans sum
  have size := under c 2 two
  by_cases simple : bound c.reverse ≤ 13
  · exact ⟨c.reverse,c,(List.reverse_perm _).trans perm,perm,by omega,by omega,by omega⟩
  · have mem : c∈sparse c.length 2 49 13 := total ▸ sparse_mem c 2 sort two 13 (by omega)
    obtain ⟨o,op,lim,hi,ex⟩ := audited c.length (by omega) c mem
    exact ⟨o,c,op.trans perm,perm,lim,hi,ex⟩

end ToroidalSide49Counts


namespace ToroidalSide49Ceiling
open Finset ToroidalSmallColumns ToroidalSide49Counts
abbrev K := Fin 49

def holes (A : K → Finset K) (v : K → K) : ℕ :=
  (univ.filter (fun y => (row A univ v y).card=0)).card

/-- Choose a vertical rotation leaving at most fifteen vacancies. The sorted
column partition belongs to the corresponding list at fourteen or fifteen. -/
theorem arrange (A : K → Finset K) (mass : (∑ i,(A i).card)=49)
    (paired : ∀i,(A i).Nonempty → 2≤(A i).card) :
    let C := univ.filter (fun i=>(A i).Nonempty)
    ∃ v : K→K, ∃ c : List ℕ, c.Perm (C.toList.map (fun i=>(A i).card)) ∧
      holes A v ≤ 15 ∧ (14 ≤ holes A v → fourteen c) ∧ (15 ≤ holes A v → c∈exceptional) := by
  classical
  let C := univ.filter (fun i=>(A i).Nonempty)
  obtain ⟨sum,two⟩ := ToroidalProfilePacking.columns A mass paired
  obtain ⟨o,c,op,cp,limit,at14,at15⟩ := choose (C.toList.map (fun i=>(A i).card)) sum two
  obtain ⟨v,low⟩ := ToroidalSide35Empty.of_support_order A C o
    (fun i hi=>mem_filter.mpr ⟨mem_univ _,hi⟩) op
  change holes A v ≤ bound o at low
  exact ⟨v,c,cp,low.trans limit,fun h=>at14 (h.trans low),fun h=>at15 (h.trans low)⟩

end ToroidalSide49Ceiling

namespace ToroidalSide49Counts

/-- Every order needing fourteen vacancies forces the column sizes onto the
table of 782 sorted partitions. -/
theorem all_orders_listed (c : List ℕ) (mass : c.sum=49) (two : ∀a∈c, 2 ≤ a)
    (hard : ∀o : List ℕ, o.Perm c → 14 ≤ bound o) :
    ∃ q : List ℕ, q.Perm c ∧ fourteen q := by
  obtain ⟨o,q,op,qp,_,at14,_⟩ := choose c mass two
  exact ⟨q,qp,at14 (hard o op)⟩

end ToroidalSide49Counts

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  classical
  intro A mass paired
  obtain ⟨v,c,order,cap,_,at15⟩ := ToroidalSide49Ceiling.arrange A mass paired
  exact ⟨⟨v,cap⟩,fun every=>⟨c,at15 (every v),order⟩⟩

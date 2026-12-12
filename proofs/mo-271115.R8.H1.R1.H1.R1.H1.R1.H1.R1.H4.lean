import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! The ordered vacancy bound always gives fifteen; only 403 paired column
partitions can require fourteen, and only four of them can require fifteen.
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

def ceiling (c : List ℕ) : ℕ := if c∈exceptional then 15 else if fourteen c then 14 else 13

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

private def succeeds (c : List ℕ) : Bool :=
  decide (bound c.reverse ≤ 13) || (let cap := ceiling c
    decide (bound c.reverse ≤ cap) || (rankOrders c.length).any (fun ix =>
      let o := ix.map (fun i=>c.getD i 0)
      decide (bound o ≤ cap) && decide (o.Perm c)))

/-- Check sorted completions of a reversed prefix, keeping only parts at least `low`. -/
private def audit : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, total, acc => decide (total≠0) || succeeds acc.reverse
  | fuel+1, low, total, acc => (decide (total≠0) || succeeds acc.reverse) &&
      (List.range (total+1-low)).all fun k =>
        audit fuel (low+k) (total-(low+k)) ((low+k)::acc)

private theorem split_positive {f low total : ℕ} {acc : List ℕ} (positive : 0 < total)
    (children : ∀ c, low ≤ c → c ≤ total → audit f c (total-c) (c::acc)=true) :
    audit (f+1) low total acc=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simp [ne_of_gt positive],List.all_eq_true.mpr ?_⟩
  intro k hk
  have hi := List.mem_range.mp hk
  exact children (low+k) (by omega) (by omega)

/- Each direct calculation checks at most 130 full partitions. -/
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222222222222 : audit 34 2 20 [2,2,2,2,2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222222222 : audit 35 2 22 [2,2,2,2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222222222222
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222222222 : audit 36 2 24 [2,2,2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222222222222
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222222222 : audit 37 2 26 [2,2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222222222
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222222 : audit 38 2 28 [2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222222222
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222223 : audit 38 3 27 [3,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222222 : audit 39 2 30 [2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222222222
  · exact prefix_2222222223
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222233 : audit 38 3 26 [3,3,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222223 : audit 39 3 29 [3,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222222233
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222222 : audit 40 2 32 [2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222222
  · exact prefix_222222223
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222233 : audit 39 3 28 [3,3,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222223 : audit 40 3 31 [3,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222233
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222224 : audit 40 4 30 [4,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222 : audit 41 2 34 [2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222222
  · exact prefix_22222223
  · exact prefix_22222224
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222333 : audit 39 3 27 [3,3,3,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222233 : audit 40 3 30 [3,3,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222333
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222223 : audit 41 3 33 [3,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222233
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222224 : audit 41 4 32 [4,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222 : audit 42 2 36 [2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222222
  · exact prefix_2222223
  · exact prefix_2222224
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222223333 : audit 39 3 26 [3,3,3,3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222333 : audit 40 3 29 [3,3,3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222223333
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222233 : audit 41 3 32 [3,3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222333
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222234 : audit 41 4 31 [4,3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222223 : audit 42 3 35 [3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222233
  · exact prefix_2222234
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222244 : audit 41 4 30 [4,4,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222224 : audit 42 4 34 [4,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222244
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222 : audit 43 2 38 [2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222
  · exact prefix_222223
  · exact prefix_222224
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22223333 : audit 40 3 28 [3,3,3,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222333 : audit 41 3 31 [3,3,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22223333
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222334 : audit 41 4 30 [4,3,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222233 : audit 42 3 34 [3,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222333
  · exact prefix_2222334
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222234 : audit 42 4 33 [4,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22223 : audit 43 3 37 [3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222233
  · exact prefix_222234
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222244 : audit 42 4 32 [4,4,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22224 : audit 43 4 36 [4,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222244
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22225 : audit 43 5 35 [5,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222 : audit 44 2 40 [2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222
  · exact prefix_22223
  · exact prefix_22224
  · exact prefix_22225
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22233333 : audit 40 3 27 [3,3,3,3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2223333 : audit 41 3 30 [3,3,3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22233333
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222333 : audit 42 3 33 [3,3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2223333
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222334 : audit 42 4 32 [4,3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22233 : audit 43 3 36 [3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222333
  · exact prefix_222334
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222344 : audit 42 4 31 [4,4,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22234 : audit 43 4 35 [4,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222344
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2223 : audit 44 3 39 [3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22233
  · exact prefix_22234
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222444 : audit 42 4 30 [4,4,4,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22244 : audit 43 4 34 [4,4,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222444
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2224 : audit 44 4 38 [4,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22244
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2225 : audit 44 5 37 [5,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_222 : audit 45 2 42 [2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222
  · exact prefix_2223
  · exact prefix_2224
  · exact prefix_2225
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22333333 : audit 40 3 26 [3,3,3,3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2233333 : audit 41 3 29 [3,3,3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22333333
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_223333 : audit 42 3 32 [3,3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2233333
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_223334 : audit 42 4 31 [4,3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22333 : audit 43 3 35 [3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_223333
  · exact prefix_223334
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_223344 : audit 42 4 30 [4,4,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22334 : audit 43 4 34 [4,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_223344
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2233 : audit 44 3 38 [3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22333
  · exact prefix_22334
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22344 : audit 43 4 33 [4,4,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2234 : audit 44 4 37 [4,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22344
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2235 : audit 44 5 36 [5,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_223 : audit 45 3 41 [3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2233
  · exact prefix_2234
  · exact prefix_2235
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22444 : audit 43 4 32 [4,4,4,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2244 : audit 44 4 36 [4,4,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22444
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2245 : audit 44 5 35 [5,4,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_224 : audit 45 4 40 [4,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2244
  · exact prefix_2245
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_225 : audit 45 5 39 [5,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_22 : audit 46 2 44 [2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222
  · exact prefix_223
  · exact prefix_224
  · exact prefix_225
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2333333 : audit 41 3 28 [3,3,3,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_233333 : audit 42 3 31 [3,3,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2333333
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_233334 : audit 42 4 30 [4,3,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_23333 : audit 43 3 34 [3,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_233333
  · exact prefix_233334
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_23334 : audit 43 4 33 [4,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2333 : audit 44 3 37 [3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_23333
  · exact prefix_23334
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_23344 : audit 43 4 32 [4,4,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2334 : audit 44 4 36 [4,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_23344
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2335 : audit 44 5 35 [5,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_233 : audit 45 3 40 [3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2333
  · exact prefix_2334
  · exact prefix_2335
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_23444 : audit 43 4 31 [4,4,4,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2344 : audit 44 4 35 [4,4,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_23444
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_234 : audit 45 4 39 [4,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2344
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_235 : audit 45 5 38 [5,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_23 : audit 46 3 43 [3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_233
  · exact prefix_234
  · exact prefix_235
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_24444 : audit 43 4 30 [4,4,4,4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2444 : audit 44 4 34 [4,4,4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_24444
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_244 : audit 45 4 38 [4,4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2444
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_245 : audit 45 5 37 [5,4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_24 : audit 46 4 42 [4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_244
  · exact prefix_245
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_255 : audit 45 5 36 [5,5,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_25 : audit 46 5 41 [5,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_255
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_26 : audit 46 6 40 [6,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_2 : audit 47 2 46 [2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22
  · exact prefix_23
  · exact prefix_24
  · exact prefix_25
  · exact prefix_26
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_3333333 : audit 41 3 27 [3,3,3,3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_333333 : audit 42 3 30 [3,3,3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_3333333
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_33333 : audit 43 3 33 [3,3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_333333
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_33334 : audit 43 4 32 [4,3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_3333 : audit 44 3 36 [3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_33333
  · exact prefix_33334
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_33344 : audit 43 4 31 [4,4,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_3334 : audit 44 4 35 [4,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_33344
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_333 : audit 45 3 39 [3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_3333
  · exact prefix_3334
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_33444 : audit 43 4 30 [4,4,4,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_3344 : audit 44 4 34 [4,4,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_33444
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_334 : audit 45 4 38 [4,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_3344
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_335 : audit 45 5 37 [5,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_33 : audit 46 3 42 [3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_333
  · exact prefix_334
  · exact prefix_335
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_3444 : audit 44 4 33 [4,4,4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_344 : audit 45 4 37 [4,4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_3444
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_345 : audit 45 5 36 [5,4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_34 : audit 46 4 41 [4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_344
  · exact prefix_345
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_355 : audit 45 5 35 [5,5,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_35 : audit 46 5 40 [5,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_355
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_36 : audit 46 6 39 [6,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_3 : audit 47 3 45 [3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_33
  · exact prefix_34
  · exact prefix_35
  · exact prefix_36
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_4444 : audit 44 4 32 [4,4,4,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_444 : audit 45 4 36 [4,4,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_4444
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_445 : audit 45 5 35 [5,4,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_44 : audit 46 4 40 [4,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_444
  · exact prefix_445
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_45 : audit 46 5 39 [5,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_4 : audit 47 4 44 [4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_44
  · exact prefix_45
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_55 : audit 46 5 38 [5,5]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_5 : audit 47 5 43 [5]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_55
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem prefix_6 : audit 47 6 42 [6]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem branch (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ 48) : audit 47 s (48-s) [s]=true := by
  interval_cases s
  · exact prefix_2
  · exact prefix_3
  · exact prefix_4
  · exact prefix_5
  · exact prefix_6
  all_goals decide +kernel

private theorem audited : audit 48 2 48 [] = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨rfl,List.all_eq_true.mpr ?_⟩
  intro k hk
  have lim := List.mem_range.mp hk
  exact branch (2+k) (by omega) (by omega)

private theorem audit_complete (l acc : List ℕ) (fuel low : ℕ) (len : l.length ≤ fuel)
    (pos : 0 < low) (parts : ∀ x∈l, low ≤ x) (sorted : l.Pairwise (·≤·))
    (ok : audit fuel low l.sum acc = true) : succeeds (acc.reverse++l) = true := by
  induction l generalizing acc fuel low with
  | nil =>
    cases fuel with
    | zero => simpa [audit] using ok
    | succ f => simpa using (Bool.and_eq_true_iff.mp ok).1
  | cons a l ih =>
    cases fuel with
    | zero => simp at len
    | succ f =>
      have ha : low ≤ a := parts a (by simp)
      have steps := (Bool.and_eq_true_iff.mp ok).2
      have reach : a-low∈List.range (a+l.sum+1-low) := List.mem_range.mpr (by omega)
      have next := List.all_eq_true.mp steps (a-low) reach
      change audit f (low+(a-low)) (a+l.sum-(low+(a-low))) ((low+(a-low))::acc)=true at next
      rw [show low+(a-low)=a by omega,Nat.add_sub_cancel_left] at next
      have hs := List.pairwise_cons.mp sorted
      have result := ih (a::acc) f a (by simpa using len) (by omega) hs.1 hs.2 next
      simpa [List.reverse_cons,List.append_assoc] using result

/-- Choose an order and its sorted column partition. Fourteen and fifteen
vacancies can occur only in the indicated lists. -/
theorem choose (l : List ℕ) (sum : l.sum=48) (parts : ∀ x∈l,2 ≤ x) :
    ∃ o c : List ℕ, o.Perm l ∧ c.Perm l ∧ bound o ≤ 15 ∧
      (14 ≤ bound o → fourteen c) ∧ (15 ≤ bound o → c∈exceptional) := by
  let sorted := l.mergeSort (fun a b => decide (a ≤ b))
  have perm : sorted.Perm l := List.mergeSort_perm _ _
  have ss : sorted.sum=48 := perm.sum_eq.trans sum
  have ps (x : ℕ) (hx : x∈sorted) : 2 ≤ x := parts x (perm.mem_iff.mp hx)
  have len : sorted.length ≤ 48 := (List.length_le_sum_of_one_le sorted
    (fun x hx => (by omega : 1 ≤ 2).trans (ps x hx))).trans_eq ss
  have order : sorted.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) l
  have check := audit_complete sorted [] 48 2 len (by decide) ps order (by simpa [ss] using audited)
  change succeeds sorted=true at check
  have base : 13 ≤ ceiling sorted := by
    unfold ceiling
    split <;> (first | decide | split <;> decide)
  have plant : ∃o, o.Perm sorted ∧ bound o ≤ ceiling sorted := by
    rcases Bool.or_eq_true_iff.mp check with quick|test
    · exact ⟨_,List.reverse_perm _,(of_decide_eq_true quick).trans base⟩
    rcases Bool.or_eq_true_iff.mp test with quick|remaining
    · exact ⟨_,List.reverse_perm _,of_decide_eq_true quick⟩
    obtain ⟨ix,_,ok⟩ := List.any_eq_true.mp remaining
    obtain ⟨cap,perm⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨_,of_decide_eq_true perm,of_decide_eq_true cap⟩
  obtain ⟨o,op,lim⟩ := plant
  refine ⟨o,sorted,op.trans perm,perm,?_⟩
  unfold ceiling at lim
  split at lim
  next hx =>
    have all : exceptional.all (fun c=>decide (fourteen c))=true := by decide
    exact ⟨lim,fun _=>of_decide_eq_true (List.all_eq_true.mp all _ hx),fun _=>hx⟩
  next hx =>
    split at lim
    next hy => exact ⟨by omega,fun _=>hy,by omega⟩
    next hy => exact ⟨by omega,by omega,by omega⟩

end ToroidalSide48Counts

namespace ToroidalSide48Ceiling
open Finset ToroidalSmallColumns ToroidalSide48Counts
abbrev K := Fin 48

def holes (A : K → Finset K) (v : K → K) : ℕ :=
  (univ.filter (fun y => (row A univ v y).card=0)).card

/-- Choose a vertical rotation leaving at most fifteen vacancies. The sorted
column partition belongs to the corresponding list at fourteen or fifteen. -/
theorem arrange (A : K → Finset K) (mass : (∑ i,(A i).card)=48)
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

end ToroidalSide48Ceiling

namespace ToroidalSide48Counts

private theorem listed_width {w a : ℕ} (c : List ℕ) (mem : c∈fourteenLists w a) :
    3 ≤ w ∧ w ≤ 12 := by
  by_cases low : w<3
  · interval_cases w <;> simp [fourteenLists] at mem
  by_cases high : 12 < w
  · obtain ⟨k,rfl⟩ : ∃ k, w=k+13 := ⟨w-13,by omega⟩
    simp [fourteenLists] at mem
  omega

/-- Any paired column partition for which every order gives at least fourteen
vacancies occurs, after sorting, in the explicit list of 403 partitions. -/
theorem all_orders_listed (s : List ℕ) (mass : s.sum=48) (paired : ∀a∈s,2 ≤ a)
    (hard : ∀o : List ℕ, o.Perm s → 14 ≤ bound o) :
    ∃c : List ℕ, c.Perm s ∧ fourteen c ∧ 3 ≤ c.length ∧ c.length ≤ 12 := by
  obtain ⟨o,c,op,cp,_,at14,_⟩ := choose s mass paired
  have table := at14 (hard o op)
  obtain ⟨lo,hi⟩ := listed_width c table
  exact ⟨c,cp,table,lo,hi⟩

end ToroidalSide48Counts

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  classical
  intro A mass paired
  let C := Finset.univ.filter (fun i => (A i).Nonempty)
  let sizes := C.toList.map (fun i => (A i).card)
  obtain ⟨v,c,order,cap,at14,at15⟩ := ToroidalSide48Ceiling.arrange A mass paired
  refine ⟨?_,⟨v,cap⟩,?_⟩
  · by_cases few : ∃u, ToroidalSide48Ceiling.holes A u ≤ 13
    · exact Or.inl few
    · right
      have ordered (o : List ℕ) (op : o.Perm sizes) : 14 ≤ ToroidalSide48Counts.bound o := by
        obtain ⟨u,ub⟩ := ToroidalSide35Empty.of_support_order A C o
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) op
        change ToroidalSide48Ceiling.holes A u ≤ ToroidalSide48Counts.bound o at ub
        have nle : ¬ToroidalSide48Ceiling.holes A u ≤ 13 := fun h => few ⟨u,h⟩
        omega
      obtain ⟨sum,two⟩ := ToroidalProfilePacking.columns A mass paired
      obtain ⟨l,perm,_,lo,hi⟩ := ToroidalSide48Counts.all_orders_listed sizes sum two ordered
      exact ⟨perm.length_eq ▸ lo,perm.length_eq ▸ hi,ordered⟩
  · intro every
    exact ⟨c,at15 (every v),order⟩


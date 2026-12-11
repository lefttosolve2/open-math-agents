import AxisRowOuts
open Finset Classical
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n→ℤ} (R : OrderedAxisRow D w)

theorem source_val : R.source.val=0 := by have hh := R.lowest (0 : Fin (R.r+2)); simpa using hh

theorem sink_val : R.sink.val=R.r+1 := by
  have hh := R.highest (Fin.last (R.r+1)); change R.r+1≤R.sink.val at hh
  have hh' := R.sink.isLt; omega

theorem fullRows_get (i : Fin (R.r+2)) : R.fullRows[i.val]?.getD []=((R.outs i).image Fin.val).sort := by
  rw [fullRows,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn,Option.getD_some]

theorem fullRows_length : R.fullRows.length=R.r+2 := by simp [fullRows]

theorem row_mem {i : Fin (R.r+2)} {j : ℕ} :
    j∈R.fullRows[i.val]?.getD [] ↔ ∃ e,R.tail e=i ∧ (R.head e).val=j := by
  rw [R.fullRows_get,Finset.mem_sort]
  simp [outs]

theorem row_card (i : Fin (R.r+2)) :
    (R.fullRows[i.val]?.getD []).length=(Finset.univ.filter (fun e=>R.tail e=i)).card := by
  rw [R.fullRows_get,Finset.length_sort,Finset.card_image_of_injective _ Fin.val_injective,R.outs_card]

theorem row_strict (i : Fin (R.r+2)) : (R.fullRows[i.val]?.getD []).Pairwise (· < ·) := by
  rw [R.fullRows_get]; exact (Finset.sortedLT_sort ((R.outs i).image Fin.val)).pairwise

theorem row_dest_count (i j : Fin (R.r+2)) :
    (R.fullRows[i.val]?.getD []).count j.val=(if R.Arrow i j then 1 else 0) := by
  classical
  by_cases h : R.Arrow i j
  · rw [if_pos h]
    apply List.count_eq_one_of_mem
    · rw [R.fullRows_get]; exact Finset.sort_nodup ..
    · exact R.row_mem.mpr (by simpa [Arrow,Fin.ext_iff] using h)
  · rw [if_neg h,List.count_eq_zero]
    intro hm
    exact h (by simpa [Arrow,Fin.ext_iff] using (R.row_mem.mp hm))

theorem row_dest_sum (j : Fin (R.r+2)) :
    ∑ i : Fin (R.r+2),(R.fullRows[i.val]?.getD []).count j.val=(univ.filter fun e=>R.head e=j).card := by
  classical
  have part (i : Fin (R.r+2)) : (if R.Arrow i j then 1 else 0)=(univ.filter (fun e=>R.tail e=i ∧ R.head e=j)).card := by
    by_cases hh : R.Arrow i j
    · obtain ⟨e,et,eh⟩ := hh
      have eq : (univ.filter (fun e=>R.tail e=i ∧ R.head e=j))={e} := by
        ext x; simp only [mem_filter,mem_univ,true_and,mem_singleton]
        constructor
        · rintro ⟨tx,hx⟩; exact R.simple (Prod.ext (tx.trans et.symm) (hx.trans eh.symm))
        · rintro rfl; exact ⟨et,eh⟩
      simp [eq,show R.Arrow i j from ⟨e,et,eh⟩]
    · have eq : (univ.filter (fun e=>R.tail e=i ∧ R.head e=j))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e h; exact hh ⟨e,(mem_filter.mp h).2⟩
      simp [eq,hh]
  simp_rw [R.row_dest_count,part,Finset.card_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro e _
  by_cases h : R.head e=j <;> simp [h]

theorem row_all_tails : ∑ i : Fin (R.r+2),(R.fullRows[i.val]?.getD []).length=n := by
  simp_rw [R.row_card,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

end TriLower.OrderedAxisRow

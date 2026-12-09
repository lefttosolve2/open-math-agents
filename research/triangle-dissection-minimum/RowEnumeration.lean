import RowAdmissible
import AxisRowDegrees
import RowEnumerationFacts
open Classical
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n→ℤ} (R : OrderedAxisRow D w)

private theorem countP_sum {α : Type*} (p : α→Bool) (l : List α) :
    l.countP p=(l.map (fun a=>if p a then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hh : p a <;> simp [hh,ih,Nat.add_comm]

private theorem ofFn_getD {α : Type*} (a : α) (f : Fin n→α) (i : Fin n) :
    (List.ofFn f)[i.val]?.getD a=f i := by
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [Option.getD_some,List.getElem_ofFn]

theorem admits_rows (pos : 0<D) : ∃ inside : List (List ℕ),
    R.fullRows = inferredSource R.r inside :: (inside ++ [[]]) ∧ AdmittedRows n R.r inside := by
  classical
  let row (i : Fin (R.r+2)) := R.fullRows[i.val]?.getD []
  let interiorIndex (i : Fin R.r) : Fin (R.r+2) := i.castSucc.succ
  let inside := List.ofFn (fun i => row (interiorIndex i))
  let first := row 0
  have sr : R.fullRows=List.ofFn row := by
    rw [fullRows]
    apply congrArg List.ofFn
    funext i
    exact (R.fullRows_get i).symm
  have sinkempty : row (Fin.last (R.r+1))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    obtain ⟨e,he,_⟩ := R.row_mem.mp hj
    exact R.sinkOut e (he.trans R.sink_last.symm)
  have decomp : R.fullRows=first :: (inside ++ [[]]) := by
    calc
      R.fullRows = (row 0)::List.ofFn (fun j => row j.succ) := sr.trans List.ofFn_succ
      _ = _ := by
        rw [List.ofFn_succ']
        change _ :: (inside.concat (row (Fin.last R.r).succ))=_
        rw [show (Fin.last R.r).succ=Fin.last (R.r+1) from rfl,sinkempty]
        simp [first,List.concat_eq_append]
  have g (i : Fin R.r) : inside[i.val]?.getD []=row (interiorIndex i) := ofFn_getD [] _ i
  have deg (i : Fin R.r) : rowInCount (first::inside) (i.val+1)=(row (interiorIndex i)).length := by
    let j := interiorIndex i
    have js : j≠R.source := by rw [R.source_zero]; apply Fin.ne_of_val_ne; change i.val+1≠0; omega
    have jt : j≠R.sink := by rw [R.sink_last]; apply Fin.ne_of_val_ne; change i.val+1≠R.r+1; omega
    have ct (u : Fin (R.r+2)) : (if (row u).contains j.val then 1 else 0)=(row u).count j.val := by
      by_cases hh : j.val∈row u
      · rw [if_pos (by simpa using hh),List.count_eq_one_of_mem _ hh]
        exact (R.row_strict u).nodup
      · simp [hh,List.count_eq_zero.mpr hh]
    have eq : rowInCount R.fullRows j.val=(Finset.univ.filter fun e=>R.head e=j).card := by
      rw [rowInCount,countP_sum,sr,List.map_ofFn,List.sum_ofFn]
      change (∑ u,if (row u).contains j.val then 1 else 0)=_
      simp_rw [ct]
      exact R.row_dest_sum j
    rw [decomp] at eq
    have de := R.degree j
    rw [if_neg js,if_neg jt] at de
    have eq' : rowInCount (first::inside) j.val=(Finset.univ.filter fun e=>R.head e=j).card := by
      simpa [rowInCount,List.countP_cons,List.countP_append] using eq
    change rowInCount (first::inside) j.val=(R.fullRows[j.val]?.getD []).length
    rw [eq',R.row_card]; omega
  have get_mem (i : Fin (R.r+2)) (j : ℕ) (ji : j∈row i) : j<R.r+2 := by
    obtain ⟨e,_,rfl⟩ := R.row_mem.mp ji
    exact (R.head e).isLt
  have firstval (j : ℕ) (mem : j∈first) : 0<j ∧ j≤R.r := by
    obtain ⟨e,et,eh⟩ := R.row_mem.mp mem
    have hj := (R.head e).isLt
    have non : j≠0 := by
      intro eq; exact R.loopless e (et.trans (Fin.ext (by simpa [eq] using eh.symm)))
    have ns : j≠R.r+1 := by
      intro eq
      have he : R.head e=R.sink := by rw [R.sink_last]; exact Fin.ext (eh.trans eq)
      have zz := (R.sink_from_top pos 0).1 ((R.mem_outs _ _).2 ⟨e,et,he⟩)
      have rr := R.two_interior pos; simp at zz; omega
    omega
  have fst_eq : first=inferredSource R.r inside := by
    apply (R.row_strict 0).eq_of_mem_iff
    · apply List.Pairwise.filter
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun h => by omega)
    · intro j
      simp only [inferredSource,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
      constructor
      · intro hm
        obtain ⟨jp,jr⟩ := firstval j hm
        let v : Fin R.r := ⟨j-1,by omega⟩
        have vi : v.val+1=j := by change j-1+1=j; omega
        refine ⟨⟨v.val,v.isLt,vi⟩,?_⟩
        have H := deg v
        rw [vi] at H
        have eq : rowInCount (first::inside) j=rowInCount inside j+1 := by
          exact List.countP_cons_of_pos (List.contains_iff_mem.mpr hm)
        rw [eq] at H
        change rowInCount inside j < (inside[v.val]?.getD []).length
        rw [g]; omega
      · rintro ⟨⟨v,hv,rfl⟩,lt⟩
        let u : Fin R.r := ⟨v,hv⟩
        have H := deg u
        by_contra hm
        change v+1∉first at hm
        have H' : rowInCount (first::inside) (v+1)=(row (interiorIndex u)).length := H
        have eq : rowInCount (first::inside) (v+1)=rowInCount inside (v+1) :=
          List.countP_cons_of_neg (fun he => hm (List.contains_iff_mem.mp he))
        rw [eq] at H'
        simp only [Nat.add_sub_cancel] at lt
        change rowInCount inside (v+1)<(inside[u.val]?.getD []).length at lt
        rw [g] at lt
        omega
  refine ⟨inside,by rwa [←fst_eq],⟨List.length_ofFn,?_,?_,?_,?_⟩⟩
  · intro i hi
    let m : Fin R.r := ⟨i,hi⟩
    let u := interiorIndex m
    change inside[m.val]?.getD []∈_
    rw [g]
    have uv : u.val=i+1 := rfl
    have un : u≠R.source := by rw [R.source_zero]; apply Fin.ne_of_val_ne; change u.val≠0; omega
    have us : u≠R.sink := by rw [R.sink_last]; apply Fin.ne_of_val_ne; change u.val≠R.r+1; omega
    obtain ⟨lo,he,low⟩ := R.descend un us
    obtain ⟨up,hu,high⟩ := R.ascend pos us
    have dst {j : Fin (R.r+2)} (a : R.Arrow u j) : j.val∈row u := by
      obtain ⟨v,vt,vh⟩ := a
      exact R.row_mem.mpr ⟨v,vt,congrArg Fin.val vh⟩
    have no : i+1∉row u := by
      intro mem; obtain ⟨e,et,eh⟩ := R.row_mem.mp mem
      exact R.loopless e (et.trans (Fin.ext (eh.trans uv.symm)).symm)
    have top : R.r+1∈row u ↔ i+1=R.r := by
      rw [←uv,←R.sink_from_top pos u,R.mem_outs]
      constructor
      · intro h
        obtain ⟨e,et,eh⟩ := R.row_mem.mp h
        exact ⟨e,et,Fin.ext (eh.trans R.sink_val.symm)⟩
      · intro a; simpa only [R.sink_val] using dst a
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_sublists.mpr
      have sub : row u=((List.range (R.r+2)).filter (row u).contains) := by
        apply (R.row_strict u).eq_of_mem_iff (List.Pairwise.filter _ List.pairwise_lt_range)
        intro j; simp only [List.mem_filter,List.mem_range,List.contains_iff_mem]
        exact ⟨fun h=>⟨get_mem u j h,h⟩,And.right⟩
      rw [sub]; exact List.filter_sublist
    · have loh : (row u).any (· < i+1)=true := List.any_eq_true.mpr ⟨_,dst he,by simpa [←uv] using low⟩
      have uph : (row u).any (i+1 < ·)=true := List.any_eq_true.mpr ⟨_,dst hu,by simpa [←uv] using high⟩
      change ((!((row u).contains (i+1))) && (row u).any (· < i+1) && (row u).any (i+1 < ·) &&
        ((row u).contains (R.r+1) == decide (i+1=R.r)))=true
      rw [loh,uph]
      have nr : (row u).contains (i+1)=false := by simpa using no
      by_cases h : i+1=R.r
      · have m : (row u).contains (R.r+1)=true := List.contains_iff_mem.mpr (top.mpr h)
        rw [nr,m,decide_eq_true h]; rfl
      · have m : (row u).contains (R.r+1)=false := by simpa using (fun hh => h (top.mp hh))
        rw [nr,m,decide_eq_false h]; rfl
  · intro i hi; exact fst_eq ▸ (g ⟨i,hi⟩).symm ▸ deg ⟨i,hi⟩
  · rw [←fst_eq]; change 2≤(R.fullRows[(0 : Fin (R.r+2)).val]?.getD []).length
    rw [R.row_card,←R.source_zero]; exact R.sourceOut
  · have total : rowEdgeCount R.fullRows=n := by
      rw [rowEdgeCount,sr,List.map_ofFn,List.sum_ofFn]; exact R.row_all_tails
    simpa [decomp,rowEdgeCount,fst_eq] using total

end TriLower.OrderedAxisRow

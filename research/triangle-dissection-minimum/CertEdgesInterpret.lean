import AxisCertCheck
import AxisRowOuts
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n → ℤ}

theorem fullRows_at (R : OrderedAxisRow D w) (i : Fin (R.r+2)) :
    R.fullRows[i.val]?.getD []=((R.outs i).image Fin.val).sort := by
  unfold fullRows
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [Option.getD_some,List.getElem_ofFn]

private def rawEdges (rows : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range rows.length).flatMap fun i => (rows[i]?.getD []).map (fun j=>(i,j))

private theorem raw_pair_mem (rows : List (List ℕ)) (i j : ℕ) :
    (i,j)∈rawEdges rows ↔ i<rows.length ∧ j∈rows[i]?.getD [] := by
  simp [rawEdges]

private theorem raw_nodup (rows : List (List ℕ)) (hn : ∀ i, i<rows.length → (rows[i]?.getD []).Nodup) :
    (rawEdges rows).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i hi => (hn i (List.mem_range.mp hi)).map (fun _ _ he=>congrArg Prod.snd he),?_⟩
  apply List.nodup_range.imp
  intro i j ne x hx hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,eq⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst eq).symm

theorem certEdges_perm (R : OrderedAxisRow D w) (q : List ℤ) :
    (certEdges R.fullRows q).Perm (List.ofFn (fun v : Fin n =>
      (q[(R.head v).val]?.getD 0-q[(R.tail v).val]?.getD 0,q[(R.tail v).val]?.getD 0))) := by
  classical
  let ar (v : Fin n) := ((R.tail v).val,(R.head v).val)
  have len : R.fullRows.length=R.r+2 := by simp [fullRows]
  have nd := raw_nodup R.fullRows (fun i hi => by
    rw [show R.fullRows[i]?.getD []=_ from R.fullRows_at ⟨i,len ▸ hi⟩]
    exact Finset.sort_nodup ..)
  have nd' : (List.ofFn ar).Nodup := List.nodup_ofFn_ofInjective (fun a b eq =>
    R.simple (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))))
  have perm : (rawEdges R.fullRows).Perm (List.ofFn ar) := by
    apply (List.perm_ext_iff_of_nodup nd nd').mpr
    rintro ⟨i,j⟩
    rw [raw_pair_mem,List.mem_ofFn]
    constructor
    · rintro ⟨hi,me⟩
      let i' : Fin (R.r+2) := ⟨i,len ▸ hi⟩
      rw [show R.fullRows[i]?.getD []=_ from R.fullRows_at i'] at me
      obtain ⟨k,hm,rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp me)
      obtain ⟨v,hv,he⟩ := (R.mem_outs _ _).mp hm
      exact ⟨v,by simp [ar,hv,he,i']⟩
    · rintro ⟨v,eq⟩
      have l : (R.tail v).val=i := congrArg Prod.fst eq
      have t : (R.head v).val=j := congrArg Prod.snd eq
      rw [←l,←t,R.fullRows_at,len]
      exact ⟨(R.tail v).isLt,(Finset.mem_sort _).mpr (Finset.mem_image.mpr
        ⟨R.head v,(R.mem_outs _ _).mpr ⟨v,rfl,rfl⟩,rfl⟩)⟩
  let pair (k : ℕ × ℕ) := (q[k.2]?.getD 0-q[k.1]?.getD 0,q[k.1]?.getD 0)
  simpa [certEdges,rawEdges,List.map_flatMap,List.map_map,Function.comp_def,List.map_ofFn,pair,ar]
    using perm.map pair

/-- Sorting the certificate's edges by signed width yields the tile order whenever
the graph's integer-scaled edge differences increase with the tile index. -/
theorem sorted_edges_eq (R : OrderedAxisRow D w) (q : List ℤ) (W B : Fin n → ℤ)
    (width : ∀ v,q[(R.head v).val]?.getD 0-q[(R.tail v).val]?.getD 0=W v)
    (base : ∀ v,q[(R.tail v).val]?.getD 0=B v) (inc : StrictMono W) :
    sortedCertEdges R.fullRows q=List.ofFn (fun v=>(W v,B v)) := by
  let L := certEdges R.fullRows q
  let rel (a b : ℤ × ℤ) := a.1≤b.1
  letI : DecidableRel rel := fun a b=>inferInstanceAs (Decidable (a.1≤b.1))
  have : Std.Total rel := ⟨fun a b=>le_total a.1 b.1⟩
  have : IsTrans (ℤ × ℤ) rel := ⟨fun _ _ _ h h'=>le_trans h h'⟩
  have perm := (List.perm_insertionSort rel L).trans (R.certEdges_perm q)
  simp_rw [width,base] at perm
  change L.insertionSort rel = _
  have order := List.pairwise_insertionSort rel L
  apply List.Perm.eq_of_pairwise (le:=fun a b : ℤ × ℤ => a.1≤b.1) _ order
    (List.pairwise_ofFn.mpr fun _ _ hij=> (inc hij).le) perm
  intro x y hx hy xy yx
  have mem {z} (hz : z∈L.insertionSort rel) := List.mem_ofFn.mp (perm.mem_iff.mp hz)
  obtain ⟨i,rfl⟩ := mem hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  rw [inc.injective (le_antisymm xy yx)]

end TriLower.OrderedAxisRow

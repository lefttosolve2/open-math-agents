import RowKernel
namespace TriLower
private theorem axisInnerChoices_two {r i : ℕ} {l : List ℕ} (h : l ∈ axisInnerChoices r i) : 2≤l.length := by
  obtain ⟨_,mask⟩ := List.mem_filter.mp h
  cases l with
  | nil => simp at mask
  | cons a l =>
    cases l with
    | nil =>
      simp at mask
      omega
    | cons b l => simp

private theorem size_bound (xs : List (List ℕ)) (h : ∀ x ∈ xs,2≤x.length) : 2*xs.length ≤ rowEdgeCount xs := by
  induction xs with
  | nil => simp [rowEdgeCount]
  | cons a s ih =>
    have z := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    have p := h a (by simp)
    simp only [rowEdgeCount,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

private theorem searchRows_sound (test : List (List ℕ) → Bool) {inside : List (List ℕ)}
    {opts : List (List (List ℕ))} (allowed : List.Forall₂ (fun row choices => row∈choices) inside opts)
    (minimum : ∀ row ∈ inside,2≤row.length)
    (chosen : List (List ℕ)) (budget : ℕ) (room : rowEdgeCount inside ≤ budget)
    (ok : searchRows test chosen budget opts=true) : test (chosen++inside)=true := by
  induction allowed generalizing chosen budget with
  | nil => simpa [searchRows] using ok
  | @cons a choices xs opts ha hrest ih =>
    have m (x) (hx : x ∈ xs) := minimum _ (List.mem_cons_of_mem _ hx)
    have l := hrest.length_eq
    have s := size_bound xs m
    have t := List.all_eq_true.mp ok a ha
    have size : rowEdgeCount (a::xs) = a.length+rowEdgeCount xs := by simp [rowEdgeCount]
    rw [size] at room
    rw [if_pos (by omega : a.length+2*opts.length≤budget)] at t
    have res := ih m (chosen++[a]) (budget-a.length) (by omega) t
    simpa [List.append_assoc] using res

theorem rowTest_sound {lookup : ℕ → List ℤ} {n r : ℕ} {inside : List (List ℕ)}
    (A : AdmittedRows n r inside) (ok : rowTest lookup n r=true) :
    axisCertOK n r (inferredSource r inside :: (inside++[[]])) (lookup (graphKey inside))=true := by
  have allow : List.Forall₂ (fun row choices => row∈choices) inside (options r) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [options,A.len],?_⟩
    intro i hi ho
    have ir : i<r := by simpa [A.len] using hi
    simpa [options,List.get_eq_getElem,List.getElem?_eq_getElem,hi,ir] using A.choices i ir
  have min (x) (hx : x∈inside) : 2≤x.length := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    apply axisInnerChoices_two (r:=r) (i:=i+1)
    simpa [List.getElem?_eq_getElem,hi] using A.choices i (A.len ▸ hi)
  have leaf := searchRows_sound (checkLeaf lookup n r) allow min [] (n-2) (by have := A.sourceTwo; have := A.total; omega) ok
  have all : (List.range r).all (fun i => rowInCount (inferredSource r inside :: inside) (i+1) == (inside[i]?.getD []).length) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    simpa using A.degree i (List.mem_range.mp hi)
  simpa [checkLeaf,A.total,not_lt_of_ge A.sourceTwo,all] using leaf

end TriLower

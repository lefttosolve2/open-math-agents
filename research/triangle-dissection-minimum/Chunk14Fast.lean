import VerifyRowTree
namespace TriLower

def interiorCode (r : ℕ) (xs : List ℕ) : ℤ :=
  ∑ j ∈ Finset.range r, if xs.contains (j+1) then (16:ℤ)^j else 0

def neededCode (r : ℕ) (inside : List (List ℕ)) : ℤ :=
  ∑ j ∈ Finset.range r, (16:ℤ)^j * (inside[j]?.getD []).length

def deltaCode (r i : ℕ) (xs : List ℕ) : ℤ := (16:ℤ)^i * xs.length - interiorCode r xs

def goodCode (r : ℕ) (code : ℤ) (num : ℕ) : Bool :=
  let mask := ∑ j ∈ Finset.range r,(16:ℕ)^j
  decide (0≤code) && ((code.toNat &&& mask)==code.toNat) && (code.toNat%15 == num%15)

def verifySourceCodes (r : ℕ) : Bool :=
  (((List.range r).map (·+1)).sublists).all fun s => goodCode r (interiorCode r s) s.length

private theorem sum_codes (r : ℕ) (rows : List (List ℕ)) :
    (rows.map (interiorCode r)).sum=∑ j ∈ Finset.range r,(16:ℤ)^j * rowInCount rows (j+1) := by
  induction rows with
  | nil => simp [rowInCount]
  | cons a rows ih =>
    rw [List.map_cons,List.sum_cons,ih,interiorCode,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : a.contains (j+1)=true
    · rw [if_pos h,show rowInCount (a::rows) (j+1)=rowInCount rows (j+1)+1 from List.countP_cons_of_pos h]
      push_cast; ring
    · rw [if_neg h,show rowInCount (a::rows) (j+1)=rowInCount rows (j+1) from List.countP_cons_of_neg h,zero_add]

private theorem total_delta {n r : ℕ} {inside : List (List ℕ)} (A : AdmittedRows n r inside) :
    neededCode r inside-(inside.map (interiorCode r)).sum=interiorCode r (inferredSource r inside) := by
  rw [sub_eq_iff_eq_add,←List.sum_cons,←List.map_cons,sum_codes]
  unfold neededCode
  apply Finset.sum_congr rfl
  intro i hi
  rw [A.degree i (Finset.mem_range.mp hi)]

private theorem delta_good {n r : ℕ} {inside : List (List ℕ)} (A : AdmittedRows n r inside)
    (ok : verifySourceCodes r=true) : goodCode r (neededCode r inside-(inside.map (interiorCode r)).sum) (inferredSource r inside).length=true := by
  rw [total_delta A]
  exact List.all_eq_true.mp ok _ (List.mem_sublists.mpr List.filter_sublist)

structure CodedInner where
  dest : List ℕ
  count : ℕ
  delta : ℤ
  deriving DecidableEq, Repr

def codedOptions (r : ℕ) : List (List CodedInner) := (List.range r).map fun i =>
  (axisInnerChoices r (i+1)).map fun row => ⟨row,row.length,deltaCode r i row⟩

def codedRows (test : List (List ℕ)→Bool) (r : ℕ) (chosen : List (List ℕ)) (delta : ℤ) (budget : ℕ) :
    List (List CodedInner)→Bool
  | [] => if goodCode r delta (budget+2) then test chosen else true
  | choices::rest => choices.all fun c =>
    if c.count+2*rest.length≤budget then codedRows test r (chosen++[c.dest]) (delta+c.delta) (budget-c.count) rest else true

def codedRowTest (lookup : ℕ→List ℤ) (n r : ℕ) : Bool :=
  codedRows (checkLeaf lookup n r) r [] 0 (n-2) (codedOptions r)

private theorem coded_size (cs : List CodedInner) (minimum : ∀ c∈cs,2≤c.count) :
    2*cs.length≤(cs.map CodedInner.count).sum := by
  induction cs with
  | nil => simp
  | cons b bs inner =>
    have b2 := minimum b (by simp)
    have bs2 := inner (fun c hc => minimum c (List.mem_cons_of_mem _ hc))
    simp only [List.length_cons,List.map_cons,List.sum_cons]; omega

private theorem codedRows_sound (test : List (List ℕ)→Bool) {r : ℕ} (chosen : List (List ℕ))
    (delta : ℤ) (budget : ℕ) (opts : List (List CodedInner)) (cs : List CodedInner)
    (ok : codedRows test r chosen delta budget opts=true)
    (each : List.Forall₂ (fun c row => c∈row) cs opts)
    (low : ∀ c∈cs,2≤c.count) (room : (cs.map CodedInner.count).sum≤budget)
    (pass : goodCode r (delta+(cs.map CodedInner.delta).sum) (budget-(cs.map CodedInner.count).sum+2)=true) : test (chosen++cs.map CodedInner.dest)=true := by
  induction each generalizing chosen budget delta with
  | nil => simpa [codedRows,by simpa using pass] using ok
  | @cons a choices cs opts ha next ih =>
    have len := next.length_eq
    have minimum : ∀ c∈cs,2≤c.count := fun c hc => low c (List.mem_cons_of_mem _ hc)
    have lower := coded_size cs minimum
    have k := List.all_eq_true.mp ok a ha
    simp only [List.map_cons,List.sum_cons] at room pass
    rw [if_pos (by omega : a.count+2*opts.length≤budget)] at k
    have got := ih (chosen++[a.dest]) (delta+a.delta) (budget-a.count) k minimum (by omega)
      (by simpa only [add_assoc,Nat.sub_sub] using pass)
    simpa [List.append_assoc] using got

theorem codedRowTest_sound {lookup : ℕ→List ℤ} {n r : ℕ} {inside : List (List ℕ)}
    (A : AdmittedRows n r inside) (mask : verifySourceCodes r=true) (ok : codedRowTest lookup n r=true) :
    axisCertOK n r (inferredSource r inside :: (inside++[[]])) (lookup (graphKey inside))=true := by
  let row (i : Fin r) := inside[i.val]?.getD []
  let c (i : Fin r) : CodedInner := ⟨row i,(row i).length,deltaCode r i.val (row i)⟩
  let cs := List.ofFn c
  have roweq : List.ofFn row=inside := by
    apply List.ext_getElem
    · simp [A.len]
    · intro i hi h
      simp [row,h]
  have dest : cs.map CodedInner.dest=inside := by
    simpa only [cs,List.map_ofFn,Function.comp_def,c] using roweq
  have cnt : cs.map CodedInner.count=inside.map List.length := by
    rw [←roweq]
    simp [cs,c,List.map_ofFn,Function.comp_def]
  have each : List.Forall₂ (fun a row=>a∈row) cs (codedOptions r) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [cs,codedOptions],?_⟩
    intro i hi ho
    have ir : i<r := by simpa [cs] using hi
    simp only [List.get_eq_getElem,cs,List.getElem_ofFn,codedOptions,List.getElem_map,List.getElem_range,List.mem_map]
    exact ⟨row ⟨i,ir⟩,A.choices i ir,rfl⟩
  have minimum : ∀ a∈cs, 2≤a.count := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have h := (List.mem_filter.mp (A.choices i i.isLt)).2
    change 2≤(row i).length
    match eq : row i with
    | [] | [_] => change inside[i.val]?.getD []=_ at eq; simp [eq] at h <;> omega
    | _::_::_ => simp
  have delta : (cs.map CodedInner.delta).sum=neededCode r inside-(inside.map (interiorCode r)).sum := by
    change ((List.ofFn c).map CodedInner.delta).sum=_
    rw [←roweq,List.map_ofFn,List.sum_ofFn,List.map_ofFn,List.sum_ofFn]
    change (∑ i : Fin r, ((16:ℤ)^i.val*(row i).length-interiorCode r (row i)))=_
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [neededCode,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [List.getElem?_eq_getElem (by simp)]; simp only [Option.getD_some,List.getElem_ofFn]
  have leaf := codedRows_sound (checkLeaf lookup n r) [] 0 (n-2) _ cs ok each minimum
    (by rw [cnt]; have := A.sourceTwo; have := A.total; change rowEdgeCount inside≤n-2; omega)
    (by rw [zero_add,delta,cnt]; have hh := A.total; have hp := A.sourceTwo
        have eq : n-2-rowEdgeCount inside+2=(inferredSource r inside).length := by omega
        change goodCode r _ (n-2-rowEdgeCount inside+2)=true; rw [eq]; exact delta_good A mask)
  have degrees : (List.range r).all (fun j => rowInCount (inferredSource r inside::inside) (j+1) == (inside[j]?.getD []).length)=true := by
    apply List.all_eq_true.mpr
    intro j hj; simpa using A.degree j (List.mem_range.mp hj)
  simpa [dest,checkLeaf,A.total,not_lt_of_ge A.sourceTwo,degrees] using leaf

end TriLower

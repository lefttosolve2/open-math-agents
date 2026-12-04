import OMAStatements.S_mo_379524

namespace OMA.P_mo_379524

open OMA.S_mo_379524

private theorem mem_diagram {i j : ℕ} : (i, j) ∈ diagram ↔ i < 4 ∧ j < 3 := by
  rw [diagram, YoungDiagram.mem_ofRowLens]
  simp only [List.getElem_replicate, List.length_replicate, exists_prop]

private def entry (p : Grid) (i j : ℕ) : ℕ :=
  if hi : i < 4 then if hj : j < 3 then p ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

private theorem entry_on (p : Grid) {i j : ℕ} (hi : i < 4) (hj : j < 3) :
    entry p i j = p ⟨i, hi⟩ ⟨j, hj⟩ := by simp [entry, hi, hj]

private def native (p : Grid) (h : Ordered p) : SemistandardYoungTableau diagram where
  entry := entry p
  row_weak' := by
    intro i j j' hj hm
    obtain ⟨hi, hj'⟩ := mem_diagram.mp hm
    have hbound := lt_trans hj hj'
    rw [entry_on p hi hbound, entry_on p hi hj']
    exact h.1 ⟨i, hi⟩ ⟨j, hbound⟩ ⟨j', hj'⟩ hj
  col_strict' := by
    intro i i' j hi hm
    obtain ⟨hi', hj⟩ := mem_diagram.mp hm
    have hbound := lt_trans hi hi'
    rw [entry_on p hbound hj, entry_on p hi' hj]
    exact h.2 ⟨i, hbound⟩ ⟨i', hi'⟩ ⟨j, hj⟩ hi
  zeros' := by
    intro i j hm
    by_cases hi : i < 4
    · have hj : ¬ j < 3 := fun hj => hm (mem_diagram.mpr ⟨hi, hj⟩)
      simp [entry, hi, hj]
    · simp [entry, hi]

private theorem native_display (p : Grid) (h : Ordered p) : display (native p h) = p := by
  funext i j
  exact entry_on p i.isLt j.isLt

private theorem display_ordered (T : SemistandardYoungTableau diagram) : Ordered (display T) := by
  constructor
  · intro i j j' hj
    exact T.row_weak hj (mem_diagram.mpr ⟨i.isLt, j'.isLt⟩)
  · intro i i' j hi
    exact T.col_strict hi (mem_diagram.mpr ⟨i'.isLt, j.isLt⟩)

private theorem display_injective : Function.Injective display := by
  intro S T h
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hm : (i, j) ∈ diagram
  · obtain ⟨hi, hj⟩ := mem_diagram.mp hm
    exact congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
  · rw [S.zeros hm, T.zeros hm]

private theorem ordered_iff_native (p : Grid) :
    Ordered p ↔ ∃ T : SemistandardYoungTableau diagram, display T = p := by
  constructor
  · intro h
    exact ⟨native p h, native_display p h⟩
  · rintro ⟨T, rfl⟩
    exact display_ordered T

private theorem insert_perm (x : ℕ) (l : List ℕ) : (insertAscending x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    by_cases h : x ≤ y
    · simp [insertAscending, h]
    · rw [insertAscending, if_neg h]
      exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem insert_ordered (x : ℕ) {l : List ℕ} (h : l.Pairwise (· ≤ ·)) :
    (insertAscending x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertAscending]
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    by_cases hxy : x ≤ y
    · rw [insertAscending, if_pos hxy, List.pairwise_cons]
      refine ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · simpa only [hz] using hxy
      · exact hxy.trans (hy z hz)
    · rw [insertAscending, if_neg hxy, List.pairwise_cons]
      refine ⟨?_, ih hys⟩
      intro z hz
      rcases List.mem_cons.mp ((insert_perm x ys).mem_iff.mp hz) with hz | hz
      · rw [hz]
        exact le_of_lt (lt_of_not_ge hxy)
      · exact hy z hz

private theorem sort_spec (l : List ℕ) : (sortAscending l).Pairwise (· ≤ ·) ∧
    (sortAscending l).Perm l := by
  induction l with
  | nil => simp [sortAscending]
  | cons x xs ih =>
    exact ⟨insert_ordered x ih.1, (insert_perm x _).trans (List.Perm.cons x ih.2)⟩

private theorem rotates (k : Fin 9) : profile (k + 1) = rotate 1 (profile k) := by
  funext i j
  revert i j
  fin_cases k <;> decide +kernel

-- Intermediate fillings keep the kernel reductions to two involutions at a time.
private def with6Left : Fin 9 → Grid :=
  ![![![1,2,4], ![2,3,7], ![4,5,8], ![6,7,9]],
    ![![1,1,3], ![2,4,5], ![3,6,7], ![5,8,9]],
    ![![1,2,4], ![2,3,6], ![4,5,8], ![6,7,9]],
    ![![1,3,5], ![2,4,7], ![3,6,8], ![5,8,9]],
    ![![1,2,4], ![3,5,6], ![4,7,8], ![6,9,9]],
    ![![1,3,5], ![2,4,7], ![5,6,8], ![7,8,9]],
    ![![1,1,4], ![2,5,6], ![3,7,8], ![6,9,9]],
    ![![1,2,5], ![2,3,7], ![4,6,8], ![7,8,9]],
    ![![1,1,3], ![2,4,6], ![3,7,8], ![5,9,9]]]

private def with4Left : Fin 9 → Grid :=
  ![![![1,2,4], ![2,3,5], ![4,6,8], ![5,7,9]],
    ![![1,1,3], ![2,4,6], ![3,5,7], ![6,8,9]],
    ![![1,2,4], ![2,3,7], ![4,6,8], ![5,7,9]],
    ![![1,3,5], ![2,4,6], ![3,7,8], ![6,8,9]],
    ![![1,2,4], ![3,5,7], ![4,6,8], ![7,9,9]],
    ![![1,3,5], ![2,4,6], ![5,7,8], ![6,8,9]],
    ![![1,1,4], ![2,5,7], ![3,6,8], ![7,9,9]],
    ![![1,2,5], ![2,3,6], ![4,7,8], ![5,8,9]],
    ![![1,1,3], ![2,4,7], ![3,5,8], ![6,9,9]]]

private def with2Left : Fin 9 → Grid :=
  ![![![1,2,3], ![2,4,5], ![3,6,8], ![5,7,9]],
    ![![1,1,4], ![2,3,6], ![4,5,7], ![6,8,9]],
    ![![1,2,5], ![2,4,7], ![3,6,8], ![5,7,9]],
    ![![1,3,4], ![2,5,6], ![4,7,8], ![6,8,9]],
    ![![1,2,5], ![3,4,7], ![5,6,8], ![7,9,9]],
    ![![1,3,4], ![2,5,6], ![3,7,8], ![6,8,9]],
    ![![1,1,5], ![2,3,7], ![4,6,8], ![7,9,9]],
    ![![1,2,3], ![2,4,6], ![3,7,8], ![5,8,9]],
    ![![1,1,4], ![2,3,7], ![4,5,8], ![6,9,9]]]


set_option maxHeartbeats 2000000 in
private theorem apply_eight_seven (k : Fin 9) :
    benderKnuth 7 (benderKnuth 8 (target k)) = with6Left k := by
  funext i j
  revert i j
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem apply_six_five (k : Fin 9) :
    benderKnuth 5 (benderKnuth 6 (with6Left k)) = with4Left k := by
  funext i j
  revert i j
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem apply_four_three (k : Fin 9) :
    benderKnuth 3 (benderKnuth 4 (with4Left k)) = with2Left k := by
  funext i j
  revert i j
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem apply_two_one (k : Fin 9) :
    benderKnuth 1 (benderKnuth 2 (with2Left k)) = target (k + 1) := by
  funext i j
  revert i j
  fin_cases k <;> decide +kernel

private theorem promotion_step (k : Fin 9) : promote (target k) = target (k + 1) := by
  simp only [promote, List.foldl_cons, List.foldl_nil,
    apply_eight_seven k, apply_six_five k, apply_four_three k, apply_two_one k]

set_option maxHeartbeats 4000000 in
private theorem phases (k : Fin 9) : balancedRotations (profile k) = [3 - k] := by
  fin_cases k <;> decide +kernel

private theorem target_ordered (k : Fin 9) : Ordered (target k) := by
  unfold Ordered
  fin_cases k <;> decide +kernel

private theorem target_alphabet (k : Fin 9) :
    ∀ (i : Fin 4) (j : Fin 3), 1 ≤ target k i j ∧ target k i j ≤ 9 := by
  fin_cases k <;> decide +kernel

private theorem target_contents (k : Fin 9) :
    ∀ x : Fin 9, contents (target k) (x.val + 1) = contents (profile k) (x.val + 1) := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
private theorem aligned_seed (k : Fin 9) :
    sortedColumns (sortedRows (rotate (3 - k) (profile k))) = target 3 := by
  funext i j
  revert i j
  fin_cases k <;> decide +kernel

private theorem transfer_computes (k : Fin 9) : transfer (profile k) = some (target k) := by
  unfold transfer
  rw [phases]
  change some (repeatedPromotion ((9 - (3 - k).val) % 9)
    (sortedColumns (sortedRows (rotate (3 - k) (profile k))))) = some (target k)
  rw [aligned_seed]
  fin_cases k
  · change some (repeatedPromotion 6 (target 3)) = some (target 0)
    simp only [repeatedPromotion, promotion_step]
    exact congrArg (fun j : Fin 9 => some (target j)) (by decide +kernel)
  · change some (repeatedPromotion 7 (target 3)) = some (target 1)
    simp only [repeatedPromotion, promotion_step]
    exact congrArg (fun j : Fin 9 => some (target j)) (by decide +kernel)
  · change some (repeatedPromotion 8 (target 3)) = some (target 2)
    simp only [repeatedPromotion, promotion_step]
    exact congrArg (fun j : Fin 9 => some (target j)) (by decide +kernel)
  · rfl
  · change some (repeatedPromotion 1 (target 3)) = some (target 4)
    simp only [repeatedPromotion, promotion_step]
    exact congrArg (fun j : Fin 9 => some (target j)) (by decide +kernel)
  · change some (repeatedPromotion 2 (target 3)) = some (target 5)
    simp only [repeatedPromotion, promotion_step]
    exact congrArg (fun j : Fin 9 => some (target j)) (by decide +kernel)
  · change some (repeatedPromotion 3 (target 3)) = some (target 6)
    simp only [repeatedPromotion, promotion_step]
    exact congrArg (fun j : Fin 9 => some (target j)) (by decide +kernel)
  · change some (repeatedPromotion 4 (target 3)) = some (target 7)
    simp only [repeatedPromotion, promotion_step]
    exact congrArg (fun j : Fin 9 => some (target j)) (by decide +kernel)
  · change some (repeatedPromotion 5 (target 3)) = some (target 8)
    simp only [repeatedPromotion, promotion_step]
    exact congrArg (fun j : Fin 9 => some (target j)) (by decide +kernel)

theorem answer : type_of% @OMA.S_mo_379524.main := by
  refine ⟨ordered_iff_native, display_injective, sort_spec, rotates, promotion_step, phases, fun k => ?_⟩
  let T := native (target k) (target_ordered k)
  have hd : display T = target k := native_display _ _
  refine ⟨T, ?_, hd, ?_, ?_⟩
  · simpa only [hd] using transfer_computes k
  · intro i j
    change 1 ≤ display T i j ∧ display T i j ≤ 9
    rw [hd]
    exact target_alphabet k i j
  · rw [hd]
    exact target_contents k

end OMA.P_mo_379524

theorem OMA.solution : type_of% @OMA.S_mo_379524.main := OMA.P_mo_379524.answer

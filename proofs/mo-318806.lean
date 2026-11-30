import OMAStatements.S_mo_318806

theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  classical
  let P (s t : ℝ) (i j : Bool) : ℝ :=
    if s < 1 ∧ 1 ≤ t then 1 / 2 else if i = j then 1 else 0
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j
    unfold P
    split_ifs <;> norm_num
  · intro s t _ i
    cases i <;> by_cases h : s < 1 ∧ 1 ≤ t <;> norm_num [P, h, Fintype.sum_bool]
  · intro t i j
    have h : ¬ (t < 1 ∧ 1 ≤ t) := fun ht => (not_le_of_gt ht.1) ht.2
    simp [P, h]
  · intro s u t hsu hut i j
    by_cases hS : s < 1
    · by_cases hU : u < 1
      · have hU' := not_le_of_gt hU
        by_cases hT : 1 ≤ t <;> cases i <;> cases j <;>
          norm_num [P, Fintype.sum_bool, hS, hU, hU', hT]
      · have hU' := le_of_not_gt hU
        have hT := hU'.trans hut
        cases i <;> cases j <;> norm_num [P, Fintype.sum_bool, hS, hU, hU', hT]
    · have hU : ¬ u < 1 := fun hu => hS (hsu.trans_lt hu)
      cases i <;> cases j <;> norm_num [P, Fintype.sum_bool, hS, hU]
  · intro h
    have hz : (1 : ℝ) ∈ closure (Set.Iio (1 : ℝ)) := by
      simpa only [closure_Iio, Set.mem_Iic] using (le_rfl : (1 : ℝ) ≤ 1)
    have hmap : Set.MapsTo (fun t => P 0 t false true) (Set.Iio 1) ({0} : Set ℝ) := by
      intro t ht
      have ht' := not_le_of_gt (show t < 1 from ht)
      norm_num [P, ht']
    have hmem := h.continuousWithinAt.mem_closure hz hmap
    rw [isClosed_singleton.closure_eq] at hmem
    norm_num [P] at hmem

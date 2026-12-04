import OMAStatements.S_mo_350082

open OMA.S_mo_350082

theorem OMA.solution : type_of% @OMA.S_mo_350082.main := by
  intro W _ _ n G _ w s target
  dsimp only
  intro l
  have hc (l : List (Fin n)) : l ∈ candidates n l.length := by
    induction l with
    | nil => simp [candidates]
    | cons i l ih =>
      apply List.mem_flatMap.mpr
      exact ⟨l, ih, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩⟩
  change l ∈ List.filter (fun l => decide (IsTour G w s target l))
     ((List.range n).flatMap (candidates n)) ↔ IsTour G w s target l
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro hl
    refine ⟨List.mem_flatMap.mpr ⟨l.length, List.mem_range.mpr ?_, hc l⟩, hl⟩
    have hh := hl.2.1.length_le_card
    simpa using hh

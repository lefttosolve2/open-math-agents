import OMAStatements.S_arxiv_2411_03006

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_03006.main := by
  intro d P Q R _ _ _ hsum c xR hxR hmax huniq
  subst R
  obtain ⟨xP, hp, xQ, hq, rfl⟩ := Set.mem_add.mp hxR
  have sum_max := isMaxOn_iff.mp hmax
  have maxP : IsMaxOn c P xP := isMaxOn_iff.mpr fun z hz => by
    have h := sum_max _ (Set.add_mem_add hz hq)
    simpa only [map_add, add_le_add_iff_right] using h
  have maxQ : IsMaxOn c Q xQ := isMaxOn_iff.mpr fun z hz => by
    have h := sum_max _ (Set.add_mem_add hp hz)
    simpa only [map_add, add_le_add_iff_left] using h
  refine ⟨xP, hp, xQ, hq, maxP, maxQ, ?_, ?_, (add_sub_cancel_right xP xQ).symm⟩
  · intro z hz h
    have heq := le_antisymm (isMaxOn_iff.mp h _ hp) (isMaxOn_iff.mp maxP _ hz)
    apply add_right_cancel (b := xQ)
    refine huniq _ (Set.add_mem_add hz hq) (isMaxOn_iff.mpr fun w hw => ?_)
    simpa only [map_add, heq] using sum_max w hw
  · intro z hz h
    have heq := le_antisymm (isMaxOn_iff.mp h _ hq) (isMaxOn_iff.mp maxQ _ hz)
    apply add_left_cancel (a := xP)
    refine huniq _ (Set.add_mem_add hp hz) (isMaxOn_iff.mpr fun w hw => ?_)
    simpa only [map_add, heq] using sum_max w hw

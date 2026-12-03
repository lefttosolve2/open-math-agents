import OMAStatements.S_arxiv_2606_12482

open OMA.S_arxiv_2606_12482

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_12482.main := by
  intro X I G H G' H' _ _ _ _ _ _ _ _ _ M M' W _ _ g h F₀ F₁ c₀ c₁ hb ha hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc
  refine ⟨?_,?_,?_,?_⟩
  · intro i x hi
    simpa using congrArg F₀ (h₁ i x hi)
  · intro i j k x hi hj hk
    simpa only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,map_mul,hb] using
      congrArg F₀ (h₂ i j k x hi hj hk)
  · intro i j x hi hj
    exact ⟨by simpa using congrArg F₁ (h₃ i j x hi hj).1,
      by simpa using congrArg F₁ (h₃ i j x hi hj).2⟩
  · intro i j k l x hi hj hk hl
    simpa only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,map_mul,ha] using
      congrArg F₁ (h₄ i j k l x hi hj hk hl)

import OMAStatements.S_mo_334446

open Set

theorem OMA.solution : type_of% @OMA.S_mo_334446.main := by
  classical
  intro f₁ f₂ hf₂
  constructor
  · rintro ⟨g, h0, h1, hg, he⟩ S
    exact ⟨g, h0, h1, hg.monotoneOn _, fun x _ => he x⟩
  · intro h
    let t (i : unitInterval × unitInterval) : Set (unitInterval → unitInterval) :=
      {g | g 0 = 0 ∧ g 1 = 1 ∧ f₂ (g i.1) = f₁ i.1 ∧
        (i.1 ≤ i.2 → g i.1 ≤ g i.2)}
    have hclosed (i : unitInterval × unitInterval) : IsClosed (t i) := by
      have hrel : IsClosed {g : unitInterval → unitInterval | i.1 ≤ i.2 → g i.1 ≤ g i.2} := by
        by_cases hle : i.1 ≤ i.2
        · simp only [hle, true_implies]
          exact isClosed_le (continuous_apply _) (continuous_apply _)
        · simp only [hle, false_implies, ofPred_true]
          exact isClosed_univ
      have heq : IsClosed {g : unitInterval → unitInterval | f₂ (g i.1) = f₁ i.1} :=
        isClosed_eq (hf₂.comp (continuous_apply i.1)) continuous_const
      exact (isClosed_eq (continuous_apply 0) continuous_const).inter
        ((isClosed_eq (continuous_apply 1) continuous_const).inter (heq.inter hrel))
    have hfin (F : Finset (unitInterval × unitInterval)) : (⋂ i ∈ F, t i).Nonempty := by
      obtain ⟨g, h0, h1, hm, he⟩ := h (F.image Prod.fst ∪ F.image Prod.snd)
      refine ⟨g, mem_iInter.2 fun i => mem_iInter.2 fun hi => ?_⟩
      have ha : i.1 ∈ F.image Prod.fst ∪ F.image Prod.snd :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
      have hb : i.2 ∈ F.image Prod.fst ∪ F.image Prod.snd :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
      exact ⟨h0, h1, he _ ha, fun hij => hm ha hb hij⟩
    obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty hclosed hfin
    have ht (x y : unitInterval) :
        g 0 = 0 ∧ g 1 = 1 ∧ f₂ (g x) = f₁ x ∧ (x ≤ y → g x ≤ g y) :=
      mem_iInter.mp hg (x, y)
    exact ⟨g, (ht 0 0).1, (ht 0 0).2.1, fun x y hxy => (ht x y).2.2.2 hxy,
      fun x => (ht x x).2.2.1⟩

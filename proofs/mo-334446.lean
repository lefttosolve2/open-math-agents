import OMAStatements.S_mo_334446

open Set

theorem OMA.solution : type_of% @OMA.S_mo_334446.main := by
  classical
  intro f₁ f₂ h₂
  constructor
  · rintro ⟨g, h0, h1, hm, hf⟩ S
    exact ⟨g, h0, h1, hm.monotoneOn _, fun x _ => hf x⟩
  · intro h
    let C (S : Finset unitInterval) : Set (unitInterval → unitInterval) :=
      {g | g 0 = 0} ∩ {g | g 1 = 1} ∩
      {g | MonotoneOn g (S : Set unitInterval)} ∩ ⋂ x ∈ S, {g | f₂ (g x) = f₁ x}
    have hC (S : Finset unitInterval) : IsClosed (C S) := by
      refine ((isClosed_eq (continuous_apply 0) continuous_const).inter
        (isClosed_eq (continuous_apply 1) continuous_const)).inter
        isClosed_monotoneOn |>.inter ?_
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_eq (h₂.comp (continuous_apply x)) continuous_const
    have hfinite (Q : Finset (Finset unitInterval)) : (⋂ S ∈ Q, C S).Nonempty := by
      obtain ⟨g, h0, h1, hm, hf⟩ := h (Q.biUnion id)
      refine ⟨g, mem_iInter.mpr fun S => mem_iInter.mpr fun hS => ?_⟩
      have hsub : S ⊆ Q.biUnion id := fun x hx => Finset.mem_biUnion.mpr ⟨S, hS, hx⟩
      exact ⟨⟨⟨h0, h1⟩, hm.mono hsub⟩,
        mem_iInter.mpr fun x => mem_iInter.mpr fun hx => hf x (hsub hx)⟩
    obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty hC hfinite
    have hspec (S : Finset unitInterval) := mem_iInter.mp hg S
    obtain ⟨⟨⟨h0, h1⟩, _⟩, _⟩ := hspec ∅
    refine ⟨g, h0, h1, ?_, ?_⟩
    · intro x y hxy
      exact (hspec {x, y}).1.2 (by simp) (by simp) hxy
    · intro x
      exact mem_iInter.mp (mem_iInter.mp (hspec {x}).2 x) (by simp)

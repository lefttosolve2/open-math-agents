import OMAStatements.S_arxiv_2609_34307

-- Problem: arxiv-2609.34307
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34307.main := by
  intro G V _ _ _ _ _ H χ hfin hper
  obtain ⟨f, hf0, hf⟩ := hper
  obtain ⟨s, hs0, hs1⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfin
  have hex : ∃ i : Fin s.length, (∀ v ∈ s i.castSucc, f v = 0) ∧ ¬ (∀ v ∈ s i.succ, f v = 0) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k : Fin (s.length + 1), ∀ v ∈ s k, f v = 0 := by
      intro k
      induction k using Fin.induction with
      | zero =>
        intro v hv
        have h0 : s 0 = ⊥ := hs0
        rw [h0, Submodule.mem_bot] at hv
        rw [hv, map_zero]
      | succ i ih => exact hcon i ih
    apply hf0
    ext v
    have hl : s (Fin.last s.length) = ⊤ := hs1
    exact hall (Fin.last s.length) v (by rw [hl]; exact Submodule.mem_top)
  obtain ⟨i, hi0, hi1⟩ := hex
  push Not at hi1
  obtain ⟨v0, hv0, hfv0⟩ := hi1
  refine ⟨s, hs0, hs1, i, ?_⟩
  have hker : ((s i.castSucc).comap (s i.succ).subtype).restrictScalars ℂ ≤
      LinearMap.ker (f.comp ((s i.succ).subtype.restrictScalars ℂ)) := by
    intro x hx
    rw [LinearMap.mem_ker]
    exact hi0 x.1 hx
  unfold OMA.S_arxiv_2609_34307.HasPeriod
  refine ⟨(((s i.castSucc).comap (s i.succ).subtype).restrictScalars ℂ).liftQ
    (f.comp ((s i.succ).subtype.restrictScalars ℂ)) hker, ?_, ?_⟩
  · intro h0
    have h1 := LinearMap.congr_fun h0
      (Submodule.Quotient.mk (⟨v0, hv0⟩ : ↥(s i.succ)))
    exact hfv0 h1
  · intro g q
    induction q using Submodule.Quotient.induction_on with
    | _ x => exact hf g x.1

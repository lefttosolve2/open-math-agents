import OMAStatements.S_arxiv_2609_34307

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34307.main := by
  classical
  intro G V _ _ _ _ _ H χ hlength hperiod
  obtain ⟨f, hf, hequiv⟩ := hperiod
  obtain ⟨s, hhead, hlast⟩ := isFiniteLength_iff_exists_compositionSeries.mp hlength
  refine ⟨s, hhead, hlast, ?_⟩
  let vanishes (p : Submodule (MonoidAlgebra ℂ G) V) : Prop :=
    ∀ v ∈ p, f v = 0
  have hzero : vanishes (s 0) := by
    change vanishes s.head
    rw [hhead]
    intro v hv
    rw [(Submodule.mem_bot (MonoidAlgebra ℂ G)).mp hv, map_zero]
  have hnonzero : ¬ vanishes (s (Fin.last s.length)) := by
    change ¬ vanishes s.last
    rw [hlast]
    intro h
    apply hf
    apply LinearMap.ext
    intro v
    simpa only [LinearMap.zero_apply] using h v Submodule.mem_top
  have hstep : ∃ i : Fin s.length, vanishes (s i.castSucc) ∧ ¬ vanishes (s i.succ) := by
    by_contra h
    have hall : ∀ j : Fin (s.length + 1), vanishes (s j) := by
      intro j
      induction j using Fin.induction with
      | zero => exact hzero
      | succ i ih =>
        by_contra hn
        exact h ⟨i, ih, hn⟩
    exact hnonzero (hall (Fin.last s.length))
  obtain ⟨i, hprev, hcurr⟩ := hstep
  refine ⟨i, ?_⟩
  let upper := s i.succ
  let lower := s i.castSucc
  let p := lower.comap upper.subtype
  let restricted := f.comp (upper.subtype.restrictScalars ℂ)
  have hker : p.restrictScalars ℂ ≤ LinearMap.ker restricted := by
    intro x hx
    exact LinearMap.mem_ker.mpr (hprev (x : V) hx)
  let descended : (upper ⧸ p) →ₗ[ℂ] ℂ := (p.restrictScalars ℂ).liftQ restricted hker
  have hdesc (x : upper) : descended (p.mkQ x) = f (x : V) := rfl
  refine ⟨descended, ?_, ?_⟩
  · intro h
    apply hcurr
    intro v hv
    have hval := hdesc (⟨v, hv⟩ : upper)
    rw [h, LinearMap.zero_apply] at hval
    exact hval.symm
  · intro g x
    obtain ⟨v, rfl⟩ := p.mkQ_surjective x
    rw [← p.mkQ.map_smul, hdesc, hdesc]
    exact hequiv g (v : V)

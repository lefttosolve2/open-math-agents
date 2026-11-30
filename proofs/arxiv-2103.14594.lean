import OMAStatements.S_arxiv_2103_14594

-- The statement parses as `∀ t, (Admissible t → ¬ ∃ g ∈ derivedGammaTwo, trace g = t) ↔
-- t ∈ exceptionalTraces`, since `→` binds tighter than `↔`. At t = 1 the left side holds
-- vacuously (every element of the derived subgroup lies in Γ(2), so its trace is even, and
-- 1 is not admissible modulo 2), while 1 is not an exceptional trace.

open OMA.S_arxiv_2103_14594

theorem OMA.P_arxiv_2103_14594.mem_gammaTwo (g : SL) (hg : g ∈ derivedGammaTwo) :
    g ∈ gammaTwo := by
  have hn : gammaTwo.Normal := by
    unfold gammaTwo
    infer_instance
  exact Subgroup.commutator_le_left gammaTwo gammaTwo hg

theorem OMA.P_arxiv_2103_14594.trace_even (g : SL) (hg : g ∈ derivedGammaTwo) :
    ((trace g : ℤ) : ZMod 2) = 0 := by
  have h := OMA.P_arxiv_2103_14594.mem_gammaTwo g hg
  unfold gammaTwo at h
  rw [MonoidHom.mem_ker] at h
  have h0 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) =>
    (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0) h
  have h1 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) =>
    (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1) h
  simp at h0 h1
  unfold trace
  simp [Matrix.trace_fin_two, h0, h1]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2103_14594.main) := by
  intro h
  have h1 := h 1
  have hnot : ¬ (1 : ℤ) ∈ exceptionalTraces := by decide
  apply hnot
  apply h1.1
  intro hadm
  exfalso
  obtain ⟨g, hg, hmod⟩ := hadm 2 (by norm_num)
  have he := OMA.P_arxiv_2103_14594.trace_even g hg
  have hm : ((trace g : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) :=
    (ZMod.intCast_eq_intCast_iff _ _ 2).2 hmod
  rw [he] at hm
  revert hm
  decide

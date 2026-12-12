import OMAStatements.S_arxiv_1901_03787

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03787.main := by
  intro p w hw c top
  refine ⟨fun i => by simp [top, c], ⟨c - w.1, ?_⟩, ?_⟩
  · refine ⟨fun i => ?_, ?_, ?_⟩ <;> (try ext i) <;> have := hw i <;> simp [top, c] <;> omega
  · rintro x hx ⟨m, hm, h1, h2⟩
    refine ⟨c - x.1, fun i => ?_, ?_, ?_⟩ <;> (try ext i) <;> have := hw i <;> have := hx i <;>
      have := hm i <;> have := congrArg (· i) h1 <;> have := congrArg (· i) h2 <;>
      simp [top, c] at * <;> omega

import OMAStatements.S_arxiv_2406_00762

open OMA.S_arxiv_2406_00762

private theorem zeroMild (b : ℂ) :
    MildTrajectory b (0 : Data) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [AbsolutelySummable]
  · intro t ht
    simp [tendsto_const_nhds]
  · intro t ht k
    simp [quadratic]

/-- The zero trajectory is global for Schrödinger and exponentially
stable for heat. Conjecture 1.4 quantifies over the zero initial datum. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2406_00762.main) := by
  intro h
  have hreal : RealData (0 : Data) := by simp [RealData]
  have hsum : AbsolutelySummable (0 : Data) := by simp [AbsolutelySummable]
  have hglobal : GlobalSchrodinger (0 : Data) := ⟨fun _ => 0, zeroMild _⟩
  have hheat : HeatStrongStable (0 : Data) := by
    refine ⟨fun _ => 0, zeroMild _, fun _ _ => hreal, 1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro t ht x
    simp [reconstruct, Real.exp_nonneg]
  exact (h 0 hreal hsum).mp hglobal hheat

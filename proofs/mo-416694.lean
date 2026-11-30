import OMAStatements.S_mo_416694

-- H t 0 - H t 1 goes from -1 to 1 on [0, 1], so by the intermediate value theorem it vanishes
-- somewhere, contradicting injectivity of H t.

theorem OMA.solution : type_of% @OMA.S_mo_416694.main := by
  rintro ⟨H, hc, h0, h1, hinj⟩
  have hφ : ContinuousOn (fun t => H t 0 - H t 1) (Set.Icc 0 1) := (hc 0).sub (hc 1)
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun t => H t 0 - H t 1) 0) ((fun t => H t 0 - H t 1) 1) := by
    simp only [h0, h1]
    norm_num
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc (by norm_num) hφ hmem
  have : H t 0 = H t 1 := by simp only at hzero; linarith
  exact absurd (hinj t ht this) (by decide)

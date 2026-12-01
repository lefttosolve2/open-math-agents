import OMAReductions.R_wpc_smale_6_central_configurations_R1

-- Credit: @dogaozden

open OMA.S_wpc_smale_6_central_configurations

theorem OMA.R_wpc_smale_6_central_configurations_R1.H1_holds : OMA.R_wpc_smale_6_central_configurations_R1.H1 := by
  intro n m _ hn
  refine ⟨({fun i : Fin n => ((i : ℕ) : ℂ)} : Finset (Fin n → ℂ)), fun q hq =>
    ⟨fun i : Fin n => ((i : ℕ) : ℂ), Finset.mem_singleton_self _, ?_⟩⟩
  interval_cases n
  · exact ⟨1, 0, one_ne_zero, fun i => i.elim0⟩
  · refine ⟨1, q 0, one_ne_zero, fun i => ?_⟩
    fin_cases i
    simp
  · have hne : q 1 - q 0 ≠ 0 := by
      intro h
      have := hq.1 (sub_eq_zero.1 h)
      exact absurd this (by decide)
    refine ⟨q 1 - q 0, q 0, hne, fun i => ?_⟩
    fin_cases i
    · simp
    · simp

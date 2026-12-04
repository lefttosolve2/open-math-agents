import OMAStatements.S_mo_155953

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  refine ⟨fun m => ?_, ?_⟩
  · rw [Nat.find_eq_iff]
    exact ⟨Nat.lt_succ_self m, fun n hn => by omega⟩
  · have h : (fun m : ℕ => (((m + 1 : ℕ) : ℝ) - m) / Real.sqrt m) = fun m : ℕ => (Real.sqrt m)⁻¹ := by
      funext m
      push_cast
      ring
    rw [h]
    have h2 : Filter.Tendsto (fun m : ℕ => Real.sqrt m) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp h2

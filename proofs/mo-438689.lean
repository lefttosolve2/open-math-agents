import OMAStatements.S_mo_438689

namespace OMA.S_mo_438689_sol

theorem adm : OMA.S_mo_438689.IsAdmissibleSolution 1 1 1
    (fun t => Real.exp (-t)) (fun _ => 0) (fun t => 1 - Real.exp (-t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    have h : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simp only [mul_neg, mul_one] at this
      exact this
    refine ⟨?_, ?_, ?_⟩
    · simpa using h
    · simpa using hasDerivAt_const t (0 : ℝ)
    · have := (hasDerivAt_const t (1 : ℝ)).sub h
      simp only [zero_sub, neg_neg] at this
      have e : (fun t : ℝ => 1 - Real.exp (-t)) = ((fun _ => (1:ℝ)) - fun t => Real.exp (-t)) := rfl
      rw [e]
      simpa using this
  · intro t ht
    refine ⟨(Real.exp_pos _).le, le_rfl, ?_⟩
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · simp
  · refine Filter.Tendsto.prodMk_nhds Real.tendsto_exp_neg_atTop_nhds_zero
      (Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  · exact integrableOn_exp_neg_Ioi 0
  · simp

end OMA.S_mo_438689_sol

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438689.main) := by
  intro h
  have := h 1 1 1 one_pos one_pos one_pos _ _ _ OMA.S_mo_438689_sol.adm
  rw [integral_exp_neg_Ioi_zero] at this
  simp at this

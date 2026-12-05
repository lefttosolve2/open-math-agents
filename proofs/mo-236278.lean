import OMAStatements.S_mo_236278

namespace OMA.P_mo_236278

theorem solution : type_of% @OMA.S_mo_236278.main := by
  intro t ht C
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 / t)
  refine ⟨n, ?_⟩
  have h1 : max C 0 < (n : ℝ) * t := (div_lt_iff₀ ht).mp hn
  have h2 : ((n : ℝ) + 1) * t + 1 ≤ Real.exp (((n : ℝ) + 1) * t) :=
    Real.add_one_le_exp _
  linarith [le_max_left C 0]

end OMA.P_mo_236278

theorem OMA.solution : type_of% @OMA.S_mo_236278.main :=
  OMA.P_mo_236278.solution

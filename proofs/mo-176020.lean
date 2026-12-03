import OMAStatements.S_mo_176020

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_, ?_⟩, fun u t => ?_, fun x y z => ?_⟩
  · funext i; fin_cases i <;> simp [OMA.S_mo_176020.F]
  · show HasDerivAt (fun u : ℂ => u) 1 0
    exact hasDerivAt_id' 0
  · show HasDerivAt (fun u : ℂ => u * t) t 0
    exact ((hasDerivAt_id' 0).mul_const t).congr_deriv (one_mul t)
  · show HasDerivAt (fun u : ℂ => u * t ^ 2) (t ^ 2) 0
    exact ((hasDerivAt_id' 0).mul_const (t ^ 2)).congr_deriv (one_mul _)
  · simp [OMA.S_mo_176020.F]; ring
  · exact ⟨(z - y) / 2, x - z, (y + z) / 2, by ring, by ring, by ring⟩

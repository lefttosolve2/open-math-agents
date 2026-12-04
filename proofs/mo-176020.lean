import OMAStatements.S_mo_176020

open OMA.S_mo_176020

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [F]
  · have h : (fun u => F u t 0) = fun u => u := by funext u; simp [F]
    rw [h]; exact hasDerivAt_id' 0
  · have h : (fun u => F u t 1) = fun u => u * t := by funext u; simp [F]
    rw [h]; simpa using (hasDerivAt_id' (0:ℂ)).mul_const t
  · have h : (fun u => F u t 2) = fun u => u * t^2 := by funext u; simp [F]
    rw [h]; simpa using (hasDerivAt_id' (0:ℂ)).mul_const (t^2)
  · intro u t; simp [F]; ring
  · intro x y z
    exact ⟨(z-y)/2, x - z, (z+y)/2, by ring, by ring, by ring⟩

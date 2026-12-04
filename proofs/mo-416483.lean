import OMAStatements.S_mo_416483

open OMA.S_mo_416483

theorem OMA.solution : type_of% @OMA.S_mo_416483.main := by
  refine ⟨fun _ => -1, ⟨1, ?_⟩, ⟨1, by norm_num, ?_⟩, ?_⟩
  · intro x hx
    norm_num
  · intro x hx
    norm_num
  · rintro ⟨G, hG⟩
    have hzero := hG (fun _ => 0) contDiff_const rfl rfl
    have hsin := hG Real.sin Real.contDiff_sin Real.sin_zero Real.sin_pi
    have hforcing :
        dirichletOperator (fun _ => -1) Real.sin =
          dirichletOperator (fun _ => -1) (fun _ => 0) := by
      funext x
      simp [dirichletOperator, Real.deriv_sin, Real.deriv_cos]
    rw [hforcing] at hsin
    have hpos : 0 < Real.pi / 2 := by linarith [Real.pi_pos]
    have hlt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
    let x : Interval := ⟨Real.pi / 2, hpos, hlt⟩
    exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt))
      (congrFun (hsin.symm.trans hzero) x)

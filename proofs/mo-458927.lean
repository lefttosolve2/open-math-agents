import OMAStatements.S_mo_458927

namespace OMA.P_mo_458927

open OMA.S_mo_458927

theorem solution : type_of% @OMA.S_mo_458927.main := by
  rintro ⟨bound, h0, hbound⟩
  let b : ℝ → ℝ → Set ℝ := fun _ _ => Set.univ
  let Y0 : Set ℝ := {0}
  let Y1 : ℝ → ℝ := fun _ => 0
  let Y2 : ℝ → ℝ := fun t => t
  have h1 : Solves b Y0 Y1 := by
    refine ⟨Set.mem_singleton 0, fun t _ => ⟨differentiableAt_const 0, trivial⟩⟩
  have h2 : Solves b Y0 Y2 := by
    refine ⟨Set.mem_singleton 0, fun t _ => ⟨differentiableAt_id, trivial⟩⟩
  have hdist := hbound b b Y0 Y0 Y1 Y2 h1 h2 1 0 zero_le_one le_rfl
    (fun _ _ => by rw [Metric.hausdorffDist_self_zero])
  rw [Metric.hausdorffDist_self_zero, show dist (Y1 0) (Y2 0) = 0 by simp [Y1, Y2],
    h0 1 zero_le_one] at hdist
  have h01 : dist (Y1 1) (Y2 1) = 1 := by simp [Y1, Y2]
  linarith

end OMA.P_mo_458927

theorem OMA.solution : type_of% @OMA.S_mo_458927.main :=
  OMA.P_mo_458927.solution

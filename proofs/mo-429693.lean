import OMAStatements.S_mo_429693

open OMA.S_mo_429693

theorem OMA.solution : type_of% @OMA.S_mo_429693.main := by
  let A : Mat := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let P : V ≃L[ℝ] V :=
    { toFun := fun f => ![f 0 + D (f 1), f 1]
      invFun := fun f => ![f 0 - D (f 1), f 1]
      left_inv := by
        intro f
        funext i
        fin_cases i
        · change f 0 + D (f 1) - D (f 1) = f 0
          exact add_sub_cancel_right _ _
        · rfl
      right_inv := by
        intro f
        funext i
        fin_cases i
        · change f 0 - D (f 1) + D (f 1) = f 0
          exact sub_add_cancel _ _
        · rfl
      map_add' := by
        intro f g
        funext i
        fin_cases i
        · change f 0 + g 0 + D (f 1 + g 1) =
            f 0 + D (f 1) + (g 0 + D (g 1))
          rw [map_add]
          abel
        · rfl
      map_smul' := by
        intro c f
        funext i
        fin_cases i
        · change c • f 0 + D (c • f 1) = c • (f 0 + D (f 1))
          rw [map_smul, smul_add]
        · rfl
      continuous_toFun := by
        apply continuous_pi
        intro i
        fin_cases i
        · change Continuous (fun f : V => f 0 + D (f 1))
          exact (continuous_apply 0).add (D.continuous.comp (continuous_apply 1))
        · exact continuous_apply 1
      continuous_invFun := by
        apply continuous_pi
        intro i
        fin_cases i
        · change Continuous (fun f : V => f 0 - D (f 1))
          exact (continuous_apply 0).sub (D.continuous.comp (continuous_apply 1))
        · exact continuous_apply 1 }
  refine ⟨A, ?_, ?_, P, ?_⟩
  · intro h
    have hv := congrFun (congrFun h 0) 1
    norm_num [A] at hv
  · rw [Matrix.det_fin_two]
    simp [A]
  · intro f
    funext i
    fin_cases i
    · change f 0 + D (f 1) = act A f 0
      simp [act, A]
    · change f 1 = act A f 1
      simp [act, A]

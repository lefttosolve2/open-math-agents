import OMAStatements.S_mo_332826

theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  let c : ℝ := f 0 + 1
  refine ⟨fun _ => c, ?_, fun x => ?_⟩
  · intro h
    have h0 := congr_fun h 0
    dsimp only [c] at h0
    linarith
  · have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin 3) => c) = fun _ => 0 := by
      funext y
      exact gradient_const (𝕜 := ℝ) (x := y) c
    rw [hgrad]
    refine ⟨by simp, ?_⟩
    unfold VectorField.lieBracket
    simp [fderiv_const]

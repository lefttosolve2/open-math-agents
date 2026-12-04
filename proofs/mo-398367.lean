import OMAStatements.S_mo_398367

open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_398367.main := by
  classical
  intro E _ _ X hX x₀ _ m hm
  let V := Set.range (fun x : X => (x:E) - x₀)
  let d := Module.finrank ℝ (Submodule.span ℝ V)
  obtain ⟨a, ha, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ V
  choose q hq using ha
  let p : Fin (d+3) → X := Fin.addCases q (fun _ : Fin 3 => x₀)
  refine ⟨d+3, by omega, p, ?_⟩
  suffices {x : X | ∃ y : X, y ≠ x ∧ ∀ i, dist x (p i) = dist y (p i)} = ∅ by rw [this]; exact m.empty
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨y, hy, h⟩
  have hdist (z : X) (hz : dist x z = dist y z) :
      ‖(x:E)‖^2 - 2*⟪(x:E), (z:E)⟫ = ‖(y:E)‖^2 - 2*⟪(y:E), (z:E)⟫ := by
    change dist (x:E) (z:E) = dist (y:E) (z:E) at hz
    have t := congrArg (fun v : ℝ => v^2) hz
    simp only [dist_eq_norm, norm_sub_sq_real] at t
    linarith
  have hb := hdist x₀ (by simpa [p] using h (Fin.natAdd d (0 : Fin 3)))
  let T := (innerSL ℝ ((x:E) - y)).toLinearMap
  have hv : Submodule.span ℝ V ≤ LinearMap.ker T := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change ⟪(x:E) - y, a i⟫ = 0
    rw [← hq i, inner_sub_right, inner_sub_left, inner_sub_left]
    have hi := hdist (q i) (by simpa [p] using h (Fin.castAdd 3 i))
    linarith
  have gen (z : X) : (z:E) - x₀ ∈ Submodule.span ℝ V := Submodule.subset_span ⟨z,rfl⟩
  have mem := (Submodule.span ℝ V).sub_mem (gen x) (gen y)
  rw [sub_sub_sub_cancel_right] at mem
  have eq : ⟪(x:E) - y, (x:E) - y⟫ = 0 := hv mem
  exact hy (Subtype.ext (sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℝ)).mp eq)).symm)

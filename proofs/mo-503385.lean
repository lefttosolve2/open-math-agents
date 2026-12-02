import OMAStatements.S_mo_503385

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_503385.main := by
  intro 𝕜 _ E _ _ x l hw hn
  have h1 : Tendsto (fun n => RCLike.re (inner 𝕜 l (x n))) atTop
      (𝓝 (RCLike.re (inner 𝕜 l l))) := by
    have h := hw (innerSL 𝕜 l)
    simp only [innerSL_apply_apply] at h
    exact (RCLike.continuous_re.tendsto _).comp h
  have h3 : Tendsto (fun n => ‖x n‖ ^ 2 - 2 * RCLike.re (inner 𝕜 l (x n)) + ‖l‖ ^ 2) atTop
      (𝓝 (‖l‖ ^ 2 - 2 * RCLike.re (inner 𝕜 l l) + ‖l‖ ^ 2)) :=
    ((hn.pow 2).sub (h1.const_mul 2)).add tendsto_const_nhds
  have h4 : ‖l‖ ^ 2 - 2 * RCLike.re (inner 𝕜 l l) + ‖l‖ ^ 2 = 0 := by
    rw [inner_self_eq_norm_sq (𝕜 := 𝕜) l]
    ring
  rw [h4] at h3
  have h5 : (fun n => ‖x n‖ ^ 2 - 2 * RCLike.re (inner 𝕜 l (x n)) + ‖l‖ ^ 2)
      = fun n => ‖x n - l‖ ^ 2 := by
    funext n
    rw [norm_sub_sq (𝕜 := 𝕜) (x n) l, inner_re_symm (𝕜 := 𝕜) (x n) l]
  rw [h5] at h3
  have h6 := (Real.continuous_sqrt.tendsto 0).comp h3
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h6

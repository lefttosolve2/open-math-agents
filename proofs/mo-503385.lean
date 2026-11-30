import OMAStatements.S_mo_503385

theorem OMA.solution : type_of% @OMA.S_mo_503385.main := by
  intro 𝕜 _ E _ _ x l hw hn
  have h1 : Filter.Tendsto (fun n => RCLike.re (inner 𝕜 l (x n))) Filter.atTop
      (nhds (RCLike.re (inner 𝕜 l l))) :=
    (RCLike.continuous_re.tendsto _).comp (by simpa using hw (innerSL 𝕜 l))
  have h2 : Filter.Tendsto (fun n => ‖x n - l‖ ^ 2) Filter.atTop (nhds 0) := by
    have e : ∀ n, ‖x n - l‖ ^ 2 = ‖x n‖ ^ 2 - 2 * RCLike.re (inner 𝕜 l (x n)) + ‖l‖ ^ 2 := by
      intro n; rw [@norm_sub_sq 𝕜, inner_re_symm]
    simp only [e]
    have hl : RCLike.re (inner 𝕜 l l) = ‖l‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hl] at h1
    have := ((hn.pow 2).sub (h1.const_mul 2)).add (tendsto_const_nhds (x := ‖l‖ ^ 2))
    convert this using 2; ring
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_zero] at h3
  convert h3 using 2 with n
  rw [Real.sqrt_sq (norm_nonneg _)]

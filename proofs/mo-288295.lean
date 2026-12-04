import OMAStatements.S_mo_288295

open Matrix OMA.S_mo_288295

theorem OMA.solution : type_of% @OMA.S_mo_288295.main := by
  intro d x hx
  let r := dist (x 0) (x 1)
  have hr : 0 < r := dist_pos.2 hx
  have hdet (t : ℝ) : (gaussKernel x t).det = 1 - Real.exp ((-2 * r^2) * t) := by
    have hnorm : ‖x 1 - x 0‖ = ‖x 0 - x 1‖ := norm_sub_rev _ _
    simp [gaussKernel, det_fin_two, hnorm, r, dist_eq_norm, ← Real.exp_add]
    congr 1
    ring
  have hf : (fun t : ℝ ↦ (gaussKernel x t).det) = fun t ↦ 1 - Real.exp ((-2 * r^2) * t) :=
    funext hdet
  have hD : HasDerivAt (fun t : ℝ ↦ (gaussKernel x t).det) (2 * r^2) 0 := by
    rw [hf]
    have he := (hasDerivAt_id (0 : ℝ)).const_mul (-2 * r^2)
    have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub he.exp
    change HasDerivAt ((fun _ : ℝ ↦ (1 : ℝ)) - fun t ↦ Real.exp ((-2 * r^2) * t)) _ _
    simpa using hd
  refine ⟨?_, fun k hk ↦ ?_⟩
  · change iteratedDeriv 1 _ 0 ≠ 0
    rw [iteratedDeriv_one, hD.deriv]
    positivity
  · by_contra! hlt
    have hk0 : k = 0 := by omega
    subst k
    change iteratedDeriv 0 _ 0 ≠ 0 at hk
    simp [hf] at hk

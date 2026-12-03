import OMAStatements.S_mo_503383

open NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_503383.main := by
  intro A _ _ _ X Y
  let a := fun t : ℝ => exp (t • X)
  let b := fun t : ℝ => exp (t • Y)
  let c := fun t : ℝ => exp (t • (-X))
  let d := fun t : ℝ => exp (t • (-Y))
  let da := fun t => a t * X
  let db := fun t => b t * Y
  let dc := fun t => c t * (-X)
  let dd := fun t => d t * (-Y)
  have ha (t : ℝ) : HasDerivAt a (da t) t := hasDerivAt_exp_smul_const X t
  have hb (t : ℝ) : HasDerivAt b (db t) t := hasDerivAt_exp_smul_const Y t
  have hc (t : ℝ) : HasDerivAt c (dc t) t := hasDerivAt_exp_smul_const (-X) t
  have hd (t : ℝ) : HasDerivAt d (dd t) t := hasDerivAt_exp_smul_const (-Y) t
  let F := fun t => a t*b t*c t*d t
  let F' := fun t =>
    (((da t*b t+a t*db t)*c t+(a t*b t)*dc t)*d t)+(a t*b t*c t)*dd t
  have hf (t : ℝ) : deriv F t = F' t := (((ha t).mul (hb t)).mul (hc t) |>.mul (hd t)).deriv
  have hFF : deriv F = F' := funext hf
  have hda := (ha 0).mul_const X
  have hdb := (hb 0).mul_const Y
  have hdc := (hc 0).mul_const (-X)
  have hdd := (hd 0).mul_const (-Y)
  have h₁ := (((hda.mul (hb 0)).add ((ha 0).mul hdb)).mul (hc 0)).add
    (((ha 0).mul (hb 0)).mul hdc)
  have h₂ := (h₁.mul (hd 0)).add ((((ha 0).mul (hb 0)).mul (hc 0)).mul hdd)
  have hddF := h₂.deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hF : (fun t : ℝ => exp (t • X) * exp (t • Y) * exp ((-t) • X) *
      exp ((-t) • Y)) = F := by
    funext t
    simp [F,a,b,c,d,neg_smul,smul_neg]
  rw [hF]
  change deriv (deriv F) 0 = _
  rw [hFF]
  change deriv F' 0 = _ at hddF
  rw [hddF]
  simp [da,db,dc,dd,a,b,c,d,Algebra.smul_def]
  <;> noncomm_ring
  norm_num [Algebra.smul_def]
  rw [show (algebraMap ℝ A) 2 = 2 by exact map_ofNat _ 2]

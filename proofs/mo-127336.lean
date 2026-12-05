import OMAStatements.S_mo_127336

open OMA.S_mo_127336

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_127336.main) := by
  intro H
  let U : Set ℝ := Set.Ioi 0
  let f : ℝ → ℝ := fun x => x ^ 2
  let z : ℂ := 1 + Complex.I
  have hf : Set.MapsTo f U U := by
    intro x hx
    exact pow_pos (show 0 < x from hx) 2
  have hg : Set.MapsTo Real.sqrt U U := by
    intro x hx
    exact Real.sqrt_pos.2 hx
  have hgf : Set.LeftInvOn Real.sqrt f U := by
    intro x hx
    exact Real.sqrt_sq (le_of_lt (show 0 < x from hx))
  have hfg : Set.LeftInvOn f Real.sqrt U := by
    intro x hx
    exact Real.sq_sqrt (le_of_lt (show 0 < x from hx))
  have hfs : ContDiffOn ℝ ⊤ f U := (contDiff_id.pow 2).contDiffOn
  have hgs : ContDiffOn ℝ ⊤ Real.sqrt U := by
    intro x hx
    exact (Real.contDiffAt_sqrt (ne_of_gt (show 0 < x from hx))).contDiffWithinAt
  have hz : z.re ∈ U := by
    norm_num [z, U, Complex.add_re]
  have h := H U U isOpen_Ioi isOpen_Ioi f Real.sqrt hf hg hgf hfg hfs hgs z hz
  have hf' (x : ℝ) : deriv f x = 2 * x := by
    simpa [f] using ((hasDerivAt_id x).pow 2).deriv
  let D := deriv (tangentChange f) z
  have hD : HasDerivAt (tangentChange f) D z := h.hasDerivAt
  have h₁ : HasDerivAt (fun t : ℝ => tangentChange f (z + (t : ℂ))) D 0 := by
    have hcomp : HasDerivAt (fun t : ℂ => tangentChange f (z + t)) D 0 := by
      have hout : HasDerivAt (tangentChange f) D (z + (0 : ℂ)) := by
        simpa using hD
      simpa [Function.comp_def] using
        hout.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add z)
    exact (HasDerivAt.comp_ofReal (z := 0) (by simpa only [Complex.ofReal_zero] using hcomp))
  have h₂ : HasDerivAt (fun t : ℝ => tangentChange f (z + Complex.I * (t : ℂ)))
      (D * Complex.I) 0 := by
    have hcomp : HasDerivAt (fun t : ℂ => tangentChange f (z + Complex.I * t))
        (D * Complex.I) 0 := by
      have hout : HasDerivAt (tangentChange f) D (z + Complex.I * (0 : ℂ)) := by
        simpa using hD
      simpa [Function.comp_def] using
        hout.comp (0 : ℂ) (((hasDerivAt_id (0 : ℂ)).const_mul Complex.I).const_add z)
    exact (HasDerivAt.comp_ofReal (z := 0) (by simpa only [Complex.ofReal_zero] using hcomp))
  have e₁ : (fun t : ℝ => tangentChange f (z + (t : ℂ))) =
      fun t : ℝ => (1 + (t : ℂ)) ^ 2 + Complex.I * (2 * (1 + (t : ℂ))) := by
    funext t
    simp [tangentChange, f, hf', z, Complex.add_re, Complex.add_im]
  have e₂ : (fun t : ℝ => tangentChange f (z + Complex.I * (t : ℂ))) =
      fun t : ℝ => 1 + Complex.I * (2 * (1 + (t : ℂ))) := by
    funext t
    simp [tangentChange, f, hf', z, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
  have hlin := (hasDerivAt_id (0 : ℂ)).const_add 1
  have k₁ : HasDerivAt (fun t : ℝ =>
      (1 + (t : ℂ)) ^ 2 + Complex.I * (2 * (1 + (t : ℂ)))) (2 + 2 * Complex.I) 0 := by
    have hcomp : HasDerivAt (fun t : ℂ => (1 + t) ^ 2 + Complex.I * (2 * (1 + t)))
        (2 + 2 * Complex.I) 0 := by
      simpa [id, mul_comm, mul_left_comm, mul_assoc] using
        (hlin.fun_pow 2).fun_add ((hlin.const_mul 2).const_mul Complex.I)
    exact (HasDerivAt.comp_ofReal (z := 0) (by simpa only [Complex.ofReal_zero] using hcomp))
  have k₂ : HasDerivAt (fun t : ℝ =>
      1 + Complex.I * (2 * (1 + (t : ℂ)))) (2 * Complex.I) 0 := by
    have hcomp : HasDerivAt (fun t : ℂ => 1 + Complex.I * (2 * (1 + t)))
        (2 * Complex.I) 0 := by
      simpa [id, mul_comm, mul_left_comm, mul_assoc] using
        ((hlin.const_mul 2).const_mul Complex.I).const_add 1
    exact (HasDerivAt.comp_ofReal (z := 0) (by simpa only [Complex.ofReal_zero] using hcomp))
  rw [e₁] at h₁
  rw [e₂] at h₂
  have q₁ := h₁.unique k₁
  have q₂ := h₂.unique k₂
  rw [q₁] at q₂
  have qr := congrArg Complex.re q₂
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at qr

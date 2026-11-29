import OMAStatements.S_arxiv_2512_05786

open Complex OMA.S_arxiv_2512_05786

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2512_05786.main) := by
  intro claim
  let X : ℂ → ℂ := fun z => I * ((z - 1)^4 - 1)
  let p : ℂ := 1 + I
  have derivX (z : ℂ) : HasDerivAt X (I * (4 * (z - 1)^3)) z := by
    dsimp [X]
    simpa [Function.comp_def, id_def] using (((((hasDerivAt_id z).sub_const 1).pow 4).sub_const 1).const_mul I)
  have Xzero : X 0 = 0 := by norm_num [X]
  have d0 := ((derivX 0).hasFDerivAt.restrictScalars ℝ).fderiv
  have reg : Function.Bijective (fderiv ℝ X 0) := by
    rw [d0]
    change Function.Bijective (fun w : ℂ => w * (I * (4 * (0 - 1)^3)))
    have hn : I * (4 * ((0 : ℂ) - 1)^3) ≠ 0 := by norm_num
    exact ⟨fun _ _ h => mul_right_cancel₀ hn h, fun w => ⟨_, div_mul_cancel₀ w hn⟩⟩
  have rev (z : ℂ) : X (star z) = -star (X z) := by
    simp [X, star_sub, star_mul, star_pow, mul_comm]
  have ana : AnalyticOnNhd ℝ X Set.univ := by
    intro z _
    dsimp [X]
    fun_prop
  obtain ⟨V, h, H, _, hb, ha, hr, hH, eq⟩ :=
    claim Set.univ X isOpen_univ (Set.mem_univ _) (by simp) ana Xzero reg (fun z _ => rev z)
  have A := ha p (Set.mem_univ _)
  have B := hH (h p) (hb.mapsTo (Set.mem_univ _))
  have vz : X p = 0 := by simp [X, p, add_sub_cancel_left, I_pow_four]
  have dp : HasDerivAt X 4 p := by
    convert derivX p using 1
    simp only [p, add_sub_cancel_left, I_pow_three]
    linear_combination 4 * I_mul_I
  have dX := dp.hasFDerivAt.restrictScalars ℝ
  have left := A.fderiv.differentiableAt.hasFDerivAt.clm_apply dX
  have right (v : ℂ) := ((B.fderiv.differentiableAt.hasFDerivAt.clm_apply
    (hasFDerivAt_const v (h p))).comp p A.differentiableAt.hasFDerivAt)
  have eqR : (fun z => ((fderiv ℝ h z) (X z)).re) =
      (fun z => (fderiv ℝ H (h z)) I) := funext (fun z => (eq z (Set.mem_univ _)).1)
  have eqI : (fun z => ((fderiv ℝ h z) (X z)).im) =
      (fun z => -(fderiv ℝ H (h z)) 1) := funext (fun z => (eq z (Set.mem_univ _)).2)
  have lr := (reCLM.hasFDerivAt.comp p left)
  have li := (imCLM.hasFDerivAt.comp p left)
  rw [show reCLM ∘ (fun z => (fderiv ℝ h z) (X z)) = _ from eqR] at lr
  rw [show imCLM ∘ (fun z => (fderiv ℝ h z) (X z)) = _ from eqI] at li
  obtain ⟨a, he⟩ := (hr p (Set.mem_univ _)).2 1
  obtain ⟨b, hi⟩ := (hr p (Set.mem_univ _)).2 I
  have r := DFunLike.congr_fun (lr.unique (right I)) a
  have i := DFunLike.congr_fun (li.unique (right 1).neg) b
  simp [vz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRight_apply, ← nsmul_eq_mul', he, hi] at r i
  have mul_four (c : ℂ) : c * 4 = (4 : ℕ) • c := by
    change c * 4 = (4 : ℕ) • c
    simp [nsmul_eq_mul, mul_comm]
  rw [mul_four, map_nsmul, he] at r
  rw [mul_four, map_nsmul, hi] at i
  norm_num at r i
  have symm := (B.contDiffAt (n := 2)).isSymmSndFDerivAt (by norm_num) (1 : ℂ) I
  linarith

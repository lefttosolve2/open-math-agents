import OMAStatements.S_mo_141051

-- Problem: Moments of Matrix Gamma distribution
-- Upstream: formal-conjectures statements/mo-141051.lean:0 (declaration OMA.S_mo_141051.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_141051
open scoped Topology

private lemma hasDerivAt_quad (β a b d t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - β * b * s + β ^ 2 / 4 * (b ^ 2 - a * d) * s ^ 2)
      (-β * b + β ^ 2 / 2 * (b ^ 2 - a * d) * t) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - β * b * s) (0 - β * b * 1) t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (β * b))
  have h2 : HasDerivAt (fun s : ℝ => β ^ 2 / 4 * (b ^ 2 - a * d) * s ^ 2)
      (β ^ 2 / 4 * (b ^ 2 - a * d) * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul _
  exact (h1.add h2).congr_deriv (by ring)

private lemma hasDerivAt_neg_mul_log_quad (α β a b d : ℝ) :
    HasDerivAt
      (fun t => -α * Real.log (1 - β * b * t + β ^ 2 / 4 * (b ^ 2 - a * d) * t ^ 2))
      (α * β * b) 0 := by
  have hq := hasDerivAt_quad β a b d 0
  have hq0 : (1 - β * b * 0 + β ^ 2 / 4 * (b ^ 2 - a * d) * (0 : ℝ) ^ 2) ≠ 0 := by norm_num
  have hmul := (hq.log hq0).const_mul (-α)
  exact hmul.congr_deriv (by ring)

private lemma deriv_neg_mul_log_quad_eventuallyEq (α β a b d : ℝ) :
    deriv (fun t => -α * Real.log (1 - β * b * t + β ^ 2 / 4 * (b ^ 2 - a * d) * t ^ 2)) =ᶠ[𝓝 0]
      fun t => -α * ((-β * b + β ^ 2 / 2 * (b ^ 2 - a * d) * t) /
        (1 - β * b * t + β ^ 2 / 4 * (b ^ 2 - a * d) * t ^ 2)) := by
  let q : ℝ → ℝ := fun t => 1 - β * b * t + β ^ 2 / 4 * (b ^ 2 - a * d) * t ^ 2
  have hq_cont : Continuous q := by fun_prop
  have hq_ne : ∀ᶠ t in 𝓝 (0 : ℝ), q t ≠ 0 := by
    have h0 : q 0 ≠ 0 := by simp [q]
    exact hq_cont.continuousAt.eventually_ne h0
  filter_upwards [hq_ne] with t ht
  exact (((hasDerivAt_quad β a b d t).log ht).const_mul (-α)).deriv

private lemma hasDerivAt_deriv_neg_mul_log_quad (α β a b d : ℝ) :
    HasDerivAt
      (fun t => -α * ((-β * b + β ^ 2 / 2 * (b ^ 2 - a * d) * t) /
        (1 - β * b * t + β ^ 2 / 4 * (b ^ 2 - a * d) * t ^ 2)))
      (α * β ^ 2 / 2 * (a * d + b ^ 2)) 0 := by
  have hu : HasDerivAt (fun t : ℝ => -β * b + β ^ 2 / 2 * (b ^ 2 - a * d) * t)
      (β ^ 2 / 2 * (b ^ 2 - a * d)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (-β * b)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (β ^ 2 / 2 * (b ^ 2 - a * d)))
    exact h.congr_deriv (by ring)
  have hq := hasDerivAt_quad β a b d 0
  have hq0 : (1 - β * b * 0 + β ^ 2 / 4 * (b ^ 2 - a * d) * (0 : ℝ) ^ 2) ≠ 0 := by norm_num
  have hdiv := (hu.div hq hq0).const_mul (-α)
  exact hdiv.congr_deriv (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_141051.main := by
  intro p _ α β S _ _ hS μ hμ hMG i j
  let c : Fin 2 → Fin p := ![i, j]
  let T : Mat 2 := ![![0, (1 : ℝ) / 2], ![(1 : ℝ) / 2, 0]]
  have hT_symm : T.IsSymm := by
    ext r s
    fin_cases r <;> fin_cases s <;> rfl
  have hprobe_eq : probe c T = fun A : PD p => A.val i j := by
    funext A
    have hA_symm : A.val j i = A.val i j := by
      have hH := A.prop.isHermitian
      have := congrFun (congrFun hH i) j
      simpa [Matrix.conjTranspose_apply, Matrix.of_apply] using this
    simp only [probe, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp [Fin.sum_univ_two, c, T, hA_symm]
    ring
  have hS_symm : S j i = S i j := by
    have hH := hS.isHermitian
    have := congrFun (congrFun hH i) j
    simpa [Matrix.conjTranspose_apply] using this
  rcases hMG 2 c T hT_symm with ⟨h0_int, hcgf_eq⟩
  rw [hprobe_eq] at h0_int hcgf_eq
  let g : ℝ → ℝ := fun t =>
    -α * Real.log (1 - β * S i j * t + β ^ 2 / 4 * (S i j ^ 2 - S i i * S j j) * t ^ 2)
  have hdet_eq : ∀ t : ℝ,
      (1 - (β * t) • (S.submatrix c c * T)).det =
        1 - β * S i j * t + β ^ 2 / 4 * (S i j ^ 2 - S i i * S j j) * t ^ 2 := by
    intro t
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp [Fin.sum_univ_two, c, T, hS_symm]
    ring
  have hcgf_g : cgf (fun A : PD p => A.val i j) μ =ᶠ[𝓝 0] g := by
    filter_upwards [hcgf_eq] with t ht
    rw [ht]
    simp only [g, hdet_eq]
  have hmean : deriv (cgf (fun A : PD p => A.val i j) μ) 0 = ∫ A, A.val i j ∂μ := by
    simpa using deriv_cgf_zero h0_int
  constructor
  · rw [← hmean, hcgf_g.deriv_eq]
    exact (hasDerivAt_neg_mul_log_quad α β (S i i) (S i j) (S j j)).deriv
  · have hX_meas : AEMeasurable (fun A : PD p => A.val i j) μ :=
      (memLp_of_mem_interior_integrableExpSet h0_int 1).aestronglyMeasurable.aemeasurable
    have hvar : iteratedDeriv 2 (cgf (fun A : PD p => A.val i j) μ) 0 =
        variance (fun A : PD p => A.val i j) μ := by
      rw [variance_eq_integral hX_meas, iteratedDeriv_two_cgf_eq_integral h0_int, hmean]
      simp [mgf_zero]
    rw [← hvar, iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv_eq : deriv (cgf (fun A : PD p => A.val i j) μ) =ᶠ[𝓝 0] deriv g :=
      hcgf_g.deriv
    have hderiv_all := hderiv_eq.trans
      (deriv_neg_mul_log_quad_eventuallyEq α β (S i i) (S i j) (S j j))
    rw [hderiv_all.deriv_eq]
    exact (hasDerivAt_deriv_neg_mul_log_quad α β (S i i) (S i j) (S j j)).deriv

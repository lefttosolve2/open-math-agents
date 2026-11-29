import OMAStatements.S_mo_149073

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_149073.main := by
  intro a b k hb hk
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![a, b; -((k : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) / b, -a]
  set θ : ℝ := (k : ℝ) * Real.pi
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ : θ ≠ 0 := mul_ne_zero (ne_of_gt hk_pos) Real.pi_ne_zero
  have hM2 : M * M = -(θ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, θ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hb] <;> ring
  let φ : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun z => z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (z.im / θ) • M
      map_one' := by simp
      map_mul' := fun z w => by
        simp only [Complex.mul_re, Complex.mul_im, add_mul, mul_add, smul_mul_assoc,
          mul_smul_comm, smul_add, one_mul, mul_one, hM2, smul_smul]
        have h1 : (z.re * w.re - z.im * w.im : ℝ) =
            w.re * z.re + w.im / θ * (z.im / θ * -(θ ^ 2)) := by
          field_simp [hθ]; ring
        have h2 : ((z.re * w.im + z.im * w.re) / θ : ℝ) =
            w.re * (z.im / θ) + w.im / θ * z.re := by
          field_simp [hθ]; ring
        rw [h1, h2, add_smul, add_smul]
        abel
      map_zero' := by simp
      map_add' := fun z w => by
        simp only [Complex.add_re, Complex.add_im, add_div, add_smul]
        abel
      commutes' := fun r => by
        simp [Algebra.algebraMap_eq_smul_one] }
  have hφ_cont : Continuous φ :=
    (Complex.continuous_re.smul continuous_const).add
      ((Complex.continuous_im.div_const θ).smul continuous_const)
  let z : ℂ := (θ : ℂ) * Complex.I
  have hφ_z : φ z = M := by
    simp [φ, z, hθ]
  have hsum_ℂ : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (NormedSpace.exp z) :=
    NormedSpace.expSeries_div_hasSum_exp z
  have hsum_M : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n) (φ (NormedSpace.exp z)) := by
    have h := hsum_ℂ.map φ.toAddMonoidHom hφ_cont
    refine h.congr_fun fun n => ?_
    change (n.factorial : ℝ)⁻¹ • M ^ n = φ (z ^ n / (n.factorial : ℂ))
    have hdiv : z ^ n / (n.factorial : ℂ) = (n.factorial : ℝ)⁻¹ • z ^ n := by
      rw [Complex.real_smul, div_eq_inv_mul]
      push_cast
      rfl
    rw [hdiv, map_smul, map_pow, hφ_z]
  have hexp_M : NormedSpace.exp M = φ (NormedSpace.exp z) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact hsum_M.tsum_eq
  have hexp_z : NormedSpace.exp z = (-1 : ℂ) ^ k := by
    rw [← Complex.exp_eq_exp_ℂ]
    have hz : z = (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      simp [z, θ, mul_assoc]
    rw [hz, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hexp_M, hexp_z]
  have hcast : (-1 : ℂ) ^ k = algebraMap ℝ ℂ ((-1 : ℝ) ^ k) := by
    simp
  rw [hcast, φ.commutes, Algebra.algebraMap_eq_smul_one]

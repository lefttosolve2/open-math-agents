import OMAStatements.S_mo_339106

open MeasureTheory Real OMA.S_mo_339106

theorem OMA.solution : type_of% @OMA.S_mo_339106.main := by
  intro Ω _ μ _ X α hα0 _ hX hexp k hk b
  let h (y : ℝ) : ℝ := -11 / 6 + 3 * exp y - 3 / 2 * exp y ^ 2 + 1 / 3 * exp y ^ 3 - y
  have hd (x : ℝ) : HasDerivAt h ((exp x - 1) ^ 3) x := by
    have e := hasDerivAt_exp x
    refine (((((e.const_mul 3).const_add (-11 / 6)).sub ((e.pow 2).const_mul (3 / 2))).add
      ((e.pow 3).const_mul (1 / 3))).sub (hasDerivAt_id' x)).congr_deriv ?_
    norm_num; ring
  have hdiff : Differentiable ℝ h := fun x => (hd x).differentiableAt
  have hkey (t : ℝ) : 0 ≤ h t := by
    have h0 : h 0 = 0 := by norm_num [h]
    rcases le_total 0 t with ht | ht
    · have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx => by
          rw [(hd x).deriv]; simp only [interior_Ici, Set.mem_Ioi] at hx; exact pow_nonneg (by linarith [add_one_le_exp x]) 3
      linarith [hm Set.self_mem_Ici ht ht]
    · have ha := antitoneOn_of_deriv_nonpos (convex_Iic 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx => by
          rw [(hd x).deriv]; simp only [interior_Iic, Set.mem_Iio] at hx
          exact Odd.pow_nonpos ⟨1, by norm_num⟩ (by linarith [exp_lt_exp.mpr hx, exp_zero])
      linarith [ha ht Set.self_mem_Iic ht]
  let g1 (ω : Ω) := 3 * exp (-b) * exp ((k : ℝ) * α * X ω)
  let g2 (ω : Ω) := (3 / 2) * exp (-b) ^ 2 * exp (((2 * k : ℕ) : ℝ) * α * X ω)
  let g3 (ω : Ω) := (1 / 3) * exp (-b) ^ 3 * exp (((3 * k : ℕ) : ℝ) * α * X ω)
  have i0 : Integrable (fun _ : Ω => b - 11 / 6) μ := integrable_const _
  have i1 : Integrable g1 μ := (hexp k).const_mul _
  have i2 : Integrable g2 μ := (hexp (2 * k)).const_mul _
  have i3 : Integrable g3 μ := (hexp (3 * k)).const_mul _
  have hpt (ω : Ω) : (k : ℝ) * α * X ω ≤ b - 11 / 6 + g1 ω - g2 ω + g3 ω := by
    have h1 := hkey ((k : ℝ) * α * X ω - b)
    have hE : exp ((k : ℝ) * α * X ω - b) = exp (-b) * exp ((k : ℝ) * α * X ω) := by rw [← exp_add]; ring_nf
    have h2 : exp (((2 * k : ℕ) : ℝ) * α * X ω) = exp ((k : ℝ) * α * X ω) ^ 2 := by rw [← exp_nat_mul]; push_cast; ring_nf
    have h3 : exp (((3 * k : ℕ) : ℝ) * α * X ω) = exp ((k : ℝ) * α * X ω) ^ 3 := by rw [← exp_nat_mul]; push_cast; ring_nf
    dsimp only [h] at h1; rw [hE, mul_pow, mul_pow] at h1
    dsimp only [g1, g2, g3]; rw [h2, h3]; linarith
  have i01 : Integrable (fun ω => b - 11 / 6 + g1 ω) μ := i0.add i1
  have i012 : Integrable (fun ω => b - 11 / 6 + g1 ω - g2 ω) μ := i01.sub i2
  have hmono := integral_mono (hX.const_mul ((k : ℝ) * α)) (i012.add i3) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add i012 i3, integral_sub i01 i2,
    integral_add i0 i1, integral_const, probReal_univ, one_smul] at hmono
  simp only [g1, g2, g3, integral_const_mul] at hmono
  rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hk) hα0)]
  dsimp only [sample]; linarith

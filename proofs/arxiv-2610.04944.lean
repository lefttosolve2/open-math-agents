import OMAStatements.S_arxiv_2610_04944

open OMA.S_arxiv_2610_04944

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main := by
  let f : ℝ → ℝ := fun u => u ^ 2 * (u - 1) / (1 + u ^ 2)
  have hf_cont : Continuous f := by
    refine ((continuous_id.pow 2).mul (continuous_id.sub continuous_const)).div
      (continuous_const.add (continuous_id.pow 2)) fun u => by positivity
  have hderiv1 : ∀ t : ℝ, HasDerivAt potential (120 * f t) t := by
    intro t
    unfold potential
    have hi : HasDerivAt (fun s => ∫ u : ℝ in 1..s, f u) (f t) t :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 1 t)
        (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
    exact hi.const_mul 120
  have hderiv1_eq : deriv potential = fun t => 120 * f t :=
    funext fun t => (hderiv1 t).deriv
  have hderiv2 : ∀ t : ℝ,
      HasDerivAt (deriv potential)
        (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
    intro t
    rw [hderiv1_eq]
    have hden_ne : 1 + t ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun u : ℝ => u ^ 2 * (u - 1)) (3 * t ^ 2 - 2 * t) t := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      exact (h1.mul h2).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    have hq := hnum.div hden hden_ne
    have hm := hq.const_mul (120 : ℝ)
    exact hm.congr_deriv (by field_simp [hden_ne]; ring)
  have hp1 : potential 1 = 0 := by
    unfold potential
    rw [intervalIntegral.integral_same, mul_zero]
  have hp0 : potential 0 ≤ 10 := by
    unfold potential
    rw [intervalIntegral.integral_symm 0 1, ← intervalIntegral.integral_neg]
    have hle : (∫ u : ℝ in (0 : ℝ)..1, -(u ^ 2 * (u - 1) / (1 + u ^ 2))) ≤
        ∫ u : ℝ in (0 : ℝ)..1, (u ^ 2 - u ^ 3) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hf_cont.neg.intervalIntegrable 0 1)
        (((continuous_id.pow 2).sub (continuous_id.pow 3)).intervalIntegrable 0 1) ?_
      intro u ⟨hu0, hu1⟩
      have hden_ge : 1 ≤ 1 + u ^ 2 := by nlinarith
      have hnum_nonneg : 0 ≤ u ^ 2 * (1 - u) := mul_nonneg (sq_nonneg u) (by linarith)
      have h1 : -(u ^ 2 * (u - 1) / (1 + u ^ 2)) = u ^ 2 * (1 - u) / (1 + u ^ 2) := by ring
      rw [h1]
      have h2 : u ^ 2 * (1 - u) / (1 + u ^ 2) ≤ u ^ 2 * (1 - u) :=
        div_le_self hnum_nonneg hden_ge
      linarith
    have hpoly : (∫ u : ℝ in (0 : ℝ)..1, (u ^ 2 - u ^ 3)) = 1 / 12 := by
      have hd : ∀ u : ℝ, HasDerivAt (fun s : ℝ => s ^ 3 / 3 - s ^ 4 / 4) (u ^ 2 - u ^ 3) u := by
        intro u
        have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (u ^ 2) u :=
          ((hasDerivAt_pow 3 u).div_const (3 : ℝ)).congr_deriv (by push_cast; ring)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 4 / 4) (u ^ 3) u :=
          ((hasDerivAt_pow 4 u).div_const (4 : ℝ)).congr_deriv (by push_cast; ring)
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        (((continuous_id.pow 2).sub (continuous_id.pow 3)).intervalIntegrable 0 1)]
      norm_num
    linarith
  have hd0 : deriv potential 0 = 0 := by rw [hderiv1_eq]; simp [f]
  have hd1 : deriv potential 1 = 0 := by rw [hderiv1_eq]; simp [f]
  refine ⟨hp1, hp0, hd0, hd1, fun t => ⟨?_, hderiv1 t, hderiv2 t, ?_⟩⟩
  · unfold potential
    by_cases ht : 1 ≤ t
    · refine mul_nonneg (by norm_num) ?_
      refine intervalIntegral.integral_nonneg ht fun u ⟨hu1, _⟩ => ?_
      exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) (by positivity)
    · push_neg at ht
      rw [intervalIntegral.integral_symm t 1, ← intervalIntegral.integral_neg]
      refine mul_nonneg (by norm_num) ?_
      refine intervalIntegral.integral_nonneg ht.le fun u ⟨_, hu1⟩ => ?_
      have h1 : -(u ^ 2 * (u - 1) / (1 + u ^ 2)) = u ^ 2 * (1 - u) / (1 + u ^ 2) := by ring
      rw [h1]
      exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) (by positivity)
  · rw [(hderiv2 t).deriv]
    have hden_pos : 0 < (1 + t ^ 2) ^ 2 := by positivity
    have hbound : |(1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2| ≤ 2 := by
      rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_le]
      constructor <;> nlinarith [sq_nonneg (t ^ 2), sq_nonneg (t - 1), sq_nonneg (t + 1)]
    have htri : |1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2| ≤ 3 := by
      calc
        |1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2|
            ≤ |1| + |(1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2| := abs_sub _ _
        _ ≤ 1 + 2 := by rw [abs_one]; linarith
        _ = 3 := by norm_num
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 120)]
    linarith

import OMAStatements.S_arxiv_2610_04944

namespace OMA.P_arxiv_2610_04944

open OMA.S_arxiv_2610_04944

theorem solution : type_of% @OMA.S_arxiv_2610_04944.main := by
  let g : ℝ → ℝ := fun u => u ^ 2 * (u - 1) / (1 + u ^ 2)
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop (disch := intro u; positivity)
  have hderiv1 : ∀ t : ℝ, HasDerivAt potential (120 * g t) t := by
    intro t
    have hint : IntervalIntegrable g MeasureTheory.volume 1 t :=
      hg_cont.intervalIntegrable 1 t
    have h1 : HasDerivAt (fun x => ∫ u in (1 : ℝ)..x, g u) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right hint (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt
    exact h1.const_mul 120
  have hderiv_eq : deriv potential = fun t => 120 * g t :=
    funext fun t => (hderiv1 t).deriv
  have hderiv2 : ∀ t : ℝ, HasDerivAt (deriv potential)
      (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
    intro t
    rw [hderiv_eq]
    have hnum : HasDerivAt (fun u : ℝ => u ^ 2 * (u - 1))
        (2 * t * (t - 1) + t ^ 2 * 1) t := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      exact h1.mul h2
    have hden : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * t) t := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa using h1.const_add 1
    have hden_ne : 1 + t ^ 2 ≠ 0 := by positivity
    have hq : HasDerivAt g
        (((2 * t * (t - 1) + t ^ 2 * 1) * (1 + t ^ 2) - t ^ 2 * (t - 1) * (2 * t)) /
          (1 + t ^ 2) ^ 2) t := hnum.div hden hden_ne
    refine (hq.const_mul 120).congr_deriv ?_
    field_simp [hden_ne]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- potential 1 = 0
    unfold potential
    rw [intervalIntegral.integral_same, mul_zero]
  · -- potential 0 ≤ 10
    unfold potential
    rw [intervalIntegral.integral_symm 0 1, mul_neg]
    have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, -g u ≤ u ^ 2 * (1 - u) := by
      intro u ⟨hu0, hu1⟩
      dsimp only [g]
      have hden_ge : 1 ≤ 1 + u ^ 2 := by nlinarith
      have hden_pos : 0 < 1 + u ^ 2 := by positivity
      have hnum_nn : 0 ≤ u ^ 2 * (1 - u) := by nlinarith
      have hneg : -(u ^ 2 * (u - 1) / (1 + u ^ 2)) = (u ^ 2 * (1 - u)) / (1 + u ^ 2) := by ring
      rw [hneg]
      exact div_le_self hnum_nn hden_ge
    have hint_g : IntervalIntegrable (fun u => -g u) MeasureTheory.volume 0 1 :=
      hg_cont.neg.intervalIntegrable 0 1
    have hint_poly : IntervalIntegrable (fun u : ℝ => u ^ 2 * (1 - u)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ => u ^ 2 * (1 - u)).intervalIntegrable 0 1
    have hmono : (∫ u in (0 : ℝ)..1, -g u) ≤ ∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u) :=
      intervalIntegral.integral_mono_on zero_le_one hint_g hint_poly hpt
    have hpoly_val : (∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u)) = 1 / 12 := by
      have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 3 / 3 - x ^ 4 / 4)
          (u ^ 2 * (1 - u)) u := by
        intro u _
        have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) ((3 * u ^ 2) / 3) u := by
          simpa using (hasDerivAt_pow 3 u).div_const 3
        have h4 : HasDerivAt (fun x : ℝ => x ^ 4 / 4) ((4 * u ^ 3) / 4) u := by
          simpa using (hasDerivAt_pow 4 u).div_const 4
        exact (h3.sub h4).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_poly]
      norm_num
    rw [intervalIntegral.integral_neg] at hmono
    linarith
  · -- deriv potential 0 = 0
    rw [hderiv_eq]; simp [g]
  · -- deriv potential 1 = 0
    rw [hderiv_eq]; simp [g]
  · intro t
    refine ⟨?_, hderiv1 t, hderiv2 t, ?_⟩
    · -- 0 ≤ potential t
      unfold potential
      rcases le_total 1 t with h1t | ht1
      · refine mul_nonneg (by norm_num) ?_
        refine intervalIntegral.integral_nonneg h1t fun u ⟨hu1, _⟩ => ?_
        exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) (by positivity)
      · rw [intervalIntegral.integral_symm t 1, ← intervalIntegral.integral_neg]
        refine mul_nonneg (by norm_num) ?_
        refine intervalIntegral.integral_nonneg ht1 fun u ⟨_, hu1⟩ => ?_
        have : -(u ^ 2 * (u - 1) / (1 + u ^ 2)) = u ^ 2 * (1 - u) / (1 + u ^ 2) := by ring
        rw [this]
        exact div_nonneg (mul_nonneg (sq_nonneg u) (by linarith)) (by positivity)
    · -- |deriv (deriv potential) t| ≤ 360
      rw [(hderiv2 t).deriv, abs_mul, show |(120 : ℝ)| = 120 by norm_num]
      have hden_pos : 0 < (1 + t ^ 2) ^ 2 := by positivity
      have hbound : |(1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2| ≤ 2 := by
        rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos, abs_le]
        constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1), sq_nonneg (t ^ 2)]
      have htri : |1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2| ≤ 3 := by
        have := abs_sub (1 : ℝ) ((1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)
        rw [abs_one] at this
        linarith
      linarith

end OMA.P_arxiv_2610_04944

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main :=
  OMA.P_arxiv_2610_04944.solution

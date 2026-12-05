import OMAStatements.S_mo_302846
import Mathlib

open MeasureTheory OMA.S_mo_302846
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_302846.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    unfold functional
    rw [show (∫ x, |u x|) = ∫ x, |v x| from
      integral_congr_ae (Filter.EventuallyEq.fun_comp huv (fun y : ℝ => |y|))]
  · intro u z
    unfold functional
    rw [show (∫ x, |(fun x => u (x - z)) x|) = ∫ x, |u x| from
      integral_sub_right_eq_self (fun x => |u x|) z]
  · rintro ⟨f, hf, h⟩
    have h0 : f (0, 0) = 0 := by
      by_contra hne
      have h1 := h (fun _ => (0 : ℝ)) contDiff_const HasCompactSupport.zero
      have e1 : functional (fun _ => (0 : ℝ)) = 0 := by simp [functional]
      have e2 : (∫⁻ x : ℝ, f ((fun _ => (0 : ℝ)) x, deriv (fun _ => (0 : ℝ)) x)) = ⊤ := by
        simp only [deriv_const, lintegral_const, Real.volume_univ]
        exact ENNReal.mul_top hne
      rw [e1, e2] at h1
      exact ENNReal.top_ne_zero h1.symm
    obtain ⟨b0, hb0⟩ : ∃ b : ContDiffBump (0 : ℝ), b.rOut = 2 :=
      ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl⟩
    obtain ⟨b5, hb5⟩ : ∃ b : ContDiffBump (5 : ℝ), b.rOut = 2 :=
      ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl⟩
    have ha : 0 < ∫ x, b0 x := b0.integral_pos
    have hb : 0 < ∫ x, b5 x := b5.integral_pos
    have hdisj : ∀ x : ℝ, x ∉ tsupport b0 ∨ x ∉ tsupport b5 := by
      intro x
      rw [b0.tsupport_eq, b5.tsupport_eq, hb0, hb5]
      by_cases hx : x ∈ Metric.closedBall (0 : ℝ) 2
      · right
        intro hx5
        rw [Metric.mem_closedBall, Real.dist_eq] at hx hx5
        have h1 := abs_le.1 hx
        have h2 := abs_le.1 hx5
        linarith [h1.2, h2.1]
      · left
        exact hx
    have hd0 : Differentiable ℝ b0 := (b0.contDiff (n := 1)).differentiable (by norm_num)
    have hd5 : Differentiable ℝ b5 := (b5.contDiff (n := 1)).differentiable (by norm_num)
    have hU := h (fun x => b0 x + b5 x) (b0.contDiff.add b5.contDiff)
      (b0.hasCompactSupport.add b5.hasCompactSupport)
    have h1 := h b0 b0.contDiff b0.hasCompactSupport
    have h5 := h b5 b5.contDiff b5.hasCompactSupport
    have hpt : ∀ x : ℝ, f (b0 x + b5 x, deriv (fun x => b0 x + b5 x) x)
        = f (b0 x, deriv b0 x) + f (b5 x, deriv b5 x) := by
      intro x
      have hd : deriv (fun x => b0 x + b5 x) x = deriv b0 x + deriv b5 x :=
        ((hd0 x).hasDerivAt.add (hd5 x).hasDerivAt).deriv
      rcases hdisj x with hx | hx
      · have e1 : b0 x = 0 := image_eq_zero_of_notMem_tsupport hx
        have e2 : deriv b0 x = 0 := deriv_of_notMem_tsupport hx
        rw [hd, e1, e2, zero_add, zero_add, h0, zero_add]
      · have e1 : b5 x = 0 := image_eq_zero_of_notMem_tsupport hx
        have e2 : deriv b5 x = 0 := deriv_of_notMem_tsupport hx
        rw [hd, e1, e2, add_zero, add_zero, h0, add_zero]
    have hsplit : ∫⁻ x, f (b0 x + b5 x, deriv (fun x => b0 x + b5 x) x)
        = (∫⁻ x, f (b0 x, deriv b0 x)) + ∫⁻ x, f (b5 x, deriv b5 x) := by
      rw [lintegral_congr hpt]
      exact lintegral_add_left
        (hf.comp (b0.continuous.measurable.prodMk (measurable_deriv b0))) _
    have hF0 : functional b0 = ENNReal.ofReal ((∫ x, b0 x) ^ 2) := by
      unfold functional
      rw [show (∫ x, |b0 x|) = ∫ x, b0 x from
        integral_congr_ae (Filter.Eventually.of_forall fun x => abs_of_nonneg b0.nonneg)]
    have hF5 : functional b5 = ENNReal.ofReal ((∫ x, b5 x) ^ 2) := by
      unfold functional
      rw [show (∫ x, |b5 x|) = ∫ x, b5 x from
        integral_congr_ae (Filter.Eventually.of_forall fun x => abs_of_nonneg b5.nonneg)]
    have hFU : functional (fun x => b0 x + b5 x)
        = ENNReal.ofReal (((∫ x, b0 x) + ∫ x, b5 x) ^ 2) := by
      unfold functional
      rw [← integral_add b0.integrable b5.integrable]
      rw [show (∫ x, |(fun x => b0 x + b5 x) x|) = ∫ x, (b0 x + b5 x) from
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          abs_of_nonneg (add_nonneg b0.nonneg b5.nonneg))]
    beta_reduce at hU
    rw [hFU, hsplit, ← h1, ← h5, hF0, hF5,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hU
    nlinarith [mul_pos ha hb]

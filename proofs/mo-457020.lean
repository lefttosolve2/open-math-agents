import OMAStatements.S_mo_457020
import Mathlib

namespace OMA_mo_457020_proof

private lemma integral_inv_one_sub (t : ℝ) (ht1 : (1 / 2 : ℝ) ≤ t) (ht2 : t < 1) :
    ∫ r in (1 / 2 : ℝ)..t, (1 - r)⁻¹ = Real.log (1 / 2) - Real.log (1 - t) := by
  have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) t,
      HasDerivAt (fun r : ℝ => -Real.log (1 - r)) (1 - x)⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le ht1] at hx
    have hpos : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun r : ℝ => 1 - r) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun r : ℝ => Real.log (1 - r)) (-1 / (1 - x)) x :=
      h1.log hpos.ne'
    have h3 : HasDerivAt (fun r : ℝ => -Real.log (1 - r)) (-(-1 / (1 - x))) x := h2.neg
    convert h3 using 1
    ring
  have hint : IntervalIntegrable (fun r : ℝ => (1 - r)⁻¹) MeasureTheory.volume (1 / 2) t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht1]
    intro x hx
    have hpos : 0 < 1 - x := by linarith [hx.2]
    exact ((continuousAt_const.sub continuousAt_id).inv₀ hpos.ne').continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  ring_nf

end OMA_mo_457020_proof

theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k hint
  set f : ℝ → ℝ := fun r => r ^ (2 * k + 1) / (1 - r ^ 2)
  set c : ℝ := (1 / 2 : ℝ) ^ (2 * k + 2)
  have hc_pos : 0 < c := by positivity
  set I : ℝ := ∫ r in (1 / 2 : ℝ)..(1 : ℝ), f r
  set M : ℝ := max 1 (|I| / c + 1 - Real.log (1 / 2))
  set t : ℝ := 1 - Real.exp (-M)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos (-M)
  have hexp_le : Real.exp (-M) ≤ 1 / 2 := by
    have h1 : Real.exp (-M) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [h3] at h1
    have h4 : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    linarith [h1, h4]
  have ht1 : (1 / 2 : ℝ) ≤ t := by dsimp only [t]; linarith
  have ht2 : t < 1 := by dsimp only [t]; linarith
  have hint_t : IntervalIntegrable f MeasureTheory.volume (1 / 2) t :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ht1, ht2.le⟩)))
  have hint_c : IntervalIntegrable (fun r : ℝ => c * (1 - r)⁻¹) MeasureTheory.volume (1 / 2) t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht1]
    intro x hx
    have hpos : 0 < 1 - x := by linarith [hx.2]
    exact (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).inv₀ hpos.ne')).continuousWithinAt
  have hle_t : (∫ r in (1 / 2 : ℝ)..t, c * (1 - r)⁻¹) ≤ ∫ r in (1 / 2 : ℝ)..t, f r := by
    apply intervalIntegral.integral_mono_on ht1 hint_c hint_t
    intro r hr
    have hr1 : 1 / 2 ≤ r := hr.1
    have hr2 : r < 1 := lt_of_le_of_lt hr.2 ht2
    have h1mr : 0 < 1 - r := by linarith
    have h1pr : 0 < 1 + r := by linarith
    have h1pr_le : 1 + r ≤ 2 := by linarith
    have hpow : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ r ^ (2 * k + 1) :=
      pow_le_pow_left₀ (by norm_num) hr1 (2 * k + 1)
    have hden : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    dsimp only [f, c]
    rw [hden]
    have hstep1 : (1 / 2 : ℝ) ^ (2 * k + 2) * (1 - r)⁻¹ =
        (1 / 2 : ℝ) ^ (2 * k + 1) / ((1 - r) * 2) := by
      rw [pow_succ]
      field_simp [h1mr.ne']
    rw [hstep1]
    have hstep2 : (1 / 2 : ℝ) ^ (2 * k + 1) / ((1 - r) * 2) ≤
        (1 / 2 : ℝ) ^ (2 * k + 1) / ((1 - r) * (1 + r)) := by
      apply div_le_div_of_nonneg_left (by positivity) (mul_pos h1mr h1pr)
      exact mul_le_mul_of_nonneg_left h1pr_le h1mr.le
    have hstep3 : (1 / 2 : ℝ) ^ (2 * k + 1) / ((1 - r) * (1 + r)) ≤
        r ^ (2 * k + 1) / ((1 - r) * (1 + r)) :=
      div_le_div_of_nonneg_right hpow (mul_pos h1mr h1pr).le
    exact hstep2.trans hstep3
  have hint_t1 : IntervalIntegrable f MeasureTheory.volume t 1 :=
    hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ht1, ht2.le⟩)))
  have hnonneg_t1 : 0 ≤ ∫ r in t..(1 : ℝ), f r := by
    apply intervalIntegral.integral_nonneg ht2.le
    intro r hr
    by_cases h1 : r = 1
    · subst h1; simp [f]
    · have hrlt : r < 1 := lt_of_le_of_ne hr.2 h1
      have hrpos : 0 ≤ r := by linarith [hr.1]
      have hden : 0 < 1 - r ^ 2 := by nlinarith
      dsimp only [f]
      exact div_nonneg (pow_nonneg hrpos _) hden.le
  have hsplit : (∫ r in (1 / 2 : ℝ)..t, f r) + (∫ r in t..(1 : ℝ), f r) = I :=
    intervalIntegral.integral_add_adjacent_intervals hint_t hint_t1
  have hle_I : ∫ r in (1 / 2 : ℝ)..t, c * (1 - r)⁻¹ ≤ I := by linarith
  have heval : ∫ r in (1 / 2 : ℝ)..t, c * (1 - r)⁻¹ = c * (Real.log (1 / 2) + M) := by
    rw [intervalIntegral.integral_const_mul, OMA_mo_457020_proof.integral_inv_one_sub t ht1 ht2]
    have h1mt : 1 - t = Real.exp (-M) := by dsimp only [t]; ring
    rw [h1mt, Real.log_exp]
    ring
  rw [heval] at hle_I
  have hM2 : |I| / c + 1 - Real.log (1 / 2) ≤ M := le_max_right _ _
  have hgt : c * (Real.log (1 / 2) + M) ≥ |I| + c := by
    have : |I| / c + 1 ≤ Real.log (1 / 2) + M := by linarith
    have hmul := mul_le_mul_of_nonneg_left this hc_pos.le
    have hdiv : c * (|I| / c + 1) = |I| + c := by field_simp [hc_pos.ne']
    linarith
  have habs : I ≤ |I| := le_abs_self I
  linarith

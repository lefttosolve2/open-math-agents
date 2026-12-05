import OMAStatements.S_mo_154517

open MeasureTheory

namespace OMA.Aux

noncomputable def μ0 : Measure ℝ :=
  (3⁻¹ : ENNReal) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

lemma μ0_apply (s : Set ℝ) :
    μ0 s = 3⁻¹ * (s.indicator 1 (0:ℝ) + s.indicator 1 (1:ℝ) + s.indicator 1 (2:ℝ)) := by
  simp [μ0, Measure.dirac_apply, mul_add]

lemma half_eq : ENNReal.ofReal (1/2) = 2⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp

lemma third_lt_half : (3⁻¹ : ENNReal) < 2⁻¹ := by
  rw [ENNReal.inv_lt_inv]; norm_num

lemma half_le_two_thirds : (2⁻¹ : ENNReal) ≤ 3⁻¹ * (1 + 1) := by
  rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
  rw [← mul_assoc, mul_comm (2:ENNReal), mul_assoc]
  rw [show (2:ENNReal) * (1+1) = 3 + 1 by norm_num]
  rw [mul_add, ENNReal.inv_mul_cancel (by simp) (by simp)]
  exact le_self_add

instance : IsProbabilityMeasure μ0 := ⟨by
  rw [μ0_apply]; simp
  rw [show (1:ENNReal) + 1 + 1 = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

lemma median_μ0 (r : ℝ) : S_mo_154517.IsMedian μ0 r ↔ r = 1 := by
  unfold S_mo_154517.IsMedian
  rw [μ0_apply, μ0_apply, half_eq]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : ¬ (1:ℝ) ≤ r := by linarith
      have : ¬ (2:ℝ) ≤ r := by linarith
      simp [Set.indicator, *] at h1
      have : (if (0:ℝ) ≤ r then (3⁻¹ : ENNReal) else 0) ≤ 3⁻¹ := by
        split_ifs <;> simp
      exact absurd (h1.trans this) (not_le.2 third_lt_half)
    · have : ¬ r ≤ (1:ℝ) := by linarith
      have : ¬ r ≤ (0:ℝ) := by linarith
      simp [Set.indicator, *] at h2
      have : (if r ≤ (2:ℝ) then (3⁻¹ : ENNReal) else 0) ≤ 3⁻¹ := by
        split_ifs <;> simp
      exact absurd (h2.trans this) (not_le.2 third_lt_half)
  · rintro rfl
    constructor
    · refine le_trans half_le_two_thirds ?_
      simp [Set.indicator]
    · refine le_trans half_le_two_thirds ?_
      simp [Set.indicator]
      norm_num

lemma median_dirac (r : ℝ) : S_mo_154517.IsMedian (Measure.dirac 1) r ↔ r = 1 := by
  unfold S_mo_154517.IsMedian
  rw [Measure.dirac_apply, Measure.dirac_apply, half_eq]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : ¬ (1:ℝ) ≤ r := by linarith
      simp [Set.indicator, *] at h1
    · have : ¬ r ≤ (1:ℝ) := by linarith
      simp [Set.indicator, *] at h2
  · rintro rfl
    simp [Set.indicator]

lemma integ_μ0 (f : ℝ → ℝ) : Integrable f μ0 := by
  unfold μ0
  refine Integrable.smul_measure ?_ (by simp)
  refine Integrable.add_measure (Integrable.add_measure ?_ ?_) ?_ <;>
    exact integrable_dirac (by simp)

lemma integral_μ0 (f : ℝ → ℝ) : ∫ z, f z ∂μ0 = 3⁻¹ * (f 0 + f 1 + f 2) := by
  have h0 : Integrable f (Measure.dirac (0:ℝ)) := integrable_dirac (by simp)
  have h1 : Integrable f (Measure.dirac (1:ℝ)) := integrable_dirac (by simp)
  have h2 : Integrable f (Measure.dirac (2:ℝ)) := integrable_dirac (by simp)
  unfold μ0
  rw [integral_smul_measure, integral_add_measure (h0.add_measure h1) h2,
    integral_add_measure h0 h1]
  simp [integral_dirac]

end OMA.Aux

open OMA.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154517.main) := by
  intro h
  have := h 1 one_pos μ0 (Measure.dirac 1) inferInstance inferInstance
    (by rw [ae_iff, μ0_apply]; simp [Set.indicator])
    (ae_dirac_iff (p := fun z : ℝ => 0 ≤ z) (measurableSet_le measurable_const measurable_id) |>.2 (by norm_num))
    (integ_μ0 _) (integrable_dirac (by simp))
    (by rw [integral_μ0, integral_dirac]; norm_num)
    ⟨1, median_μ0, median_dirac⟩ (1/2) (by norm_num)
  unfold S_mo_154517.expectedPopulation at this
  rw [integral_μ0, integral_dirac] at this
  norm_num at this

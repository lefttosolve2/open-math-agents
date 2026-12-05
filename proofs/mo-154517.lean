import OMAStatements.S_mo_154517
import Mathlib

open MeasureTheory

namespace OMA.Aux154517

/-- The counterexample law: mass 1/4 at 0, 1/2 at 1, 1/4 at 2. -/
noncomputable def nu : Measure ℝ :=
  ENNReal.ofReal (1 / 4) • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)
    + ENNReal.ofReal (1 / 4) • Measure.dirac (2 : ℝ)

lemma integrable_dirac_real (f : ℝ → ℝ) (a : ℝ) : Integrable f (Measure.dirac a) :=
  integrable_dirac enorm_lt_top

lemma integrable_nu (f : ℝ → ℝ) : Integrable f nu := by
  unfold nu
  exact (((integrable_dirac_real f 0).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac_real f 1).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac_real f 2).smul_measure ENNReal.ofReal_ne_top)

lemma integral_nu (f : ℝ → ℝ) :
    ∫ z, f z ∂nu = (1 / 4) * f 0 + (1 / 2) * f 1 + (1 / 4) * f 2 := by
  have h0 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac_real f 0).smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac_real f 1).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac (2 : ℝ)) :=
    (integrable_dirac_real f 2).smul_measure ENNReal.ofReal_ne_top
  unfold nu
  rw [integral_add_measure (h0.add_measure h1) h2, integral_add_measure h0 h1,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]

lemma nu_apply (A : Set ℝ) :
    nu A = ENNReal.ofReal (1 / 4) * A.indicator 1 0 + ENNReal.ofReal (1 / 2) * A.indicator 1 1
      + ENNReal.ofReal (1 / 4) * A.indicator 1 2 := by
  unfold nu
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]

lemma nu_prob : IsProbabilityMeasure nu := by
  constructor
  rw [nu_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma dirac_nonneg : ∀ᵐ z ∂(Measure.dirac (1 : ℝ)), 0 ≤ z := by
  rw [ae_iff, Measure.dirac_apply]
  simp

lemma nu_nonneg : ∀ᵐ z ∂nu, 0 ≤ z := by
  rw [ae_iff, nu_apply]
  simp

lemma half_not_le_zero : ¬ ENNReal.ofReal (1 / 2) ≤ 0 := by
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  norm_num

lemma half_not_le_quarter : ¬ ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 4) := by
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)]
  norm_num

lemma dirac_median (r : ℝ) : OMA.S_mo_154517.IsMedian (Measure.dirac (1 : ℝ)) r ↔ r = 1 := by
  unfold OMA.S_mo_154517.IsMedian
  rw [Measure.dirac_apply, Measure.dirac_apply]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e1 : (1 : ℝ) ∉ Set.Iic r := fun h => absurd (Set.mem_Iic.mp h) (not_le.mpr hlt)
      rw [Set.indicator_of_notMem e1] at h1
      exact half_not_le_zero h1
    · have e1 : (1 : ℝ) ∉ Set.Ici r := fun h => absurd (Set.mem_Ici.mp h) (not_le.mpr hgt)
      rw [Set.indicator_of_notMem e1] at h2
      exact half_not_le_zero h2
  · rintro rfl
    have e1 : (1 : ℝ) ∈ Set.Iic (1 : ℝ) := Set.mem_Iic.mpr le_rfl
    have e2 : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr le_rfl
    rw [Set.indicator_of_mem e1, Set.indicator_of_mem e2]
    simp only [Pi.one_apply]
    have : ENNReal.ofReal (1 / 2) ≤ 1 := by
      rw [ENNReal.ofReal_le_one]
      norm_num
    exact ⟨this, this⟩

lemma nu_median (r : ℝ) : OMA.S_mo_154517.IsMedian nu r ↔ r = 1 := by
  unfold OMA.S_mo_154517.IsMedian
  rw [nu_apply, nu_apply]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e1 : (1 : ℝ) ∉ Set.Iic r := fun h => absurd (Set.mem_Iic.mp h) (not_le.mpr hlt)
      have e2 : (2 : ℝ) ∉ Set.Iic r := fun h => by
        have := Set.mem_Iic.mp h
        linarith
      rw [Set.indicator_of_notMem e1, Set.indicator_of_notMem e2] at h1
      by_cases e0 : (0 : ℝ) ∈ Set.Iic r
      · rw [Set.indicator_of_mem e0] at h1
        simp only [Pi.one_apply, mul_one, mul_zero, add_zero] at h1
        exact half_not_le_quarter h1
      · rw [Set.indicator_of_notMem e0] at h1
        simp only [mul_zero, add_zero] at h1
        exact half_not_le_zero h1
    · have e1 : (1 : ℝ) ∉ Set.Ici r := fun h => absurd (Set.mem_Ici.mp h) (not_le.mpr hgt)
      have e0 : (0 : ℝ) ∉ Set.Ici r := fun h => by
        have := Set.mem_Ici.mp h
        linarith
      rw [Set.indicator_of_notMem e1, Set.indicator_of_notMem e0] at h2
      by_cases e2 : (2 : ℝ) ∈ Set.Ici r
      · rw [Set.indicator_of_mem e2] at h2
        simp only [Pi.one_apply, mul_one, mul_zero, add_zero, zero_add] at h2
        exact half_not_le_quarter h2
      · rw [Set.indicator_of_notMem e2] at h2
        simp only [mul_zero, add_zero] at h2
        exact half_not_le_zero h2
  · rintro rfl
    have a0 : (0 : ℝ) ∈ Set.Iic (1 : ℝ) := Set.mem_Iic.mpr zero_le_one
    have a1 : (1 : ℝ) ∈ Set.Iic (1 : ℝ) := Set.mem_Iic.mpr le_rfl
    have b1 : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr le_rfl
    have b2 : (2 : ℝ) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr one_le_two
    rw [Set.indicator_of_mem a0, Set.indicator_of_mem a1, Set.indicator_of_mem b1,
      Set.indicator_of_mem b2]
    simp only [Pi.one_apply, mul_one]
    constructor
    · exact le_add_right (le_add_left le_rfl)
    · exact le_add_right (le_add_left le_rfl)

end OMA.Aux154517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154517.main) := by
  intro h
  have key := h 1 one_pos (Measure.dirac (1 : ℝ)) OMA.Aux154517.nu inferInstance
    OMA.Aux154517.nu_prob OMA.Aux154517.dirac_nonneg OMA.Aux154517.nu_nonneg
    (OMA.Aux154517.integrable_dirac_real id 1) (OMA.Aux154517.integrable_nu id)
    (by rw [integral_dirac, OMA.Aux154517.integral_nu (fun z => z)]; norm_num)
    ⟨1, OMA.Aux154517.dirac_median, OMA.Aux154517.nu_median⟩ 1 zero_le_one
  unfold OMA.S_mo_154517.expectedPopulation at key
  rw [integral_dirac, OMA.Aux154517.integral_nu (fun z => min z 1)] at key
  norm_num at key

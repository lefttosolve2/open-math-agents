import OMAStatements.S_mo_386874
import Mathlib

namespace OMA.P_mo_386874

open MeasureTheory
open scoped ENNReal

/-- the two point measure -/
noncomputable def two (a b : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b

instance (a b : ℝ × ℝ) : IsProbabilityMeasure (two a b) := by
  constructor
  simp [two, ENNReal.inv_two_add_inv_two]

lemma integrable_two (a b : ℝ × ℝ) (h : ℝ × ℝ → ℝ) : Integrable h (two a b) := by
  unfold two
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac (by simp)).smul_measure (by simp)
  · exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma integral_two (a b : ℝ × ℝ) (h : ℝ × ℝ → ℝ) :
    ∫ z, h z ∂(two a b) = (h a + h b) / 2 := by
  have h1 : Integrable h ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable h ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  unfold two
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
  ring

lemma map_two (a b : ℝ × ℝ) :
    (two a b).map Prod.fst
      = (2⁻¹ : ℝ≥0∞) • Measure.dirac a.1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac b.1 := by
  unfold two
  have ha : (Measure.dirac a).map Prod.fst = Measure.dirac a.1 :=
    Measure.map_dirac' measurable_fst a
  have hb : (Measure.dirac b).map Prod.fst = Measure.dirac b.1 :=
    Measure.map_dirac' measurable_fst b
  rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul, ha, hb]

/-- the clamp -/
noncomputable def c (x : ℝ) : ℝ := max (-1) (min 1 (20 * x - 1))

lemma c_cont : Continuous c := by
  unfold c
  fun_prop

lemma c_abs (x : ℝ) : |c x| ≤ 1 := by
  unfold c
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

lemma c_zero : c 0 = -1 := by
  unfold c
  norm_num

lemma c_tenth : c (1 / 10) = 1 := by
  unfold c
  norm_num

end OMA.P_mo_386874

open MeasureTheory OMA.P_mo_386874

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386874.main) := by
  intro h
  have hmap : (two (0, 0) (1 / 10, 1)).map Prod.fst = (two (0, 1) (1 / 10, 0)).map Prod.fst := by
    rw [map_two, map_two]
  obtain ⟨g, hg, hle⟩ := h ℝ ℝ (two (0, 0) (1 / 10, 1)) (two (0, 1) (1 / 10, 0)) (0, 0)
    (integrable_two _ _ _) (integrable_two _ _ _) hmap (fun z => c z.1 * z.2)
    (fun y => by
      show Continuous fun x => c x * y
      exact c_cont.mul continuous_const)
    (fun x => by
      show LipschitzWith 1 fun y => c x * y
      refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      simp only [NNReal.coe_one]
      exact mul_le_mul_of_nonneg_right (c_abs x) (abs_nonneg _))
    (integrable_two _ _ _) (integrable_two _ _ _) (1 / 2) (by norm_num)
  rw [integral_two, integral_two, integral_two, integral_two] at hle
  simp only [c_zero, c_tenth] at hle
  have e1 := hg.dist_le_mul ((0 : ℝ), (0 : ℝ)) ((1 / 10 : ℝ), (0 : ℝ))
  have e2 := hg.dist_le_mul ((1 / 10 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ))
  rw [Real.dist_eq, Prod.dist_eq] at e1 e2
  simp only [Real.dist_eq, NNReal.coe_one] at e1 e2
  norm_num at e1 e2
  have e1' := (abs_le.mp e1).2
  have e2' := (abs_le.mp e2).2
  norm_num at hle
  linarith

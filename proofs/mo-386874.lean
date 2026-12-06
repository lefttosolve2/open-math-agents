import OMAStatements.S_mo_386874

open MeasureTheory

namespace OMA.D386874

noncomputable def twoDirac (p q : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (1/2 : ENNReal) • Measure.dirac p + (1/2 : ENNReal) • Measure.dirac q

instance twoDirac_prob (p q : ℝ × ℝ) : IsProbabilityMeasure (twoDirac p q) :=
  ⟨by simp [twoDirac, Measure.add_apply, Measure.smul_apply, ENNReal.inv_two_add_inv_two]⟩

lemma twoDirac_integrable (p q : ℝ × ℝ) (g : ℝ × ℝ → ℝ) : Integrable g (twoDirac p q) :=
  ((integrable_dirac enorm_lt_top).smul_measure (by simp)).add_measure
    ((integrable_dirac enorm_lt_top).smul_measure (by simp))

lemma twoDirac_integral (p q : ℝ × ℝ) (g : ℝ × ℝ → ℝ) :
    ∫ z, g z ∂(twoDirac p q) = (1/2) * g p + (1/2) * g q := by
  unfold twoDirac
  rw [integral_add_measure ((integrable_dirac enorm_lt_top).smul_measure (by simp))
    ((integrable_dirac enorm_lt_top).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp

lemma twoDirac_map_fst (a b y1 y2 : ℝ) :
    (twoDirac (a, y1) (b, y2)).map Prod.fst =
      (1/2 : ENNReal) • Measure.dirac a + (1/2 : ENNReal) • Measure.dirac b := by
  unfold twoDirac
  rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]

noncomputable def fF (z : ℝ × ℝ) : ℝ := max (-1) (min 1 (1 - 2 * z.1)) * z.2

lemma fF_cont (y : ℝ) : Continuous fun x : ℝ => fF (x, y) := by
  unfold fF
  fun_prop

lemma fF_lip (x : ℝ) : LipschitzWith 1 fun y : ℝ => fF (x, y) := by
  refine LipschitzWith.of_dist_le_mul fun y1 y2 => ?_
  simp only [fF, Real.dist_eq, NNReal.coe_one, one_mul]
  rw [← mul_sub, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨le_max_left _ _, ?_⟩)
  exact max_le (by norm_num) (min_le_left _ _)

lemma lip_bound (g : ℝ × ℝ → ℝ) (hg : LipschitzWith 1 g) (a b : ℝ × ℝ) :
    g a - g b ≤ dist a b := by
  have h := hg.dist_le_mul a b
  rw [Real.dist_eq] at h
  simp only [NNReal.coe_one, one_mul] at h
  exact (le_abs_self _).trans h

end OMA.D386874

open OMA.D386874
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386874.main) := by
  intro h
  obtain ⟨g, hg, hle⟩ := h ℝ ℝ (twoDirac (0, 4) (1, 0)) (twoDirac (0, 0) (1, 4)) (0, 0)
    (twoDirac_integrable _ _ _) (twoDirac_integrable _ _ _)
    (by rw [twoDirac_map_fst, twoDirac_map_fst]) fF fF_cont fF_lip
    (twoDirac_integrable _ _ _) (twoDirac_integrable _ _ _) 1 one_pos
  rw [twoDirac_integral, twoDirac_integral, twoDirac_integral, twoDirac_integral] at hle
  have h1 := lip_bound g hg (0, 4) (1, 4)
  have h2 := lip_bound g hg (1, 0) (0, 0)
  have d1 : dist ((0:ℝ), (4:ℝ)) ((1:ℝ), (4:ℝ)) = 1 := by
    simp [Prod.dist_eq]
  have d2 : dist ((1:ℝ), (0:ℝ)) ((0:ℝ), (0:ℝ)) = 1 := by
    simp [Prod.dist_eq]
  rw [d1] at h1
  rw [d2] at h2
  simp only [fF] at hle
  norm_num at hle
  linarith

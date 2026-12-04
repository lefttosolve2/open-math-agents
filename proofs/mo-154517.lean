import OMAStatements.S_mo_154517

open MeasureTheory Set
namespace OMA.X_mo_154517

noncomputable def law (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/8) • Measure.dirac a + ENNReal.ofReal (3/4) • Measure.dirac 3 +
    ENNReal.ofReal (1/8) • Measure.dirac b

theorem probability (a b : ℝ) : IsProbabilityMeasure (law a b) := by
  constructor
  norm_num [law, Measure.add_apply, Measure.smul_apply, ENNReal.smul_def, ← ENNReal.ofReal_add]

theorem posLaw {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ∀ᵐ z ∂law a b, 0≤z := by
  unfold law
  simp only [ae_add_measure_iff]
  refine ⟨⟨Measure.ae_smul_measure ?_ _,Measure.ae_smul_measure ?_ _⟩,Measure.ae_smul_measure ?_ _⟩
  all_goals apply (ae_dirac_iff measurableSet_Ici).mpr
  all_goals first | assumption | norm_num

theorem atom (f : ℝ → ℝ) (a k : ℝ) : Integrable f (ENNReal.ofReal k • Measure.dirac a) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem intLaw (a b : ℝ) (f : ℝ → ℝ) :
    (∫ z, f z ∂law a b) = f a/8 + 3*f 3/4 + f b/8 := by
  unfold law
  rw [integral_add_measure ((atom _ _ _).add_measure (atom _ _ _)) (atom _ _ _),
    integral_add_measure (atom _ _ _) (atom _ _ _)]
  norm_num [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/4),smul_eq_mul] <;> ring

theorem integr (a b : ℝ) : Integrable id (law a b) :=
  ((atom _ _ _).add_measure (atom _ _ _)).add_measure (atom _ _ _)

theorem med {a b : ℝ} (ha : a < 3) (hb : 3 < b) (r : ℝ) :
    OMA.S_mo_154517.IsMedian (law a b) r ↔ r = 3 := by
  classical
  have oneI (x : ℝ) (s : Set ℝ) : Measure.dirac x s = if x ∈ s then 1 else 0 := by
    classical
    simp [Measure.dirac_apply,Set.indicator_apply]
  classical
  unfold OMA.S_mo_154517.IsMedian law
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, oneI, mem_Iic, mem_Ici]
  rcases lt_trichotomy r 3 with hr | rfl | hr
  · have h1 : ¬3≤r := not_le.mpr hr
    have h2 : ¬b≤r := by linarith
    simp [h1,h2,hr.ne]
    split_ifs <;> norm_num [← ENNReal.ofReal_add]
  · norm_num [ha.le,hb.le,not_le.mpr ha,not_le.mpr hb,← ENNReal.ofReal_add]
  · have h1 : ¬r≤3 := not_le.mpr hr
    have h2 : ¬r≤a := by linarith
    simp [h1,h2,hr.ne']
    split_ifs <;> norm_num [← ENNReal.ofReal_add]

end OMA.X_mo_154517

open OMA.X_mo_154517 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154517.main) := by
  intro H
  have h := H 1 (by norm_num) (law 2 4) (law 1 5) (probability _ _) (probability _ _)
    (posLaw (by norm_num) (by norm_num)) (posLaw (by norm_num) (by norm_num))
    (integr _ _) (integr _ _) (by rw [intLaw,intLaw]; norm_num)
    ⟨3,med (by norm_num) (by norm_num),med (by norm_num) (by norm_num)⟩ 3 (by norm_num)
  unfold OMA.S_mo_154517.expectedPopulation at h
  rw [intLaw,intLaw] at h
  norm_num at h

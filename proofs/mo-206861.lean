import OMAStatements.S_mo_206861

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def nu206861 (q : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (q / 2) • Measure.dirac 0 + ENNReal.ofReal (1 - q) • Measure.dirac 1 +
    ENNReal.ofReal (q / 2) • Measure.dirac 2

noncomputable def vals206861 (a : ℝ) : Fin 3 → ℝ := ![-a, 0, a]

lemma nu206861_prob {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : IsProbabilityMeasure (nu206861 q) := by
  constructor
  simp only [nu206861, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [show q / 2 + (1 - q) + q / 2 = 1 by ring]
  simp

lemma lint206861 (q : ℝ) (g : Fin 3 → ℝ≥0∞) :
    ∫⁻ k, g k ∂(nu206861 q) =
      ENNReal.ofReal (q / 2) * g 0 + ENNReal.ofReal (1 - q) * g 1 +
        ENNReal.ofReal (q / 2) * g 2 := by
  simp [nu206861, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

lemma enormint206861 {q a r : ℝ} (hq : 0 ≤ q) (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ k, ‖vals206861 a k‖ₑ ^ r ∂(nu206861 q) = ENNReal.ofReal (q * a ^ r) := by
  rw [lint206861]
  simp only [vals206861, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  rw [abs_neg, abs_zero, abs_of_pos ha, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hr,
    ENNReal.ofReal_rpow_of_nonneg ha.le hr.le, mul_zero, add_zero, ← mul_add,
    ← two_mul, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

lemma eLp206861 {q a r : ℝ} (n : ℕ) (j : Fin n) (hq : 0 ≤ q) (h1 : q ≤ 1) (ha : 0 < a)
    (hr : 0 < r) :
    eLpNorm (fun ω : Fin n → Fin 3 => vals206861 a (ω j)) (ENNReal.ofReal r)
      (Measure.pi (fun _ : Fin n => nu206861 q)) = ENNReal.ofReal ((q * a ^ r) ^ (1 / r)) := by
  have := nu206861_prob hq h1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]
  have : ∫⁻ ω, ‖vals206861 a (ω j)‖ₑ ^ r ∂(Measure.pi fun _ : Fin n => nu206861 q) =
      ENNReal.ofReal (q * a ^ r) := by
    rw [← enormint206861 hq ha hr]
    have hm := measurePreserving_eval (fun _ : Fin n => nu206861 q) j
    exact hm.lintegral_comp (f := fun k => ‖vals206861 a k‖ₑ ^ r) Measurable.of_discrete
  rw [this, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

lemma map206861 (q a : ℝ) :
    (nu206861 q).map (vals206861 a) =
      ENNReal.ofReal (q / 2) • Measure.dirac (-a) + ENNReal.ofReal (1 - q) • Measure.dirac 0 +
        ENNReal.ofReal (q / 2) • Measure.dirac a := by
  have hm : Measurable (vals206861 a) := Measurable.of_discrete
  rw [nu206861, Measure.map_add _ _ hm, Measure.map_add _ _ hm, Measure.map_smul,
    Measure.map_smul, Measure.map_smul, Measure.map_dirac' hm, Measure.map_dirac' hm,
    Measure.map_dirac' hm]
  simp [vals206861]

lemma mapneg206861 (q a : ℝ) :
    (nu206861 q).map (fun k => - vals206861 a k) =
      ENNReal.ofReal (q / 2) • Measure.dirac a + ENNReal.ofReal (1 - q) • Measure.dirac 0 +
        ENNReal.ofReal (q / 2) • Measure.dirac (-a) := by
  have hm : Measurable (fun k => - vals206861 a k) := Measurable.of_discrete
  rw [nu206861, Measure.map_add _ _ hm, Measure.map_add _ _ hm, Measure.map_smul,
    Measure.map_smul, Measure.map_smul, Measure.map_dirac' hm, Measure.map_dirac' hm,
    Measure.map_dirac' hm]
  simp [vals206861]

lemma hvals206861 (a : ℝ) (k : Fin 3) : vals206861 a k ∈ ({-a, 0, a} : Set ℝ) := by
  fin_cases k <;> simp [vals206861]

lemma num206861 (p w : ℝ) (hp2 : p < 2) (hw0 : 0 < w) :
    w ^ (2 * p / (2 - p)) * (w ^ (-2 / (2 - p))) ^ p = 1 ∧
    (w ^ (2 * p / (2 - p)) * (w ^ (-2 / (2 - p))) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = 1 / w := by
  have h2 : (2 - p) ≠ 0 := by linarith
  constructor
  · rw [← Real.rpow_mul hw0.le, ← Real.rpow_add hw0]
    have : 2 * p / (2 - p) + -2 / (2 - p) * p = 0 := by field_simp; ring
    rw [this, Real.rpow_zero]
  · rw [← Real.rpow_mul hw0.le, ← Real.rpow_add hw0]
    have : 2 * p / (2 - p) + -2 / (2 - p) * 2 = -2 := by field_simp; ring
    rw [this, ← Real.rpow_mul hw0.le]
    norm_num [Real.rpow_neg_one]

theorem OMA.solution : type_of% @OMA.S_mo_206861.main := by
  intro p w hp1 hp2 hw0 hw1 n a ha
  obtain ⟨k1, k2⟩ := num206861 p w hp2 hw0
  have hpos : 0 < a := by rw [ha]; exact Real.rpow_pos_of_pos hw0 _
  have hq0 : 0 < w ^ (2 * p / (2 - p)) := Real.rpow_pos_of_pos hw0 _
  have hq1 : w ^ (2 * p / (2 - p)) ≤ 1 :=
    Real.rpow_le_one hw0.le hw1 (by apply div_nonneg <;> linarith)
  have hexp : 0 < 2 * p / (2 - p) := by apply div_pos <;> linarith
  set q := w ^ (2 * p / (2 - p)) with hq
  rw [← ha] at k1 k2
  have := nu206861_prob hq0.le hq1
  have hmap : ∀ j : Fin n,
      (Measure.pi (fun _ : Fin n => nu206861 q)).map (fun ω => vals206861 a (ω j)) =
        (nu206861 q).map (vals206861 a) := by
    intro j
    have h1 := (measurePreserving_eval (fun _ : Fin n => nu206861 q) j).map_eq
    have hm := Measure.map_map (μ := Measure.pi (fun _ : Fin n => nu206861 q))
      (Measurable.of_discrete (f := vals206861 a)) (measurable_pi_apply j)
    rw [h1] at hm
    exact hm.symm
  have hmapneg : ∀ j : Fin n,
      (Measure.pi (fun _ : Fin n => nu206861 q)).map (fun ω => - vals206861 a (ω j)) =
        (nu206861 q).map (fun k => - vals206861 a k) := by
    intro j
    have h1 := (measurePreserving_eval (fun _ : Fin n => nu206861 q) j).map_eq
    have hm := Measure.map_map (μ := Measure.pi (fun _ : Fin n => nu206861 q))
      (Measurable.of_discrete (f := fun k => - vals206861 a k)) (measurable_pi_apply j)
    rw [h1] at hm
    exact hm.symm
  refine ⟨Fin n → Fin 3, inferInstance, Measure.pi (fun _ : Fin n => nu206861 q), inferInstance,
    fun j ω => vals206861 a (ω j), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_pi (X := fun _ => vals206861 a)
      (fun _ => (Measurable.of_discrete).aemeasurable)
  · intro j
    exact Measurable.of_discrete.comp (measurable_pi_apply j)
  · intro j ω
    exact hvals206861 a (ω j)
  · intro j
    rw [hmap j, hmapneg j, map206861, mapneg206861]
    abel
  · intro j
    have := eLp206861 (r := p) n j hq0.le hq1 hpos (by linarith)
    rw [this, k1]
    simp
  · intro j
    have := eLp206861 (r := 2) n j hq0.le hq1 hpos (by norm_num)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, this, k2]
  · intro hw j v hv
    have hq1' : q < 1 := Real.rpow_lt_one hw0.le hw hexp
    have hmeas : Measurable (fun ω : Fin n → Fin 3 => vals206861 a (ω j)) :=
      Measurable.of_discrete.comp (measurable_pi_apply j)
    have : (Measure.pi (fun _ : Fin n => nu206861 q))
        ((fun ω : Fin n → Fin 3 => vals206861 a (ω j)) ⁻¹' {v}) =
        ((Measure.pi (fun _ : Fin n => nu206861 q)).map
          (fun ω => vals206861 a (ω j))) {v} :=
      (Measure.map_apply hmeas (measurableSet_singleton v)).symm
    rw [this, hmap j, map206861]
    have hne : a ≠ 0 := hpos.ne'
    have hne2 : -a ≠ 0 := neg_ne_zero.mpr hne
    have hne3 : -a ≠ a := by intro h; apply hne; linarith
    have hr1 : 0 < ENNReal.ofReal (q / 2) := ENNReal.ofReal_pos.mpr (by linarith)
    have hr2 : 0 < ENNReal.ofReal (1 - q) := ENNReal.ofReal_pos.mpr (by linarith)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · simp [Measure.dirac_apply', hne, hne3, hr1]
    · simp [Measure.dirac_apply', hne, hne2, hr2]
    · simp [Measure.dirac_apply', hne, hne3, hr1]

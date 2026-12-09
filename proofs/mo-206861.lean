import OMAStatements.S_mo_206861
import Mathlib

-- Problem: mo-206861
-- Upstream: https://mathoverflow.net/questions/206861
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux206861

open MeasureTheory ProbabilityTheory

noncomputable def val (a : ℝ) : Fin 3 → ℝ := ![-a, 0, a]

noncomputable def nu (q : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (q / 2) • Measure.dirac 0 + ENNReal.ofReal (1 - q) • Measure.dirac 1
    + ENNReal.ofReal (q / 2) • Measure.dirac 2

noncomputable def rho (a q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (q / 2) • Measure.dirac (-a) + ENNReal.ofReal (1 - q) • Measure.dirac 0
    + ENNReal.ofReal (q / 2) • Measure.dirac a

lemma val_meas (a : ℝ) : Measurable (val a) := Measurable.of_discrete

lemma val_mem (a : ℝ) (i : Fin 3) : val a i ∈ ({-a, 0, a} : Set ℝ) := by
  fin_cases i <;> simp [val]

lemma map_val (a q : ℝ) : (nu q).map (val a) = rho a q := by
  unfold nu rho
  rw [Measure.map_add _ _ (val_meas a), Measure.map_add _ _ (val_meas a),
    Measure.map_smul, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' (val_meas a), Measure.map_dirac' (val_meas a),
    Measure.map_dirac' (val_meas a)]
  simp [val]

lemma map_neg_val (a q : ℝ) : (nu q).map (fun i => - val a i) = rho a q := by
  have hm : Measurable (fun i => - val a i) := Measurable.of_discrete
  unfold nu rho
  rw [Measure.map_add _ _ hm, Measure.map_add _ _ hm,
    Measure.map_smul, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm, Measure.map_dirac' hm, Measure.map_dirac' hm]
  simp [val]
  abel

lemma nu_prob (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : IsProbabilityMeasure (nu q) := by
  constructor
  unfold nu
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [show q / 2 + (1 - q) + q / 2 = 1 by ring]
  simp

lemma elp (a q r : ℝ) (ha0 : 0 < a) (hr : 0 < r) (hq0 : 0 ≤ q) :
    eLpNorm (val a) (ENNReal.ofReal r) (nu q) = ENNReal.ofReal (q * a ^ r) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]
  unfold nu
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    lintegral_dirac]
  congr 1
  have e0 : val a 0 = -a := by simp [val]
  have e1 : val a 1 = 0 := by simp [val]
  have e2 : val a 2 = a := by simp [val]
  rw [e0, e1, e2, enorm_neg, Real.enorm_eq_ofReal ha0.le, ENNReal.ofReal_rpow_of_pos ha0]
  simp only [enorm_zero, ENNReal.zero_rpow_of_pos hr, smul_eq_mul, mul_zero, add_zero]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

lemma rho_pos (a q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ v ∈ ({-a, 0, a} : Set ℝ), 0 < rho a q {v} := by
  intro v hv
  have h1 : 0 < ENNReal.ofReal (q / 2) := by simp [hq0]
  have h2 : 0 < ENNReal.ofReal (1 - q) := by simp [hq1]
  unfold rho
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rcases hv with rfl | rfl | rfl
  · have : (Measure.dirac (-a) : Measure ℝ) {-a} = 1 := by simp
    rw [this]; simp [hq0]
  · have : (Measure.dirac (0:ℝ) : Measure ℝ) {0} = 1 := by simp
    rw [this]; simp [hq1]
  · have : (Measure.dirac v : Measure ℝ) {v} = 1 := by simp
    rw [this]; simp [hq0]

end OMA.Aux206861

open MeasureTheory ProbabilityTheory OMA.Aux206861 in
theorem OMA.solution : type_of% @OMA.S_mo_206861.main := by
  intro p w hp1 hp2 hw0 hw1 n a ha
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw0 hw1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
  have ha0 : 0 < a := by linarith
  have hq0 : 0 < a ^ (-p) := Real.rpow_pos_of_pos ha0 _
  have hq1 : a ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by linarith)
  have hqp : a ^ (-p) * a ^ p = 1 := by rw [← Real.rpow_add ha0]; simp
  have hq2 : a ^ (-p) * a ^ (2:ℝ) = (1 / w) ^ (2:ℝ) := by
    rw [← Real.rpow_add ha0, ha, ← Real.rpow_mul hw0.le, one_div, Real.inv_rpow hw0.le,
      ← Real.rpow_neg hw0.le]
    congr 1
    have : (2:ℝ) - p ≠ 0 := by linarith
    field_simp
    ring
  have := nu_prob (a ^ (-p)) hq0.le hq1
  have hmap : ∀ j : Fin n, (Measure.pi (fun _ : Fin n => nu (a ^ (-p)))).map
      (fun ω => ω j) = nu (a ^ (-p)) := fun j =>
    (measurePreserving_eval (fun _ : Fin n => nu (a ^ (-p))) j).map_eq
  have hmapf : ∀ j : Fin n, (Measure.pi (fun _ : Fin n => nu (a ^ (-p)))).map
      (fun ω => val a (ω j)) = rho a (a ^ (-p)) := by
    intro j
    have h := Measure.map_map (μ := Measure.pi (fun _ : Fin n => nu (a ^ (-p))))
      (val_meas a) (measurable_pi_apply j)
    rw [hmap j, map_val] at h
    exact h.symm
  have hnorm : ∀ (j : Fin n) (r : ENNReal),
      eLpNorm (fun ω : Fin n → Fin 3 => val a (ω j)) r
        (Measure.pi (fun _ : Fin n => nu (a ^ (-p)))) = eLpNorm (val a) r (nu (a ^ (-p))) := by
    intro j r
    have h := eLpNorm_map_measure (p := r)
      (μ := Measure.pi (fun _ : Fin n => nu (a ^ (-p)))) (f := fun ω => ω j) (g := val a)
      (val_meas a).aestronglyMeasurable (measurable_pi_apply j).aemeasurable
    rw [hmap j] at h
    rw [h]
    rfl
  refine ⟨Fin n → Fin 3, inferInstance, Measure.pi (fun _ => nu (a ^ (-p))), inferInstance,
    fun j ω => val a (ω j), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_pi (X := fun _ : Fin n => val a) (fun _ => (val_meas a).aemeasurable)
  · intro j
    exact (val_meas a).comp (measurable_pi_apply j)
  · intro j ω
    exact val_mem a (ω j)
  · intro j
    have h := Measure.map_map (μ := Measure.pi (fun _ : Fin n => nu (a ^ (-p))))
      (g := fun i => - val a i) Measurable.of_discrete (measurable_pi_apply j)
    rw [hmap j, map_neg_val] at h
    rw [hmapf j]
    exact h
  · intro j
    rw [hnorm, elp a _ p ha0 (by linarith) hq0.le, hqp]
    simp
  · intro j
    rw [hnorm, show (2 : ENNReal) = ENNReal.ofReal 2 by simp,
      elp a _ 2 ha0 (by norm_num) hq0.le, hq2,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul (by positivity)]
    norm_num
  · intro hw j v hv
    have ha1' : 1 < a := by
      rw [ha]
      exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hw0 hw
        (div_neg_of_neg_of_pos (by norm_num) (by linarith))
    have hq1' : a ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha1' (by linarith)
    have := rho_pos a _ hq0 hq1' v hv
    have hm : Measurable (fun ω : Fin n → Fin 3 => val a (ω j)) :=
      (val_meas a).comp (measurable_pi_apply j)
    rw [← hmapf j, Measure.map_apply hm (measurableSet_singleton v)] at this
    exact this

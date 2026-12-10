import OMAStatements.S_mo_176635
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Proof_S_mo_176635

noncomputable def q0 (p : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ∑' x : ℝ, p.toMeasure {x}

noncomputable def q1 (p : ProbabilityMeasure ℝ) : ℝ :=
  (q0 p).toReal

def atoms (p : ProbabilityMeasure ℝ) : Set ℝ :=
  {x | p.toMeasure {x} ≠ 0}

lemma q2 (p : ProbabilityMeasure ℝ) : q0 p ≤ 1 := by
  rw [q0, ENNReal.tsum_eq_iSup_sum, iSup_le_iff]
  intro s
  rw [sum_measure_singleton, ← measure_univ (μ := p.toMeasure)]
  exact measure_mono (subset_univ _)

lemma q3 (p : ProbabilityMeasure ℝ) :
    q0 p = p.toMeasure (atoms p) := by
  have hcount : (atoms p).Countable :=
    Summable.countable_support_ennreal ((q2 p).trans_lt ENNReal.one_lt_top).ne
  have hsum : (∑' x : atoms p, p.toMeasure {(x : ℝ)}) = q0 p :=
    tsum_subtype_eq_of_support_subset (fun _ hx => hx)
  rw [← hsum]
  exact tsum_measure_preimage_singleton (μ := p.toMeasure) (f := id) hcount
    (fun x _ => (measurableSet_singleton x).preimage measurable_id)

lemma q4 : Measurable (ProbabilityMeasure.toMeasure (Ω := ℝ)) :=
  measurable_subtype_coe

noncomputable def q5 : Kernel (ProbabilityMeasure ℝ) ℝ where
  toFun := ProbabilityMeasure.toMeasure
  measurable' := q4

instance : IsMarkovKernel q5 where
  isProbabilityMeasure p := inferInstanceAs (IsProbabilityMeasure p.toMeasure)

lemma q6 :
    Measurable fun u : ProbabilityMeasure ℝ × ℝ => u.1.toMeasure {u.2} := by
  let diagonal : Set ((ProbabilityMeasure ℝ × ℝ) × ℝ) :=
    {v | v.1.2 = v.2}
  have hdiag : MeasurableSet diagonal :=
    measurableSet_eq_fun measurable_fst.snd measurable_snd
  have hsection (u : ProbabilityMeasure ℝ × ℝ) :
      Prod.mk u ⁻¹' diagonal = {u.2} := by
    ext x
    simp [diagonal, eq_comm]
  change Measurable fun u : ProbabilityMeasure ℝ × ℝ => q5 u.1 {u.2}
  simpa only [hsection, Kernel.comap_apply] using
    (Kernel.measurable_kernel_prodMk_left
      (κ := q5.comap Prod.fst measurable_fst) hdiag)

lemma q7 : Measurable q1 := by
  have hset : MeasurableSet {u : ProbabilityMeasure ℝ × ℝ | u.1.toMeasure {u.2} ≠ 0} :=
    (measurableSet_eq_fun q6 measurable_const).compl
  have hm : Measurable fun p : ProbabilityMeasure ℝ => p.toMeasure (atoms p) :=
    Kernel.measurable_kernel_prodMk_left (κ := q5) hset
  unfold q1
  simp_rw [q3]
  exact hm.ennreal_toReal

lemma q8 (p : ProbabilityMeasure ℝ) : q1 p ∈ Icc 0 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  change (q0 p).toReal ≤ 1
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (q2 p)

lemma q9 (w : ℕ → ℝ≥0∞) (p : ℕ → ProbabilityMeasure ℝ)
    (q : ProbabilityMeasure ℝ) (hw : (∑' n, w n) = 1)
    (hq : q.toMeasure = Measure.sum (fun n => w n • (p n).toMeasure)) :
    q1 q = ∑' n, (w n).toReal * q1 (p n) := by
  have hmass : q0 q = ∑' n, w n * q0 (p n) := by
    simp_rw [q0, hq, Measure.sum_apply _ (measurableSet_singleton _),
      Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
  have hwfin (n : ℕ) : w n ≠ ∞ := by
    have h : w n ≤ 1 := hw ▸ ENNReal.le_tsum n
    exact (h.trans_lt ENNReal.one_lt_top).ne
  have hfin (n : ℕ) : w n * q0 (p n) ≠ ∞ :=
    ENNReal.mul_ne_top (hwfin n) ((q2 (p n)).trans_lt ENNReal.one_lt_top).ne
  simp only [q1, hmass, ENNReal.tsum_toReal_eq hfin, ENNReal.toReal_mul]

noncomputable def qa : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc (0 : ℝ) 1), ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    norm_num⟩⟩

lemma qb : Measurable (diracProba (X := ℝ)) :=
  Measure.measurable_dirac.subtype_mk

lemma qc (x : ℝ) : q1 (diracProba x) = 1 := by
  have hx : x ∈ atoms (diracProba x) := by
    simp [atoms]
  rw [q1, q3, diracProba_toMeasure_apply_of_mem hx,
    ENNReal.toReal_one]

lemma qd : q1 qa = 0 := by
  have hzero (x : ℝ) : qa.toMeasure {x} = 0 := by
    have h := Measure.restrict_le_self (s := Icc (0 : ℝ) 1) (μ := volume)
    exact nonpos_iff_eq_zero.mp ((h {x}).trans_eq (measure_singleton x))
  simp [q1, q0, hzero]

lemma qe :
    ∃ ν : ProbabilityMeasure (ProbabilityMeasure ℝ),
      ν.toMeasure.bind ProbabilityMeasure.toMeasure = qa.toMeasure ∧
      q1 qa ≠ ∫ p, q1 p ∂ν.toMeasure := by
  refine ⟨qa.map qb.aemeasurable, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, Measure.bind, Measure.map_map q4
      qb]
    change Measure.bind qa.toMeasure Measure.dirac = qa.toMeasure
    exact Measure.bind_dirac
  · rw [ProbabilityMeasure.toMeasure_map,
      integral_map qb.aemeasurable q7.aestronglyMeasurable,
      qd]
    simp only [qc, integral_const, probReal_univ, one_smul]
    exact zero_ne_one

end Proof_S_mo_176635

theorem OMA.solution : type_of% @OMA.S_mo_176635.main := by
  open Proof_S_mo_176635 in
    obtain ⟨ν, hbind, hne⟩ := qe
    exact ⟨q1, q7, q8,
      q9, ν, qa, hbind, hne⟩

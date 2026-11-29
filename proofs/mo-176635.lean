import OMAStatements.S_mo_176635

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace OMA

private noncomputable def mass (μ : Measure ℝ) : ℝ≥0∞ := ∑' x : ℝ, μ {x}

private theorem mass_le (μ : Measure ℝ) : mass μ ≤ μ univ := by
  rw [mass, ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s => by
    rw [sum_measure_singleton]
    exact measure_mono (subset_univ _)

private theorem mass_eq (p : ProbabilityMeasure ℝ) :
    mass p.toMeasure = p.toMeasure {x | 0 < p.toMeasure {x}} := by
  classical
  let S : Set ℝ := {x | 0 < p.toMeasure {x}}
  have hS : S.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := p.toMeasure) (fun x => measurableSet_singleton x)
    (fun x y h => disjoint_singleton.mpr h)
  let := hS.to_subtype
  have hU : (⋃ x : S, {(x : ℝ)}) = S := by
    ext x
    simp
  calc
    mass p.toMeasure = ∑' x : S, p.toMeasure {(x : ℝ)} := by
      rw [mass, tsum_subtype S (fun x : ℝ => p.toMeasure {x})]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ S
      · simp [hx]
      · simpa [hx, S] using nonpos_iff_eq_zero.mp (not_lt.mp hx)
    _ = p.toMeasure (⋃ x : S, {(x : ℝ)}) := by
      symm
      exact measure_iUnion (fun x y h => disjoint_singleton.mpr
        (fun e => h (Subtype.ext e))) (fun _ => measurableSet_singleton _)
    _ = p.toMeasure S := by rw [hU]

private theorem measurable_mass : Measurable (fun p : ProbabilityMeasure ℝ => mass p.toMeasure) := by
  let eval : Kernel (ProbabilityMeasure ℝ) ℝ :=
    ⟨ProbabilityMeasure.toMeasure, measurable_subtype_coe⟩
  let : IsMarkovKernel eval := ⟨fun p => inferInstanceAs (IsProbabilityMeasure p.toMeasure)⟩
  let κ : Kernel (ProbabilityMeasure ℝ × ℝ) ℝ := eval.comap Prod.fst measurable_fst
  let A : Set ((ProbabilityMeasure ℝ × ℝ) × ℝ) := {q | q.1.2 = q.2}
  have hA : MeasurableSet A := measurableSet_eq_fun measurable_fst.snd measurable_snd
  have hsection (z : ProbabilityMeasure ℝ × ℝ) : Prod.mk z ⁻¹' A = {z.2} := by
    ext y
    simp [A, eq_comm]
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) hA
  simp_rw [hsection, κ, Kernel.comap_apply] at h
  have h' : Measurable (fun z : ProbabilityMeasure ℝ × ℝ => z.1.toMeasure {z.2}) := h
  let B : Set (ProbabilityMeasure ℝ × ℝ) := {z | 0 < z.1.toMeasure {z.2}}
  have hB : MeasurableSet B := measurableSet_lt measurable_const h'
  have hf : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hB
  convert hf.lintegral_kernel_prod_right' (κ := eval) using 1
  funext p
  rw [mass_eq]
  have he (x : ℝ) : B.indicator (fun _ => (1 : ℝ≥0∞)) (p, x) =
      ({y | 0 < p.toMeasure {y}} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞)) x := rfl
  let atoms : Set ℝ := {y | 0 < p.toMeasure {y}}
  have ham : MeasurableSet atoms := measurable_prodMk_left hB
  change p.toMeasure atoms = ∫⁻ x, B.indicator (fun _ => (1 : ℝ≥0∞)) (p, x) ∂p.toMeasure
  simp only [he]
  rw [lintegral_indicator_const ham, one_mul]

private theorem mass_dirac (x : ℝ) : mass (Measure.dirac x) = 1 := by
  rw [mass, tsum_eq_single x]
  · simp
  · intro y hy
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), Ne.symm hy]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_176635.main := by
  let f (p : ProbabilityMeasure ℝ) := (mass p.toMeasure).toReal
  have hM (p : ProbabilityMeasure ℝ) : mass p.toMeasure ≤ 1 := (mass_le _).trans_eq (measure_univ)
  have hf : Measurable f := measurable_mass.ennreal_toReal
  refine ⟨f, hf, fun p => ⟨ENNReal.toReal_nonneg, ?_⟩, ?_, ?_⟩
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hM p)
  · intro w p q hw hq
    have hsum : mass q.toMeasure = ∑' n, w n * mass (p n).toMeasure := by
      simp only [mass, hq, Measure.sum_apply _ (measurableSet_singleton _), Measure.smul_apply,
        smul_eq_mul]
      rw [ENNReal.tsum_comm]
      simp_rw [ENNReal.tsum_mul_left]
    have hwfinite (n : ℕ) : w n ≠ ⊤ := ((ENNReal.le_tsum n).trans_eq hw |>.trans_lt
      ENNReal.one_lt_top).ne
    have hpfinite (n : ℕ) : mass (p n).toMeasure ≠ ⊤ :=
      ((hM (p n)).trans_lt ENNReal.one_lt_top).ne
    dsimp [f]
    rw [hsum, ENNReal.tsum_toReal_eq (fun n => ENNReal.mul_ne_top (hwfinite n) (hpfinite n))]
    simp only [ENNReal.toReal_mul]
  let μ₀ := (volume : Measure ℝ).restrict (Icc 0 1)
  have : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  let q : ProbabilityMeasure ℝ := ⟨μ₀, inferInstance⟩
  let δ (x : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac x, inferInstance⟩
  have hδ : Measurable δ := Measure.measurable_dirac.subtype_mk
  let m := μ₀.map δ
  let ν : ProbabilityMeasure (ProbabilityMeasure ℝ) := ⟨m, Measure.isProbabilityMeasure_map hδ.aemeasurable⟩
  have hm : Measurable (ProbabilityMeasure.toMeasure : ProbabilityMeasure ℝ → Measure ℝ) :=
    measurable_subtype_coe
  refine ⟨ν, q, ?_, ?_⟩
  · change Measure.join (m.map ProbabilityMeasure.toMeasure) = μ₀
    rw [Measure.map_map hm hδ]
    exact Measure.join_map_dirac μ₀
  · have hq : f q = 0 := by
      change (∑' x : ℝ, μ₀ {x}).toReal = 0
      simp
    have hint : (∫ p, f p ∂ν.toMeasure) = 1 := by
      change (∫ p, f p ∂μ₀.map δ) = 1
      rw [integral_map hδ.aemeasurable hf.aestronglyMeasurable]
      have hδf (x : ℝ) : f (δ x) = 1 := by simp [f, δ, mass_dirac]
      simp [hδf]
    simp [hq, hint]

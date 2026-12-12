import OMAStatements.S_mo_209849
open MeasureTheory Set Filter
open scoped ENNReal
namespace OMA.S_mo_209849
noncomputable section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
  {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]

private lemma peak_le (x : Fin n → ℝ) (b : ℝ) : peak x ≤ b ↔ ∀ i, x i ≤ b := by
  simp [peak, Finset.sup'_le_iff]

private lemma peak_meas : Measurable (peak (n := n)) := by
  have h : peak (n := n) = Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n => fun x : Fin n → ℝ => x i) := by
    ext x
    simp [peak, Finset.sup'_apply]
  rw [h]
  exact Finset.measurable_sup' _ fun i _ => measurable_pi_apply i

omit [IsProbabilityMeasure μ] [NeZero n] [IsProbabilityMeasure ν] in
private lemma coord_int (hμ : Integrable id μ) (h : Same μ ν) (i : Fin n) :
    Integrable (fun x => x i) ν := by
  rw [← h i] at hμ
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp hμ

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private lemma peak_int (hμ : Integrable id μ) (h : Same μ ν) : Integrable peak ν := by
  have hi := integrable_finsetSum (μ := ν) (f := fun i x => |x i|)
    Finset.univ (fun i _ => (coord_int hμ h i).abs)
  apply hi.mono' peak_meas.aestronglyMeasurable
  filter_upwards with x
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  rw [Real.norm_eq_abs, peak, he]
  exact Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) hi

private lemma positive (hμ : Integrable id μ) (h : Same μ ν)
    (b : ℝ) (hb : ∀ᵐ x ∂μ, x ≤ b) (t : ℝ) (ht : 0 < t) :
    let p := ν.real {x | t < |peak x - ∫ y, peak y ∂ν|}
    let d := b - ∫ x, x ∂μ
    p ≤ min 1 (d / t) ∧ (d ≤ t → p ≤ μ.real (Iio (b - t))) := by
  intro p d
  have hi := peak_int hμ h
  have h0 : (∫ x, x ∂μ) ≤ ∫ y, peak y ∂ν := by
    have he : (∫ x, x ∂μ) = ∫ x, x 0 ∂ν := by
      rw [← h 0]
      exact integral_map (φ := fun x : Fin n → ℝ => x 0) (measurable_pi_apply 0).aemeasurable
        measurable_id.aestronglyMeasurable
    rw [he]
    exact integral_mono (coord_int hμ h 0) hi fun x =>
      Finset.le_sup' x (Finset.mem_univ 0)
  have hc : ∀ᵐ x ∂ν, peak x ≤ b := by
    simp only [peak_le, ae_all_iff]
    intro i
    rw [← h i] at hb
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Iic).mp hb
  have h1 : (∫ y, peak y ∂ν) ≤ b := by
    simpa using integral_mono_ae hi (integrable_const b) hc
  have sharp (hd : d ≤ t) : p ≤ μ.real (Iio (b - t)) := by
    have eq : μ.real (Iio (b-t)) = ν.real {x | x 0 < b-t} := by
      rw [← h 0, measureReal_def, Measure.map_apply (measurable_pi_apply 0) measurableSet_Iio]
      rfl
    rw [eq]
    apply ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae _)
    filter_upwards [hc] with x hx hx'
    have hz : x 0 ≤ peak x := Finset.le_sup' x (Finset.mem_univ 0)
    change x 0 < b - t
    dsimp [d] at hd
    rcases lt_abs.mp hx' with hh | hh <;> linarith
  have hp : p ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (μ := ν)
      (subset_univ {x | t < |peak x - ∫ y, peak y ∂ν|})
  refine ⟨le_min hp ?_, sharp⟩
  by_cases hd : d ≤ t
  · apply (sharp hd).trans
    rw [le_div_iff₀ ht, mul_comm]
    have hg : Integrable (fun x => b - x) μ := (integrable_const b).sub hμ
    have hm := mul_meas_ge_le_integral_of_nonneg (f := fun x => b - x)
      (μ := μ) (hb.mono fun x hx => sub_nonneg.mpr hx) hg t
    have hh : (∫ x, b - x ∂μ) = d := by
      rw [integral_sub (integrable_const b) (show Integrable (fun x : ℝ => x) μ from hμ)]
      simp [d]
    rw [hh] at hm
    exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono
      (fun x (hx : x < b-t) => show t ≤ b - x by linarith)) ht.le) hm
  · exact hp.trans ((one_le_div ht).mpr (le_of_not_ge hd))


omit [IsProbabilityMeasure μ] [NeZero n] in
private lemma half_mix (μ₁ μ₂ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (h₁ : Same μ μ₁) (h₂ : Same μ μ₂) :
    ∃ ρ : Measure (Fin n → ℝ), IsProbabilityMeasure ρ ∧ Same μ ρ ∧
      ∀ s, ρ.real s = (μ₁.real s + μ₂.real s) / 2 := by
  let w := (2 : ℝ≥0∞)⁻¹
  refine ⟨w • μ₁ + w • μ₂, ⟨?_⟩, ?_, ?_⟩
  · simp [w, ENNReal.inv_two_add_inv_two]
  · intro i
    rw [Measure.map_add _ _ (measurable_pi_apply i), Measure.map_smul,
      Measure.map_smul, h₁ i, h₂ i, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  · intro s
    have hw : w ≠ ∞ := by simp [w]
    have hf (τ : Measure (Fin n → ℝ)) [IsProbabilityMeasure τ] : (w • τ) s ≠ ∞ :=
      ENNReal.mul_ne_top hw (measure_ne_top τ s)
    rw [measureReal_add_apply (hf μ₁) (hf μ₂), measureReal_ennreal_smul_apply,
      measureReal_ennreal_smul_apply]
    simp [w]
    ring

private lemma low_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ a : ℝ, 0 < μ.real (Iic a) := by
  by_contra! h
  have he : ∀ᵐ x ∂μ, ∀ j : ℕ, ¬ x ≤ (j : ℝ) := by
    apply ae_all_iff.mpr
    intro j
    rw [ae_iff]
    simp only [not_not]
    exact (measureReal_eq_zero_iff (μ := μ) (s := Iic (j : ℝ))).mp
      (le_antisymm (h _) measureReal_nonneg)
  obtain ⟨x, hx⟩ := he.exists
  obtain ⟨j, hj⟩ := exists_nat_gt x
  exact hx j hj.le

private lemma high_prob (hu : ¬ ∃ b : ℝ, ∀ᵐ x ∂μ, x ≤ b) (b : ℝ) :
    ∃ (k : ℕ) (_ : NeZero k),
      1 / 2 ≤ (Measure.pi (fun _ : Fin k => μ)).real {x | b < peak x} := by
  have hp : μ.real (Iic b) < 1 := by
    have hh : μ (Iic b)ᶜ ≠ 0 := fun h => hu ⟨b, ae_iff.mpr h⟩
    have h' : 0 < μ.real (Iic b)ᶜ := ENNReal.toReal_pos hh (measure_ne_top _ _)
    rw [probReal_compl_eq_one_sub measurableSet_Iic] at h'
    linarith
  obtain ⟨k, hk, hk'⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    measureReal_nonneg hp).eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))
    |>.and (eventually_gt_atTop 0)).exists
  let _ : NeZero k := ⟨hk'.ne'⟩
  refine ⟨k, inferInstance, ?_⟩
  have he : {x : Fin k → ℝ | b < peak x} = (univ.pi (fun _ => Iic b))ᶜ := by
    ext x
    simp only [mem_ofPred_eq, ← not_le, peak_le, mem_compl_iff, Set.mem_pi, mem_univ,
      true_implies, mem_Iic]
  rw [he, probReal_compl_eq_one_sub (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Iic),
    measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]
  change (μ (Iic b)).toReal ^ k < 1 / 2 at hk
  linarith


private lemma diagonal (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) [NeZero n] :
    ∃ σ : Measure (Fin n → ℝ), IsProbabilityMeasure σ ∧ Same μ σ ∧
      ∀ a, σ.real {x | peak x ≤ a} = μ.real (Iic a) := by
  let f : ℝ → Fin n → ℝ := fun x _ => x
  have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_id
  refine ⟨μ.map f, Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hf]
    exact Measure.map_id
  · intro a
    rw [measureReal_def, Measure.map_apply hf (measurableSet_le peak_meas measurable_const)]
    have eq : f ⁻¹' {x | peak x ≤ a} = Iic a := by
      ext x
      simp [peak_le, f]
    rw [eq, measureReal_def]

end
end OMA.S_mo_209849

open OMA.S_mo_209849

theorem OMA.solution : type_of% @OMA.S_mo_209849.main := by
  intro μ hp hμ
  constructor
  · intro n hn ν hv h
    exact ⟨peak_int hμ h, positive hμ h⟩
  · intro hu
    obtain ⟨a, ha⟩ := low_mass μ
    refine ⟨min (μ.real (Iic a) / 2) (1/4), by positivity, ?_⟩
    intro t ht
    obtain ⟨k, hk, hh⟩ := high_prob hu (a + 2*t)
    obtain ⟨σ, hσ, hσ', hlow⟩ := diagonal μ k
    let π := Measure.pi (fun _ : Fin k => μ)
    have hπ : Same μ π := fun i => (measurePreserving_eval (fun _ : Fin k => μ) i).map_eq
    obtain ⟨ρ, hρ, hs, havg⟩ := half_mix σ π hσ' hπ
    refine ⟨k, hk, ρ, hρ, hs, peak_int hμ hs, ?_⟩
    intro c
    rw [havg]
    by_cases hc : a + t < c
    · apply (min_le_left _ _).trans
      rw [← hlow]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply le_add_of_le_of_nonneg _ measureReal_nonneg
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      change t < |peak x - c|
      change peak x ≤ a at hx
      apply lt_abs.mpr
      right
      linarith
    · apply (min_le_right _ _).trans
      have hh' : 1 / 2 ≤ π.real {x | t < |peak x - c|} := by
        apply hh.trans
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro x hx
        change t < |peak x - c|
        change a + 2*t < peak x at hx
        apply lt_abs.mpr
        left
        linarith
      linarith [measureReal_nonneg (μ := σ) (s := {x | t < |peak x - c|})]



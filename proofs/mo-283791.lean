import OMAStatements.S_mo_283791

/-!
# Probability that three random stick pieces form a triangle

We prove `OMA.S_mo_283791.main`: the Lebesgue measure of `triangleCuts` in
`[0, 1]^2` equals `1 / 4`. We decompose `triangleCuts` into two disjoint
triangles symmetric under `Prod.swap`, each having measure `1 / 8` by Fubini.
-/

open MeasureTheory Set

namespace OMA.P_mo_283791

private def T1 : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < 1 / 2 ∧ 1 / 2 < p.2 ∧ p.2 < p.1 + 1 / 2}

private def T2 : Set (ℝ × ℝ) :=
  Prod.swap ⁻¹' T1

private lemma T1_measurable : MeasurableSet T1 := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} :=
    measurableSet_le measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 < 1 / 2} :=
    measurableSet_lt measurable_fst measurable_const
  have h3 : MeasurableSet {p : ℝ × ℝ | 1 / 2 < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h4 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1 + 1 / 2} :=
    measurableSet_lt measurable_snd (measurable_fst.add measurable_const)
  simpa [T1, ofPred_and] using h1.inter (h2.inter (h3.inter h4))

private lemma T2_measurable : MeasurableSet T2 :=
  T1_measurable.preimage measurable_swap

private lemma disjoint_T1_T2 : Disjoint T1 T2 := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  simp only [T2, mem_preimage, T1, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap] at hp2
  rcases hp1 with ⟨_, h1, h2, _⟩
  rcases hp2 with ⟨_, h3, h4, _⟩
  linarith

private lemma triangleCuts_eq : OMA.S_mo_283791.triangleCuts = T1 ∪ T2 := by
  ext p
  rcases le_total p.1 p.2 with h | h
  · simp only [OMA.S_mo_283791.triangleCuts, mem_ofPred_eq, min_eq_left h, max_eq_right h,
      mem_Icc, mem_union, T1, T2, mem_preimage, Prod.fst_swap, Prod.snd_swap]
    constructor
    · intro hp
      left
      refine ⟨hp.1.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2.2], by linarith [hp.2.2.2.1]⟩
    · rintro (hp | hp)
      · refine ⟨⟨hp.1, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith,
          by linarith⟩
      · exfalso; linarith
  · simp only [OMA.S_mo_283791.triangleCuts, mem_ofPred_eq, min_eq_right h, max_eq_left h,
      mem_Icc, mem_union, T1, T2, mem_preimage, Prod.fst_swap, Prod.snd_swap]
    constructor
    · intro hp
      right
      refine ⟨hp.2.1.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2.2], by linarith [hp.2.2.2.1]⟩
    · rintro (hp | hp)
      · exfalso; linarith
      · refine ⟨⟨by linarith, by linarith⟩, ⟨hp.1, by linarith⟩, by linarith, by linarith,
          by linarith⟩

private lemma Ico_ae_eq_Ioc_half :
    (Ico (0 : ℝ) (1 / 2) : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) (1 / 2) := by
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (fun x hx => ?_) (Real.volume_singleton (a := (0 : ℝ)))
    simp only [mem_sdiff, mem_Ico, mem_Ioc, not_and, not_le] at hx
    rcases hx with ⟨⟨hx0, hx1⟩, hnot⟩
    have hxle : x ≤ 0 := by
      by_contra hpos
      have hgt : 0 < x := not_le.mp hpos
      have := hnot hgt
      linarith
    simp [le_antisymm hxle hx0]
  · refine measure_mono_null (fun x hx => ?_) (Real.volume_singleton (a := (1 / 2 : ℝ)))
    simp only [mem_sdiff, mem_Ioc, mem_Ico, not_and, not_lt] at hx
    rcases hx with ⟨⟨hx0, hx1⟩, hnot⟩
    have hge : 1 / 2 ≤ x := hnot (le_of_lt hx0)
    simp [le_antisymm hx1 hge]

private lemma volume_T1 : volume T1 = ENNReal.ofReal (1 / 8) := by
  have hprod : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := rfl
  rw [hprod, Measure.prod_apply T1_measurable]
  have hslice : (fun x : ℝ => volume (Prod.mk x ⁻¹' T1)) =
      Set.indicator (Ico (0 : ℝ) (1 / 2)) (fun x => ENNReal.ofReal x) := by
    ext x
    by_cases hx : x ∈ Ico (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' T1 = Ioo (1 / 2 : ℝ) (x + 1 / 2) := by
        ext y
        simp only [mem_preimage, T1, mem_ofPred_eq, mem_Ioo]
        constructor
        · intro hy; exact ⟨hy.2.2.1, hy.2.2.2⟩
        · intro hy; exact ⟨hx.1, hx.2, hy.1, hy.2⟩
      rw [hset, Real.volume_Ioo, show x + 1 / 2 - 1 / 2 = x by ring]
    · rw [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' T1 = ∅ := by
        ext y
        simp only [mem_preimage, T1, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hx0 hx12 _ _
        exact hx ⟨hx0, hx12⟩
      rw [hset, measure_empty]
  rw [hslice, lintegral_indicator measurableSet_Ico, setLIntegral_congr Ico_ae_eq_Ioc_half]
  have hint : Integrable (fun x : ℝ => x) (volume.restrict (Ioc (0 : ℝ) (1 / 2))) :=
    (continuous_id.intervalIntegrable (μ := volume) 0 (1 / 2)).1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (1 / 2))] (fun x : ℝ => x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact le_of_lt hx.1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_id]
  norm_num

end OMA.P_mo_283791

/-- Proof of `OMA.S_mo_283791.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  rw [OMA.P_mo_283791.triangleCuts_eq,
    measure_union OMA.P_mo_283791.disjoint_T1_T2 OMA.P_mo_283791.T2_measurable]
  have hswap : volume OMA.P_mo_283791.T2 = volume OMA.P_mo_283791.T1 :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).measure_preimage
      OMA.P_mo_283791.T1_measurable.nullMeasurableSet
  rw [hswap, OMA.P_mo_283791.volume_T1, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  have hquarter : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hquarter]
  congr 1
  norm_num

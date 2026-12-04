import OMAStatements.S_mo_297474

open MeasureTheory Set OMA.S_mo_297474
open scoped ENNReal

namespace OMA.X_mo_297474

private noncomputable def expMass (μ : Measure ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ

private theorem expMass_mono (μ : Measure ℝ) {g h : ℝ → ℝ} (hle : ∀ x, g x ≤ h x) :
    expMass μ g ≤ expMass μ h :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hle x))

private theorem expMass_le_add {μ : Measure ℝ} {g h k : ℝ → ℝ} (hh : AEMeasurable h μ)
    (hle : ∀ x, Real.exp (g x) ≤ Real.exp (h x) + Real.exp (k x)) :
    expMass μ g ≤ expMass μ h + expMass μ k := by
  unfold expMass
  rw [← lintegral_add_left' hh.exp.ennreal_ofReal]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (Real.exp (g x)) ≤
    ENNReal.ofReal (Real.exp (h x)) + ENNReal.ofReal (Real.exp (k x))
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hle x)

private theorem expMass_max {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : AEMeasurable g μ) :
    expMass μ (fun x => max 0 (g x)) < ⊤ ↔ expMass μ g < ⊤ := by
  constructor
  · exact lt_of_le_of_lt (expMass_mono μ fun x => le_max_right 0 (g x))
  · intro h
    have hzero : expMass μ (fun _ => 0) < ⊤ := by
      simp [expMass, lintegral_const, measure_lt_top]
    have hle : expMass μ (fun x => max 0 (g x)) ≤
        expMass μ g + expMass μ (fun _ => 0) := by
      apply expMass_le_add hg
      intro x
      by_cases hx : 0 ≤ g x
      · rw [max_eq_right hx]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [max_eq_left (le_of_not_ge hx)]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨h, hzero⟩)

private theorem moment_eq_expMass {μ : Measure ℝ} {g : ℝ → ℝ} (hg : AEMeasurable g μ)
    (hpos : ∀ x, 0 ≤ g x) : momentSeries μ g = expMass μ g := by
  unfold momentSeries expMass
  rw [← lintegral_tsum (μ := μ) (f := fun (k : ℕ) x => ENNReal.ofReal (g x ^ k / (k.factorial : ℝ)))
    (fun k => ((hg.pow_const k).div_const (k.factorial : ℝ)).ennreal_ofReal)]
  congr 1
  funext x
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (pow_nonneg (hpos x) k)
    (Nat.cast_nonneg _)) (NormedSpace.expSeries_div_summable (g x))).symm

private theorem memLp_top_iff_bound {μ : Measure ℝ} {g : ℝ → ℝ} (hg : AEMeasurable g μ) :
    MemLp g ⊤ μ ↔ ∃ C : ℝ, ∀ᵐ x ∂μ, |g x| ≤ C := by
  constructor
  · intro h
    have hsup : eLpNormEssSup g μ < ⊤ := by simpa only [eLpNorm_exponent_top] using h.2
    obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hsup
    refine ⟨(C : ℝ), ?_⟩
    filter_upwards [hC] with x hx
    exact_mod_cast hx
  · rintro ⟨C, hC⟩
    exact memLp_top_of_bound hg.aestronglyMeasurable C (by simpa [Real.norm_eq_abs] using hC)

end OMA.X_mo_297474

open OMA.X_mo_297474

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_297474.main := by
  intro a b f
  let μ := volume.restrict (Ioo a b)
  change AEMeasurable f μ → _
  intro hf
  have hmeas (m : ℝ) (hm : 0 < m) : AEMeasurable (fun x => m ^ f x) μ := by
    simp_rw [Real.rpow_def_of_pos hm]
    exact (hf.const_mul _).exp
  have hfinite (p : ℝ) (hp : 0 < p) (m : ℝ) (hm : 0 < m) :
      MemLp (fun x => m ^ f x) (ENNReal.ofReal p) μ ↔
        expMass μ (fun x => p * Real.log m * f x) < ⊤ := by
    rw [MemLp, and_iff_right (hmeas m hm).aestronglyMeasurable,
      eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
        (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    have heq (x : ℝ) : ‖m ^ f x‖ₑ ^ p = ENNReal.ofReal (Real.exp (p * Real.log m * f x)) := by
      rw [Real.rpow_def_of_pos hm, Real.enorm_eq_ofReal (Real.exp_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp.le, ← Real.exp_mul]
      congr 2
      ring
    simp_rw [heq, expMass]
  have habs (c : ℝ) (hc : 0 ≤ c) :
      expMass μ (fun x => c * |f x|) < ⊤ ↔
        expMass μ (fun x => c * f x) < ⊤ ∧ expMass μ (fun x => -c * f x) < ⊤ := by
    constructor
    · intro h
      refine ⟨(expMass_mono μ fun x => mul_le_mul_of_nonneg_left (le_abs_self _) hc).trans_lt h,
        (expMass_mono μ fun x => ?_).trans_lt h⟩
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hc
    · rintro ⟨h₁, h₂⟩
      refine (expMass_le_add (hf.const_mul c) (k := fun x => -c * f x) ?_).trans_lt
        (ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)
      intro x
      by_cases hx : 0 ≤ f x
      · rw [abs_of_nonneg hx]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hall (p : ℝ) (hp : 0 < p) :
      (∀ m : ℝ, 0 < m → MemLp (fun x => m ^ f x) (ENNReal.ofReal p) μ) ↔
        ∀ t : ℝ, expMass μ (fun x => t * f x) < ⊤ := by
    constructor
    · intro h t
      have ht : p * (t / p) = t := by field_simp
      simpa only [Real.log_exp, ht] using
        (hfinite p hp (Real.exp (t / p)) (Real.exp_pos _)).mp (h _ (Real.exp_pos _))
    · intro h m hm
      exact (hfinite p hp m hm).mpr (h _)
  have htop (m : ℝ) (hm : 0 < m) :
      MemLp (fun x => m ^ f x) ⊤ μ ↔ ∃ C : ℝ, ∀ᵐ x ∂μ, Real.log m * f x ≤ C := by
    rw [memLp_top_iff_bound (hmeas m hm)]
    simp_rw [Real.rpow_def_of_pos hm, abs_of_nonneg (Real.exp_nonneg _)]
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨Real.log (max C 1), ?_⟩
      filter_upwards [hC] with x hx
      apply Real.exp_le_exp.mp
      rw [Real.exp_log (zero_lt_one.trans_le (le_max_right C 1))]
      exact hx.trans (le_max_left _ _)
    · rintro ⟨C, hC⟩
      exact ⟨Real.exp C, hC.mono (fun _ hx => Real.exp_le_exp.mpr hx)⟩
  refine ⟨?_, htop, ?_⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · intro m hm
      rw [moment_eq_expMass (aemeasurable_const.max (hf.const_mul (p * Real.log m)))
        (fun _ => le_max_left _ _), expMass_max (hf.const_mul _)]
      exact hfinite p hp m hm
    · rw [hall p hp]
      have hmom (c : ℝ) (hc : 0 < c) :
          momentSeries μ (fun x => c * |f x|) = expMass μ (fun x => c * |f x|) :=
        moment_eq_expMass (hf.abs.const_mul _) (fun _ => mul_nonneg hc.le (abs_nonneg _))
      constructor
      · intro h c hc
        rw [hmom c hc]
        exact (habs c hc.le).2 ⟨h c, h (-c)⟩
      · intro h t
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · have hc : 0 < -t := neg_pos.mpr ht
          have he := ((habs (-t) hc.le).mp ((hmom (-t) hc) ▸ h (-t) hc)).2
          simpa only [neg_neg] using he
        · simp [expMass, lintegral_const, measure_lt_top]
        · exact ((habs t ht.le).mp ((hmom t ht) ▸ h t ht)).1
  · rw [memLp_top_iff_bound hf]
    constructor
    · intro h
      obtain ⟨M, hM⟩ := (htop _ (Real.exp_pos 1)).mp (h _ (Real.exp_pos 1))
      obtain ⟨N, hN⟩ := (htop _ (Real.exp_pos (-1))).mp (h _ (Real.exp_pos (-1)))
      refine ⟨max M N, ?_⟩
      filter_upwards [hM, hN] with x hx hy
      simp only [Real.log_exp, one_mul, neg_mul, one_mul] at hx hy
      exact abs_le.mpr ⟨by linarith [le_max_right M N], hx.trans (le_max_left _ _)⟩
    · rintro ⟨C, hC⟩ m hm
      apply (htop m hm).mpr
      refine ⟨|Real.log m| * C, ?_⟩
      filter_upwards [hC] with x hx
      calc
        Real.log m * f x ≤ |Real.log m * f x| := le_abs_self _
        _ = |Real.log m| * |f x| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hx (abs_nonneg _)

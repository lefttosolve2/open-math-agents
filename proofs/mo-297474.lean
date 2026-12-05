import OMAStatements.S_mo_297474

open OMA.S_mo_297474
open scoped BigOperators

open MeasureTheory Set
open scoped ENNReal

private theorem momentExp {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : AEMeasurable g μ) (h : ∀ x, 0 ≤ g x) :
    momentSeries μ g = ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ := by
  rw [momentSeries, ← lintegral_tsum (fun k => (hg.pow_const k |>.div_const _).ennreal_ofReal)]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (pow_nonneg (h x) _) (by positivity))
    (Real.summable_pow_div_factorial (g x))]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem lintegralExpMax {μ : Measure ℝ} [IsFiniteMeasure μ] (g : ℝ → ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ) < ⊤ ↔
    (∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (g x))) ∂μ) < ⊤ := by
  constructor
  · intro h
    refine lt_of_le_of_lt (lintegral_mono (g := fun x => ENNReal.ofReal (Real.exp (g x)) + 1)
      fun x => ?_) ?_
    · calc
        ENNReal.ofReal (Real.exp (max 0 (g x))) ≤ ENNReal.ofReal (Real.exp (g x) + 1) := by
          apply ENNReal.ofReal_le_ofReal
          rcases le_total 0 (g x) with hx | hx
          · rw [max_eq_right hx]
            linarith
          · rw [max_eq_left hx, Real.exp_zero]
            linarith [Real.exp_pos (g x)]
        _ = ENNReal.ofReal (Real.exp (g x)) + 1 := by
          rw [ENNReal.ofReal_add (Real.exp_nonneg _) zero_le_one, ENNReal.ofReal_one]
    · rw [lintegral_add_right _ measurable_const, lintegral_const, one_mul]
      exact ENNReal.add_lt_top.mpr ⟨h, measure_lt_top _ _⟩
  · intro h
    exact lt_of_le_of_lt (lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_max_right _ _))) h

private theorem memLpBound {μ : Measure ℝ} {g : ℝ → ℝ} (hg : AEMeasurable g μ) :
    MemLp g ⊤ μ ↔ ∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C := by
  constructor
  · intro h
    have ht : eLpNormEssSup g μ < ⊤ := by simpa [eLpNorm_exponent_top] using h.2
    obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
    change ∀ᵐ x ∂μ, ‖g x‖₊ ≤ C at hC
    exact ⟨C, hC.mono (fun _ hx => by exact_mod_cast hx)⟩
  · rintro ⟨C, hC⟩
    exact memLp_top_of_bound hg.aestronglyMeasurable C hC

theorem OMA.solution : type_of% @OMA.S_mo_297474.main := by
  intro a b f μ hf
  have htop (m : ℝ) (hm : 0 < m) : MemLp (fun x => m ^ f x) ⊤ μ ↔
      ∃ C : ℝ, ∀ᵐ x ∂μ, Real.log m * f x ≤ C := by
    simp_rw [Real.rpow_def_of_pos hm]
    rw [memLpBound (hf.const_mul _).exp]
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨Real.log (max 1 C), hC.mono fun x hx => ?_⟩
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hx
      apply Real.exp_le_exp.mp
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
      exact hx.trans (le_max_right _ _)
    · rintro ⟨C, hC⟩
      exact ⟨Real.exp C, hC.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr hx⟩
  refine ⟨?_, htop, ?_⟩
  · intro p hp
    have hmem (m : ℝ) (hm : 0 < m) :
        MemLp (fun x => m ^ f x) (ENNReal.ofReal p) μ ↔
        (∫⁻ x, ENNReal.ofReal (Real.exp (p * Real.log m * f x)) ∂μ) < ⊤ := by
      have hmeas : AEMeasurable (fun x => m ^ f x) μ := by
        simp_rw [Real.rpow_def_of_pos hm]
        exact (hf.const_mul _).exp
      rw [MemLp, and_iff_right hmeas.aestronglyMeasurable,
        eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by positivity) ENNReal.ofReal_ne_top]
      rw [ENNReal.toReal_ofReal hp.le]
      suffices h : (∫⁻ x, ‖m ^ f x‖ₑ ^ p ∂μ) =
          ∫⁻ x, ENNReal.ofReal (Real.exp (p * Real.log m * f x)) ∂μ by rw [h]
      apply lintegral_congr
      intro x
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hm.le _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hm.le _) hp.le,
        Real.rpow_def_of_pos hm, ← Real.exp_mul]
      congr 2
      ring
    refine ⟨?_, ?_⟩
    · intro m hm
      rw [hmem m hm, momentExp ((aemeasurable_const).max (hf.const_mul _)) (fun _ => le_max_left _ _)]
      exact lintegralExpMax _
    · constructor
      · intro h c hc
        have hpos := (hmem (Real.exp (c / p)) (Real.exp_pos _)).mp
          (h _ (Real.exp_pos _))
        have hneg := (hmem (Real.exp (-c / p)) (Real.exp_pos _)).mp
          (h _ (Real.exp_pos _))
        rw [Real.log_exp, mul_div_cancel₀ _ hp.ne'] at hpos hneg
        rw [momentExp (hf.abs.const_mul c) (fun _ => mul_nonneg hc.le (abs_nonneg _))]
        refine lt_of_le_of_lt (lintegral_mono (g := fun x =>
          ENNReal.ofReal (Real.exp (c * f x)) + ENNReal.ofReal (Real.exp (-c * f x)))
          fun x => ?_) ?_
        · rcases le_total 0 (f x) with hx | hx
          · rw [abs_of_nonneg hx]
            exact le_add_of_nonneg_right (by positivity)
          · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
            exact le_add_of_nonneg_left (by positivity)
        · rw [lintegral_add_right' _ ((hf.const_mul (-c)).exp.ennreal_ofReal)]
          exact ENNReal.add_lt_top.mpr ⟨hpos, hneg⟩
      · intro h m hm
        rw [hmem m hm]
        let c := |p * Real.log m| + 1
        have hc : 0 < c := by dsimp [c]; positivity
        have h' := h c hc
        rw [momentExp (hf.abs.const_mul c) (fun _ => mul_nonneg hc.le (abs_nonneg _))] at h'
        refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h'
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        calc
          p * Real.log m * f x ≤ |p * Real.log m * f x| := le_abs_self _
          _ = |p * Real.log m| * |f x| := abs_mul _ _
          _ ≤ c * |f x| := mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (abs_nonneg _)
  · rw [memLpBound hf]
    constructor
    · intro h
      obtain ⟨Cp, hp⟩ := (htop (Real.exp 1) (Real.exp_pos _)).mp (h _ (Real.exp_pos _))
      obtain ⟨Cn, hn⟩ := (htop (Real.exp (-1)) (Real.exp_pos _)).mp (h _ (Real.exp_pos _))
      refine ⟨max Cp Cn, ?_⟩
      filter_upwards [hp, hn] with x hx hy
      rw [Real.log_exp, one_mul] at hx
      rw [Real.log_exp, neg_one_mul] at hy
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_max_right Cp Cn], hx.trans (le_max_left _ _)⟩
    · rintro ⟨C, hC⟩ m hm
      refine (htop m hm).mpr ⟨|Real.log m| * C, hC.mono fun x hx => ?_⟩
      rw [Real.norm_eq_abs] at hx
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))

import OMAStatements.S_mo_297474
import Mathlib

/-!
# Moment-series and L^∞ characterizations of S_m^p and S^p

We prove `OMA.S_mo_297474.main` on `μ = volume.restrict (Ioo a b)` (a finite measure):
1. For `0 < p`, `0 < m`, `(m ^ f x) ^ p = exp(p log m · f x)`, and truncation at `0`
   adds at most `1` (`μ univ < ⊤`), while Tonelli (`lintegral_tsum`) identifies
   `∫⁻ exp(g⁺)` with `momentSeries μ g⁺`.
2. Varying `m > 0` matches `c * |f|` via `m = exp(±c/p)` and `c = |p log m| + 1`.
3. For `p = ∞`, `MemLp (m ^ f) ⊤ μ` is boundedness of `Real.log m * f` above `μ`-a.e.,
   and intersecting over `m = exp(1), exp(-1)` recovers `MemLp f ⊤ μ`.
-/

namespace OMA.P_mo_297474

open scoped BigOperators ENNReal
open MeasureTheory Set

private lemma aemeasurable_rpow_const {μ : Measure ℝ} {f : ℝ → ℝ} (hf : AEMeasurable f μ)
    {m : ℝ} (hm : 0 < m) : AEMeasurable (fun x => m ^ f x) μ := by
  have h : (fun x => m ^ f x) = fun x => Real.exp (Real.log m * f x) := by
    ext x
    exact Real.rpow_def_of_pos hm (f x)
  rw [h]
  exact Real.continuous_exp.measurable.comp_aemeasurable (hf.const_mul (Real.log m))

private lemma aemeasurable_exp_comp {μ : Measure ℝ} {g : ℝ → ℝ} (hg : AEMeasurable g μ) :
    AEMeasurable (fun x => Real.exp (g x)) μ :=
  Real.continuous_exp.measurable.comp_aemeasurable hg

private lemma memLp_ofReal_pos_iff {μ : Measure ℝ} {g : ℝ → ℝ} (hg : AEStronglyMeasurable g μ)
    {p : ℝ} (hp : 0 < p) :
    MemLp g (ENNReal.ofReal p) μ ↔ ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ p) ∂μ < ⊤ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [MemLp, and_iff_right hg]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
  rw [ENNReal.toReal_ofReal hp.le]
  have hpow : (0 : ℝ) < 1 / p := one_div_pos.mpr hp
  rw [ENNReal.rpow_lt_top_iff_of_pos hpow]
  have hfn : (fun x => ‖g x‖ₑ ^ p) = fun x => ENNReal.ofReal (‖g x‖ ^ p) := by
    ext x
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hfn]

private lemma lintegral_exp_eq_momentSeries {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : AEMeasurable g μ) (hgnn : ∀ x, 0 ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ) = OMA.S_mo_297474.momentSeries μ g := by
  have hexp : ∀ x, ENNReal.ofReal (Real.exp (g x)) =
      ∑' k : ℕ, ENNReal.ofReal (g x ^ k / k.factorial) := by
    intro x
    have hsum : HasSum (fun k : ℕ => g x ^ k / (k.factorial : ℝ)) (Real.exp (g x)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (g x)
    have hnn : ∀ k : ℕ, 0 ≤ g x ^ k / (k.factorial : ℝ) := fun k =>
      div_nonneg (pow_nonneg (hgnn x) k) (Nat.cast_nonneg _)
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable]
  simp_rw [hexp]
  have hmeas : ∀ k : ℕ, AEMeasurable (fun x => ENNReal.ofReal (g x ^ k / k.factorial)) μ :=
    fun k => ((hg.pow_const k).div_const _).ennreal_ofReal
  exact lintegral_tsum hmeas

private lemma momentSeries_mono {μ : Measure ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ x, 0 ≤ g₁ x) (hle : ∀ x, g₁ x ≤ g₂ x) :
    OMA.S_mo_297474.momentSeries μ g₁ ≤ OMA.S_mo_297474.momentSeries μ g₂ := by
  dsimp [OMA.S_mo_297474.momentSeries]
  refine ENNReal.tsum_le_tsum fun k => lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hg₁ x) (hle x) k) (Nat.cast_nonneg _)

private lemma memLp_rpow_iff_momentSeries {a b : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioo a b)))
    {p m : ℝ} (hp : 0 < p) (hm : 0 < m) :
    MemLp (fun x => m ^ f x) (ENNReal.ofReal p) (volume.restrict (Ioo a b)) ↔
      OMA.S_mo_297474.momentSeries (volume.restrict (Ioo a b))
        (fun x => max 0 (p * Real.log m * f x)) < ⊤ := by
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ]
  have hmeas_pow : AEStronglyMeasurable (fun x => m ^ f x) μ :=
    (aemeasurable_rpow_const hf hm).aestronglyMeasurable
  rw [memLp_ofReal_pos_iff hmeas_pow hp]
  have hnorm_eq : ∀ x, ‖m ^ f x‖ ^ p = Real.exp (p * Real.log m * f x) := fun x => by
    have hpos : 0 < m ^ f x := Real.rpow_pos_of_pos hm (f x)
    rw [Real.norm_of_nonneg hpos.le, Real.rpow_def_of_pos hm, ← Real.exp_mul]
    congr 1
    ring
  simp_rw [hnorm_eq]
  let g : ℝ → ℝ := fun x => max 0 (p * Real.log m * f x)
  have hg_meas : AEMeasurable g μ :=
    (measurable_const.max measurable_id).comp_aemeasurable ((hf.const_mul (p * Real.log m)))
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_max_left 0 _
  rw [← lintegral_exp_eq_momentSeries hg_meas hg_nn]
  have hle1 : ∀ x, Real.exp (p * Real.log m * f x) ≤ Real.exp (g x) := fun x =>
    Real.exp_le_exp.mpr (le_max_right 0 _)
  have hle2 : ∀ x, Real.exp (g x) ≤ Real.exp (p * Real.log m * f x) + 1 := fun x => by
    dsimp [g]
    rcases le_total 0 (p * Real.log m * f x) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, Real.exp_zero]; linarith [Real.exp_pos (p * Real.log m * f x)]
  constructor
  · intro hlt
    have hbound : (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ) ≤
        (∫⁻ x, ENNReal.ofReal (Real.exp (p * Real.log m * f x)) ∂μ) + μ Set.univ := by
      calc
        (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ)
            ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (p * Real.log m * f x)) + 1 ∂μ := by
              refine lintegral_mono fun x => ?_
              calc
                ENNReal.ofReal (Real.exp (g x))
                    ≤ ENNReal.ofReal (Real.exp (p * Real.log m * f x) + 1) :=
                      ENNReal.ofReal_le_ofReal (hle2 x)
                _ = ENNReal.ofReal (Real.exp (p * Real.log m * f x)) + 1 := by
                      rw [ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one, ENNReal.ofReal_one]
        _ = (∫⁻ x, ENNReal.ofReal (Real.exp (p * Real.log m * f x)) ∂μ) + μ Set.univ := by
              rw [lintegral_add_right _ measurable_const, lintegral_one]
    exact lt_of_le_of_lt hbound (ENNReal.add_lt_top.mpr ⟨hlt, measure_lt_top μ _⟩)
  · intro hlt
    have hbound : (∫⁻ x, ENNReal.ofReal (Real.exp (p * Real.log m * f x)) ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle1 x)
    exact lt_of_le_of_lt hbound hlt

private lemma memLp_top_rpow_iff {a b : ℝ} {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioo a b))) {m : ℝ} (hm : 0 < m) :
    MemLp (fun x => m ^ f x) ⊤ (volume.restrict (Ioo a b)) ↔
      ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (Ioo a b)), Real.log m * f x ≤ C := by
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  have hmeas_pow : AEStronglyMeasurable (fun x => m ^ f x) μ :=
    (aemeasurable_rpow_const hf hm).aestronglyMeasurable
  constructor
  · intro hmem
    have htop : eLpNormEssSup (fun x => m ^ f x) μ < ⊤ := hmem.eLpNorm_lt_top
    let K : ℝ := (eLpNormEssSup (fun x => m ^ f x) μ).toReal
    have hK_eq : ENNReal.ofReal K = eLpNormEssSup (fun x => m ^ f x) μ :=
      ENNReal.ofReal_toReal htop.ne
    refine ⟨Real.log (max K 1), ?_⟩
    have hae : ∀ᵐ x ∂μ, ‖m ^ f x‖ₑ ≤ eLpNormEssSup (fun x => m ^ f x) μ := ae_le_essSup
    filter_upwards [hae] with x hx
    rw [← hK_eq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx
    have hpos : 0 < m ^ f x := Real.rpow_pos_of_pos hm (f x)
    rw [Real.norm_of_nonneg hpos.le, Real.rpow_def_of_pos hm] at hx
    have hle : Real.exp (Real.log m * f x) ≤ max K 1 := hx.trans (le_max_left K 1)
    rw [← Real.exp_le_exp, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right K 1))]
    exact hle
  · rintro ⟨C, hC⟩
    refine memLp_top_of_bound hmeas_pow (Real.exp C) ?_
    filter_upwards [hC] with x hx
    have hpos : 0 < m ^ f x := Real.rpow_pos_of_pos hm (f x)
    rw [Real.norm_of_nonneg hpos.le, Real.rpow_def_of_pos hm]
    exact Real.exp_le_exp.mpr hx

private lemma solution_aux : type_of% @OMA.S_mo_297474.main := by
  intro a b f μ hf
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨fun m hm => memLp_rpow_iff_momentSeries hf hp hm, ?_⟩
    constructor
    · intro hm_all c hc
      have hm1 := (memLp_rpow_iff_momentSeries hf hp (Real.exp_pos (c / p))).mp
        (hm_all _ (Real.exp_pos (c / p)))
      have hm2 := (memLp_rpow_iff_momentSeries hf hp (Real.exp_pos (-c / p))).mp
        (hm_all _ (Real.exp_pos (-c / p)))
      have hc1 : ∀ x, p * Real.log (Real.exp (c / p)) * f x = c * f x := fun x => by
        rw [Real.log_exp]; field_simp [hp.ne']
      have hc2 : ∀ x, p * Real.log (Real.exp (-c / p)) * f x = -(c * f x) := fun x => by
        rw [Real.log_exp]; field_simp [hp.ne']
      simp_rw [hc1] at hm1
      simp_rw [hc2] at hm2
      have hm1_int : (∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (c * f x))) ∂μ) < ⊤ := by
        rw [lintegral_exp_eq_momentSeries (aemeasurable_const.max (hf.const_mul c))
          (fun _ => le_max_left 0 _)]
        exact hm1
      have hm2_int : (∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (-(c * f x)))) ∂μ) < ⊤ := by
        have hmeas2 : AEMeasurable (fun x => max 0 (-(c * f x))) μ :=
          aemeasurable_const.max ((hf.const_mul c).neg)
        rw [lintegral_exp_eq_momentSeries hmeas2 (fun _ => le_max_left 0 _)]
        exact hm2
      have htabs : (∫⁻ x, ENNReal.ofReal (Real.exp (c * |f x|)) ∂μ) < ⊤ := by
        have hle : ∀ x, Real.exp (c * |f x|) ≤
            Real.exp (max 0 (c * f x)) + Real.exp (max 0 (-(c * f x))) := fun x => by
          rcases le_total 0 (f x) with hx | hx
          · rw [abs_of_nonneg hx]
            have h1 : Real.exp (c * f x) ≤ Real.exp (max 0 (c * f x)) :=
              Real.exp_le_exp.mpr (le_max_right 0 _)
            linarith [Real.exp_pos (max 0 (-(c * f x)))]
          · rw [abs_of_nonpos hx, show c * -f x = -(c * f x) by ring]
            have h2 : Real.exp (-(c * f x)) ≤ Real.exp (max 0 (-(c * f x))) :=
              Real.exp_le_exp.mpr (le_max_right 0 _)
            linarith [Real.exp_pos (max 0 (c * f x))]
        have hmono : (∫⁻ x, ENNReal.ofReal (Real.exp (c * |f x|)) ∂μ) ≤
            (∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (c * f x))) ∂μ) +
              (∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (-(c * f x)))) ∂μ) := by
          calc
            (∫⁻ x, ENNReal.ofReal (Real.exp (c * |f x|)) ∂μ)
                ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (c * f x))) +
                    ENNReal.ofReal (Real.exp (max 0 (-(c * f x)))) ∂μ := by
                  refine lintegral_mono fun x => ?_
                  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
                  exact ENNReal.ofReal_le_ofReal (hle x)
            _ = (∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (c * f x))) ∂μ) +
                    (∫⁻ x, ENNReal.ofReal (Real.exp (max 0 (-(c * f x)))) ∂μ) :=
                  lintegral_add_left'
                    (aemeasurable_exp_comp
                      ((measurable_const.max measurable_id).comp_aemeasurable
                        (hf.const_mul c))).ennreal_ofReal _
        exact lt_of_le_of_lt hmono (ENNReal.add_lt_top.mpr ⟨hm1_int, hm2_int⟩)
      rwa [← lintegral_exp_eq_momentSeries
        ((hf.abs.const_mul c)) (fun x => mul_nonneg hc.le (abs_nonneg _))]
    · intro hc_all m hm
      rw [memLp_rpow_iff_momentSeries hf hp hm]
      let c : ℝ := |p * Real.log m| + 1
      have hc : 0 < c := by positivity
      have hmono := momentSeries_mono (μ := μ)
        (fun x => le_max_left 0 (p * Real.log m * f x))
        (fun x => by
          apply max_le (mul_nonneg hc.le (abs_nonneg _))
          calc
            p * Real.log m * f x ≤ |p * Real.log m * f x| := le_abs_self _
            _ = |p * Real.log m| * |f x| := abs_mul _ _
            _ ≤ c * |f x| := by
                  gcongr
                  dsimp [c]; linarith)
      exact lt_of_le_of_lt hmono (hc_all c hc)
  · exact fun m hm => memLp_top_rpow_iff hf hm
  · constructor
    · intro hm_all
      obtain ⟨C₁, hC₁⟩ := (memLp_top_rpow_iff hf (Real.exp_pos 1)).mp (hm_all _ (Real.exp_pos 1))
      obtain ⟨C₂, hC₂⟩ := (memLp_top_rpow_iff hf (Real.exp_pos (-1))).mp
        (hm_all _ (Real.exp_pos (-1)))
      refine memLp_top_of_bound hf.aestronglyMeasurable (max C₁ C₂) ?_
      filter_upwards [hC₁, hC₂] with x hx₁ hx₂
      rw [Real.norm_eq_abs, abs_le]
      have hx₁' : f x ≤ C₁ := by simpa [Real.log_exp] using hx₁
      have hx₂' : -f x ≤ C₂ := by simpa [Real.log_exp] using hx₂
      exact ⟨by linarith [le_max_right C₁ C₂], hx₁'.trans (le_max_left _ _)⟩
    · intro hmem m hm
      rw [memLp_top_rpow_iff hf hm]
      have htop : eLpNormEssSup f μ < ⊤ := hmem.eLpNorm_lt_top
      let K : ℝ := (eLpNormEssSup f μ).toReal
      have hK_eq : ENNReal.ofReal K = eLpNormEssSup f μ := ENNReal.ofReal_toReal htop.ne
      refine ⟨|Real.log m| * K, ?_⟩
      have hae : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNormEssSup f μ := ae_le_essSup
      filter_upwards [hae] with x hx
      rw [← hK_eq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        Real.norm_eq_abs] at hx
      calc
        Real.log m * f x ≤ |Real.log m * f x| := le_abs_self _
        _ = |Real.log m| * |f x| := abs_mul _ _
        _ ≤ |Real.log m| * K := by gcongr

end OMA.P_mo_297474

theorem OMA.solution : type_of% @OMA.S_mo_297474.main := OMA.P_mo_297474.solution_aux

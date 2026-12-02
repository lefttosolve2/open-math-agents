import OMAStatements.S_mo_238120
import Mathlib

namespace OMA.P247

open MeasureTheory

theorem keySplit {Ω : Type} {n : MeasurableSpace Ω} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] (hn : n ≤ m0) (φ : Ω → ℝ) (hφ : Integrable φ μ) (c : ℝ) :
    ∃ S : Set Ω, MeasurableSet[n] S ∧
      ∫ x, |μ[φ | n] x - c| ∂μ =
        (∫ x in S, φ x ∂μ - c * μ.real S) - (∫ x in Sᶜ, φ x ∂μ - c * μ.real Sᶜ) := by
  have hgm : StronglyMeasurable[n] (μ[φ | n]) := stronglyMeasurable_condExp
  have hS : MeasurableSet[n] {x | c ≤ μ[φ | n] x} :=
    @measurableSet_le _ _ _ _ _ n _ _ _ _ _ measurable_const hgm.measurable
  refine ⟨_, hS, ?_⟩
  have hS0 : MeasurableSet[m0] {x | c ≤ μ[φ | n] x} := hn _ hS
  have hgi : Integrable (μ[φ | n]) μ := integrable_condExp
  have hint : Integrable (fun x => |μ[φ | n] x - c|) μ := (hgi.sub (integrable_const c)).abs
  rw [← integral_add_compl hS0 hint]
  have h1 : ∫ x in {x | c ≤ μ[φ | n] x}, |μ[φ | n] x - c| ∂μ
      = ∫ x in {x | c ≤ μ[φ | n] x}, (μ[φ | n] x - c) ∂μ :=
    setIntegral_congr_fun hS0 (fun x hx => abs_of_nonneg (sub_nonneg.2 hx))
  have h2 : ∫ x in {x | c ≤ μ[φ | n] x}ᶜ, |μ[φ | n] x - c| ∂μ
      = ∫ x in {x | c ≤ μ[φ | n] x}ᶜ, (c - μ[φ | n] x) ∂μ :=
    setIntegral_congr_fun hS0.compl (fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
      rw [abs_of_neg (sub_neg.2 hx)]; ring)
  rw [h1, h2, integral_sub hgi.integrableOn (integrable_const c).integrableOn,
    integral_sub (integrable_const c).integrableOn hgi.integrableOn,
    setIntegral_condExp hn hφ hS, setIntegral_condExp hn hφ hS.compl]
  simp only [setIntegral_const, smul_eq_mul]
  ring

end OMA.P247

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_238120.main := by
  intro Ω m μ _ a ha X α hX hb hα
  intro d
  have hXi : Integrable X μ := by
    refine Integrable.of_bound hX.aestronglyMeasurable 1 ?_
    filter_upwards [hb] with x hx
    simpa [Real.norm_eq_abs] using hx
  set EX := ∫ x, X x ∂μ with hEX
  -- key covariance bound
  have key : ∀ T : Set Ω, MeasurableSet[a] T →
      |∫ x in T, X x ∂μ - EX * μ.real T| ≤ 2 * α := by
    intro T hT
    have hT0 : MeasurableSet[m] T := ha _ hT
    set σ : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance with hσdef
    have hσ : σ ≤ m := hX.comap_le
    have hXσ : StronglyMeasurable[σ] X :=
      (comap_measurable X).stronglyMeasurable
    set ind : Ω → ℝ := T.indicator (fun _ => (1 : ℝ)) with hind
    have hindi : Integrable ind μ := (integrable_const (1 : ℝ)).indicator hT0
    set c := μ.real T
    have hb' : ∀ᵐ x ∂μ, ‖X x‖ ≤ 1 := by
      filter_upwards [hb] with x hx
      simpa [Real.norm_eq_abs] using hx
    have hpull := condExp_stronglyMeasurable_mul_of_bound hσ hXσ hindi 1 hb'
    have hXind : Integrable (X * ind) μ := by
      refine Integrable.of_bound (hX.aestronglyMeasurable.mul hindi.aestronglyMeasurable) 1 ?_
      filter_upwards [hb] with x hx
      simp only [Pi.mul_apply, hind, Set.indicator, Real.norm_eq_abs]
      split_ifs <;> simp [hx]
    have e1 : ∫ x in T, X x ∂μ = ∫ x, (X * μ[ind | σ]) x ∂μ := by
      rw [← integral_indicator hT0, ← integral_congr_ae hpull, integral_condExp hσ]
      congr 1
      funext x
      simp only [Pi.mul_apply, hind, Set.indicator]
      split_ifs <;> simp
    have hXh : Integrable (X * μ[ind | σ]) μ := integrable_condExp.congr hpull
    have e2 : EX * c = ∫ x, X x * c ∂μ := by rw [integral_mul_const]
    rw [e1, e2, ← integral_sub hXh (hXi.mul_const c)]
    obtain ⟨S, hS, hK⟩ := OMA.P247.keySplit μ hσ ind hindi c
    have hle : |∫ x, ((X * μ[ind | σ]) x - X x * c) ∂μ| ≤ ∫ x, |μ[ind | σ] x - c| ∂μ := by
      refine (abs_integral_le_integral_abs).trans ?_
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
        ((integrable_condExp.sub (integrable_const c)).abs) ?_
      filter_upwards [hb] with x hx
      simp only [Pi.mul_apply]
      rw [← mul_sub, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hx
    have hS0 : MeasurableSet[m] S := hσ _ hS
    have i1 : ∫ x in S, ind x ∂μ = μ.real (T ∩ S) := by
      rw [hind, setIntegral_indicator hT0, setIntegral_const, smul_eq_mul, mul_one,
        Set.inter_comm]
    have i2 : ∫ x in Sᶜ, ind x ∂μ = μ.real (T ∩ Sᶜ) := by
      rw [hind, setIntegral_indicator hT0, setIntegral_const, smul_eq_mul, mul_one,
        Set.inter_comm]
    have a1 := hα T S hT hS
    have a2 := hα T Sᶜ hT hS.compl
    rw [hK, i1, i2] at hle
    have := abs_le.1 a1
    have := abs_le.1 a2
    linarith
  obtain ⟨S, hS, hK⟩ := OMA.P247.keySplit μ ha X hXi EX
  have hd1 : ∫ ω, |d ω| ∂μ ≤ 4 * α := by
    show ∫ ω, |μ[X | a] ω - EX| ∂μ ≤ 4 * α
    rw [hK]
    have k1 := abs_le.1 (key S hS)
    have k2 := abs_le.1 (key Sᶜ hS.compl)
    linarith
  refine ⟨hd1, ?_⟩
  have hdi : Integrable (fun ω => |d ω|) μ := (integrable_condExp.sub (integrable_const EX)).abs
  have hd2 : ∀ᵐ ω ∂μ, |d ω| ≤ 2 := by
    have h1 := ae_bdd_abs_condExp_of_ae_bdd_abs (m := a) hb
    have hE : |EX| ≤ 1 := by
      rw [hEX]
      refine (abs_integral_le_integral_abs).trans ?_
      have : ∫ x, |X x| ∂μ ≤ ∫ x, (1 : ℝ) ∂μ :=
        integral_mono_ae hXi.abs (integrable_const 1) hb
      simpa using this
    filter_upwards [h1] with ω hω
    exact (abs_sub _ _).trans (by linarith)
  have hpt : ∀ᵐ ω ∂μ, Real.exp ((|d ω| / 4) ^ 2) - 1 ≤ |d ω| / 4 := by
    filter_upwards [hd2] with ω hω
    have h0 := abs_nonneg (d ω)
    set t := |d ω|
    have hs0 : 0 ≤ (t / 4) ^ 2 := sq_nonneg _
    have hs1 : (t / 4) ^ 2 ≤ 1 / 4 := by nlinarith
    have hexp := Real.exp_bound_div_one_sub_of_interval hs0 (by linarith)
    have hpos : 0 < 1 - (t / 4) ^ 2 := by linarith
    have : 1 / (1 - (t / 4) ^ 2) ≤ 1 + t / 4 := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  calc ∫ ω, Real.exp ((|d ω| / 4) ^ 2) - 1 ∂μ ≤ ∫ ω, |d ω| / 4 ∂μ := by
        refine integral_mono_of_nonneg ?_ (hdi.div_const 4) hpt
        refine Filter.Eventually.of_forall fun ω => ?_
        show (0 : ℝ) ≤ Real.exp ((|d ω| / 4) ^ 2) - 1
        have := Real.add_one_le_exp ((|d ω| / 4) ^ 2)
        nlinarith [sq_nonneg (|d ω| / 4)]
    _ = (∫ ω, |d ω| ∂μ) / 4 := integral_div _ _
    _ ≤ α := by linarith


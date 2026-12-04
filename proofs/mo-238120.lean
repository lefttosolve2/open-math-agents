import OMAStatements.S_mo_238120
import Mathlib

open MeasureTheory

namespace OMA.P_mo_238120

lemma absDev_eq {Ω : Type} {m : MeasurableSpace Ω} {μ : @Measure Ω m} [IsProbabilityMeasure μ]
    (b : MeasurableSpace Ω) (hb : b ≤ m) {g : Ω → ℝ} (hg : Integrable g μ) :
    MeasurableSet[b] {ω | 0 ≤ μ[g | b] ω - ∫ u, g u ∂μ} ∧
    ∫ ω, |μ[g | b] ω - ∫ u, g u ∂μ| ∂μ =
      2 * ((∫ ω in {ω | 0 ≤ μ[g | b] ω - ∫ u, g u ∂μ}, g ω ∂μ) -
        μ.real {ω | 0 ≤ μ[g | b] ω - ∫ u, g u ∂μ} * ∫ u, g u ∂μ) := by
  set c := ∫ u, g u ∂μ
  set S := {ω | 0 ≤ μ[g | b] ω - c}
  have hS : MeasurableSet[b] S :=
    measurableSet_le stronglyMeasurable_const.measurable
      ((stronglyMeasurable_condExp.sub stronglyMeasurable_const).measurable)
  refine ⟨hS, ?_⟩
  have hSm : MeasurableSet[m] S := hb _ hS
  have hei : Integrable (fun ω => μ[g | b] ω - c) μ := integrable_condExp.sub (integrable_const c)
  have habs : (fun ω => |μ[g | b] ω - c|) =
      fun ω => 2 * S.indicator (fun ω => μ[g | b] ω - c) ω - (μ[g | b] ω - c) := by
    funext ω
    by_cases h : ω ∈ S
    · simp only [Set.indicator_of_mem h]
      have : 0 ≤ μ[g|b] ω - c := h
      rw [abs_of_nonneg this]; ring
    · simp only [Set.indicator_of_notMem h]
      have : ¬ 0 ≤ μ[g|b] ω - c := h
      rw [abs_of_neg (not_le.mp this)]; ring
  rw [habs, integral_sub ((hei.indicator hSm).const_mul 2) hei, integral_const_mul,
    integral_indicator hSm, integral_sub integrable_condExp (integrable_const c), integral_condExp hb,
    integral_sub integrable_condExp.integrableOn (integrable_const c).integrableOn,
    setIntegral_condExp hb hg hS, setIntegral_const, integral_const]
  simp [c]

lemma cov_le {Ω : Type} {m : MeasurableSpace Ω} {μ : @Measure Ω m} [IsProbabilityMeasure μ]
    (A : Set Ω) (hA : MeasurableSet[m] A) (X : Ω → ℝ) (hX : Measurable[m] X)
    (hXb : ∀ᵐ ω ∂μ, |X ω| ≤ 1) (α : ℝ)
    (hα : ∀ B, MeasurableSet[MeasurableSpace.comap X inferInstance] B →
      |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ α) :
    (∫ ω in A, X ω ∂μ) - μ.real A * ∫ u, X u ∂μ ≤ 2 * α := by
  have hb : MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ) ≤ m := hX.comap_le
  have hXint : Integrable X μ :=
    Integrable.of_bound hX.aestronglyMeasurable 1 (hXb.mono fun ω h => by simpa using h)
  set g : Ω → ℝ := A.indicator (fun _ => (1:ℝ)) with hgdef
  have hgint : Integrable g μ := (integrable_const (1:ℝ)).indicator hA
  have hXg : X * g = A.indicator X := by
    funext ω; by_cases h : ω ∈ A <;> simp [g, h]
  have hXgint : Integrable (X * g) μ := by rw [hXg]; exact hXint.indicator hA
  have hXb' : StronglyMeasurable[MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)] X := (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := μ) hXb' hXgint hgint
  set h := μ[g | MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)]
  have hXhint : Integrable (X * h) μ := integrable_condExp.congr hpull
  have hint1 : ∫ ω in A, X ω ∂μ = ∫ ω, (X * h) ω ∂μ := by
    rw [← integral_indicator hA, ← hXg, ← integral_condExp hb (f := X * g)]
    exact integral_congr_ae hpull
  have hg1 : ∫ u, g u ∂μ = μ.real A := integral_indicator_one hA
  obtain ⟨hB, hEq⟩ := absDev_eq (μ := μ) _ hb hgint
  set B := {ω | 0 ≤ μ[g | MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)] ω - ∫ u, g u ∂μ}
  have hBA : ∫ ω in B, g ω ∂μ = μ.real (A ∩ B) := by
    rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have key : (∫ ω in A, X ω ∂μ) - μ.real A * ∫ u, X u ∂μ
      = ∫ ω, X ω * (h ω - ∫ u, g u ∂μ) ∂μ := by
    rw [hint1, hg1, ← integral_const_mul, ← integral_sub hXhint (hXint.const_mul _)]
    congr 1; funext ω; simp only [Pi.mul_apply]; ring
  have hmono : ∫ ω, X ω * (h ω - ∫ u, g u ∂μ) ∂μ ≤ ∫ ω, |h ω - ∫ u, g u ∂μ| ∂μ := by
    have hi : Integrable (fun ω => X ω * (h ω - ∫ u, g u ∂μ)) μ := by
      have := hXhint.sub (hXint.const_mul (∫ u, g u ∂μ))
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.sub_apply, Pi.mul_apply]; ring
    refine integral_mono_ae hi (integrable_condExp.sub (integrable_const _)).abs ?_
    filter_upwards [hXb] with ω hω
    calc X ω * (h ω - ∫ u, g u ∂μ) ≤ |X ω * (h ω - ∫ u, g u ∂μ)| := le_abs_self _
      _ = |X ω| * |h ω - ∫ u, g u ∂μ| := abs_mul _ _
      _ ≤ 1 * |h ω - ∫ u, g u ∂μ| := by gcongr
      _ = |h ω - ∫ u, g u ∂μ| := one_mul _
  have hcov := hα B hB
  rw [key]
  refine hmono.trans ?_
  rw [hEq, hBA, hg1]
  have := (abs_le.mp hcov).2
  rw [mul_comm (μ.real B) (μ.real A)]
  linarith

theorem sol : type_of% @OMA.S_mo_238120.main := by
  intro Ω m μ _ a ha X α hX hXb hα d
  have hXint : Integrable X μ :=
    Integrable.of_bound hX.aestronglyMeasurable 1 (hXb.mono fun ω h => by simpa using h)
  obtain ⟨hA, hEq⟩ := absDev_eq (m := m) (μ := μ) a ha hXint
  have hcov := cov_le (m := m) (μ := μ) _ (ha _ hA) X hX hXb α (fun B hB => hα _ B hA hB)
  have h1 : ∫ ω, |d ω| ∂μ ≤ 4 * α := by
    show ∫ ω, |μ[X | a] ω - ∫ u, X u ∂μ| ∂μ ≤ 4 * α
    rw [hEq]; linarith
  refine ⟨h1, ?_⟩
  have hcb : ∀ᵐ ω ∂μ, |μ[X | a] ω| ≤ 1 := ae_bdd_abs_condExp_of_ae_bdd_abs hXb
  have hEX : |∫ u, X u ∂μ| ≤ 1 := by
    calc |∫ u, X u ∂μ| ≤ ∫ u, |X u| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ u, (1:ℝ) ∂μ := integral_mono_ae hXint.abs (integrable_const _) hXb
      _ = 1 := by simp
  have hdi : Integrable (fun ω => |d ω| / 4) μ :=
    ((integrable_condExp.sub (integrable_const _)).abs).div_const 4
  calc (∫ ω, Real.exp ((|d ω| / 4) ^ 2) - 1 ∂μ) ≤ ∫ ω, |d ω| / 4 ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) hdi ?_
        · simp only [Pi.zero_apply, sub_nonneg]; exact Real.one_le_exp (by positivity)
        · filter_upwards [hcb] with ω hω
          have hd2 : |d ω| ≤ 2 := by
            show |μ[X | a] ω - ∫ u, X u ∂μ| ≤ 2
            calc _ ≤ |μ[X | a] ω| + |∫ u, X u ∂μ| := abs_sub _ _
              _ ≤ 2 := by linarith
          have hd0 : 0 ≤ |d ω| := abs_nonneg _
          have hu : |(|d ω| / 4) ^ 2| ≤ 1 := by
            rw [abs_of_nonneg (by positivity), show (|d ω| / 4) ^ 2 = |d ω| * |d ω| / 16 by ring]
            have := mul_le_mul hd2 hd2 hd0 (by norm_num)
            linarith
          have := (abs_le.mp (Real.abs_exp_sub_one_le hu)).2
          rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (|d ω| / 4) ^ 2),
            show (|d ω| / 4) ^ 2 = |d ω| * |d ω| / 16 by ring] at this
          have h3 := mul_le_mul_of_nonneg_left hd2 hd0
          show Real.exp ((|d ω| / 4) ^ 2) - 1 ≤ |d ω| / 4
          rw [show (|d ω| / 4) ^ 2 = |d ω| * |d ω| / 16 by ring]
          linarith
    _ = (∫ ω, |d ω| ∂μ) / 4 := integral_div _ _
    _ ≤ α := by linarith

end OMA.P_mo_238120

theorem OMA.solution : type_of% @OMA.S_mo_238120.main := OMA.P_mo_238120.sol

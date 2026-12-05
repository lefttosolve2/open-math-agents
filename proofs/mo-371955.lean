import OMAStatements.S_mo_371955
import Mathlib

open MeasureTheory Set

/-!
# Proof for MO 371955

Verifies the explicit Hardy-average integral counterexample for `Φ(s) = s²` and
weight `u(t) = t` with `f = 1_{[0, 1]}`: `∫₀^t f = 1` for all `t ≥ 1`,
`∫₀¹ t (f t)² dt = 1/2`, and `t ↦ t ((∫₀^t f)/t)² = t⁻¹` fails to be integrable
on `(1, ∞)`.
-/

/-- Proof of `OMA.S_mo_371955.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  dsimp only
  let f : ℝ → ℝ := Set.indicator (Iic 1) (fun _ => 1)
  have hf_le_one : ∀ s : ℝ, s ≤ 1 → f s = 1 := fun s hs => by
    simp [f, hs]
  have hf_gt_one : ∀ s : ℝ, 1 < s → f s = 0 := fun s hs => by
    simp [f, not_le.mpr hs]
  have hf_int_one : (∫ s in (0 : ℝ)..1, f s) = 1 := by
    have hcongr : ∫ s in (0 : ℝ)..1, f s = ∫ _s in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      exact hf_le_one s hs.2
    rw [hcongr]
    simp
  have hf_int_ge : ∀ t ≥ 1, (∫ s in (0 : ℝ)..t, f s) = 1 := by
    intro t ht
    have hint01 : IntervalIntegrable f volume 0 1 := by
      refine ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun s hs => (hf_le_one s hs.2).symm) measurableSet_Ioc, ?_⟩
      rw [Ioc_eq_empty (by norm_num)]
      exact integrableOn_empty
    have hint1t : IntervalIntegrable f volume 1 t := by
      refine ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun s hs => (hf_gt_one s hs.1).symm) measurableSet_Ioc, ?_⟩
      rw [Ioc_eq_empty (by linarith)]
      exact integrableOn_empty
    rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint1t, hf_int_one]
    have hzero : (∫ s in (1 : ℝ)..t, f s) = 0 := by
      rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => hf_gt_one s hs.1
    rw [hzero, add_zero]
  refine ⟨hf_int_ge, ?_, ?_⟩
  · have hcongr : ∫ t in (0 : ℝ)..1, t * (f t) ^ 2 = ∫ t in (0 : ℝ)..1, t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp [hf_le_one t ht.2]
    rw [hcongr, integral_id]
    norm_num
  · intro hInt
    have hcongr :
        EqOn (fun t : ℝ => t * ((∫ s in (0 : ℝ)..t, f s) / t) ^ 2)
          (fun t : ℝ => t⁻¹) (Ioi 1) := by
      intro t ht
      dsimp only
      have ht1 : 1 ≤ t := le_of_lt ht
      have ht0 : t ≠ 0 := by linarith
      rw [hf_int_ge t ht1]
      field_simp [ht0]
    have hInt_inv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 1) :=
      hInt.congr_fun hcongr measurableSet_Ioi
    let C : ℝ := ∫ t in Ioi (1 : ℝ), t⁻¹
    have hC_nonneg : 0 ≤ C := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have : (0 : ℝ) < t := lt_trans zero_lt_one ht
      positivity
    let N : ℝ := Real.exp (C + 1)
    have hN_gt : 1 < N := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hle : ∫ t in (1 : ℝ)..N, t⁻¹ ≤ C := by
      rw [intervalIntegral.integral_of_le hN_gt.le]
      refine setIntegral_mono_set hInt_inv ?_ (Filter.Eventually.of_forall fun t ht => ht.1)
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      change (0 : ℝ) ≤ t⁻¹
      have : (0 : ℝ) < t := lt_trans zero_lt_one ht
      positivity
    have hlog : ∫ t in (1 : ℝ)..N, t⁻¹ = C + 1 := by
      rw [integral_inv_of_pos zero_lt_one (by linarith), div_one, Real.log_exp]
    linarith

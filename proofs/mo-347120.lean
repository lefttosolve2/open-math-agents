import OMAStatements.S_mo_347120
import Mathlib

namespace OMA.W274

open MeasureTheory Filter
open scoped ENNReal Topology

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {C : ℝ}

lemma integ (g : Lp ℝ 1 μ) (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) :
    Integrable (fun y => g y * f y) μ :=
  (L1.integrable_coeFn g).mul_bdd hf hb

lemma bound (g : Lp ℝ 1 μ) (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) : ‖∫ y, g y * f y ∂μ‖ ≤ C * ‖g‖ := by
  calc ‖∫ y, g y * f y ∂μ‖ ≤ ∫ y, ‖g y * f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖g y‖ ∂μ := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall (fun y => norm_nonneg _)
        · exact ((L1.integrable_coeFn g).norm).const_mul C
        · filter_upwards [hb] with y hy
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    _ = C * ‖g‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]

lemma sub_eq (g h : Lp ℝ 1 μ) (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) :
    (∫ y, g y * f y ∂μ) - ∫ y, h y * f y ∂μ = ∫ y, (g - h : Lp ℝ 1 μ) y * f y ∂μ := by
  rw [← integral_sub (integ g hf hb) (integ h hf hb)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub g h] with y hy
  rw [hy]
  simp [sub_mul]

lemma lip (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ) (hb : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) :
    LipschitzWith ⟨C, hC⟩ (fun g : Lp ℝ 1 μ => ∫ y, g y * f y ∂μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro g h
  rw [Real.dist_eq, dist_eq_norm, sub_eq g h hf hb]
  exact bound (g - h) hC hf hb

lemma at_zero : (∫ y, (0 : Lp ℝ 1 μ) y * f y ∂μ) = 0 := by
  rw [← integral_zero X ℝ]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℝ 1 μ] with y hy
  rw [hy]
  simp

end OMA.W274

open MeasureTheory Filter in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_347120.main := by
  intro X _ _ μ K M hM f C hC hf hb
  have hL := OMA.W274.lip hC hf hb
  refine ⟨fun x => ?_, fun hK => ?_, fun hK => ?_, fun hK => ?_⟩
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
    calc _ ≤ C * ‖K x‖ := OMA.W274.bound (K x) hC hf hb
      _ ≤ C * M := mul_le_mul_of_nonneg_left (hM x) hC
      _ = M * C := mul_comm _ _
  · exact hL.continuous.comp hK
  · exact hL.uniformContinuous.comp hK
  · have h0 := hL.continuous.tendsto (0 : Lp ℝ 1 μ)
    rw [OMA.W274.at_zero] at h0
    exact h0.comp hK

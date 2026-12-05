import OMAStatements.S_mo_141091
import Mathlib

open MeasureTheory

namespace OMA.S_mo_141091

theorem weight_pos (n : ℤ) : 0 < weight n := by
  unfold weight
  positivity

theorem weight_neg (n : ℤ) : weight (-n) = weight n := by
  simp [weight]

theorem abs_le_weight (n : ℤ) : |(n : ℝ)| ≤ weight n := by
  unfold weight
  linarith

theorem real_aux (a b m w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : m ≤ w) (hw : 0 ≤ w) :
    a * (m * b) ≤ 1 / 2 * (w * a ^ 2 + w * b ^ 2) := by
  have hab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
  calc a * (m * b) = m * (a * b) := by ring
    _ ≤ w * (a * b) := mul_le_mul_of_nonneg_right hm (mul_nonneg ha hb)
    _ ≤ w * ((a ^ 2 + b ^ 2) / 2) := mul_le_mul_of_nonneg_left hab hw
    _ = 1 / 2 * (w * a ^ 2 + w * b ^ 2) := by ring

theorem real_aux2 (c m w : ℝ) (hm0 : 0 ≤ m) (hm : m ≤ w) (hw : 0 < w) :
    (m * c) ^ 2 / w ≤ w * c ^ 2 := by
  rw [div_le_iff₀ hw]
  calc (m * c) ^ 2 = (m * m) * c ^ 2 := by ring
    _ ≤ (w * w) * c ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hm hm hm0 hw.le) (sq_nonneg _)
    _ = w * c ^ 2 * w := by ring

theorem norm_ang (f : Circle → ℂ) (n : ℤ) :
    ‖angularDerivative f n‖ = |(n : ℝ)| * ‖fourierCoeff f n‖ := by
  unfold angularDerivative
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]

theorem coeff_conj (f : Circle → ℂ) (n : ℤ) :
    fourierCoeff (fun x => (starRingEnd ℂ) (f x)) n =
      (starRingEnd ℂ) (fourierCoeff f (-n)) := by
  unfold fourierCoeff
  rw [← integral_conj]
  congr 1
  funext t
  simp only [smul_eq_mul, map_mul, neg_neg]
  rw [fourier_neg]

theorem inv_ae (f : Circle → ℂ) (h1 : ∀ᵐ x ∂haar, ‖f x‖ = 1) :
    (fun x => (f x)⁻¹) =ᵐ[haar] (fun x => (starRingEnd ℂ) (f x)) := by
  filter_upwards [h1] with x hx
  exact Complex.inv_eq_conj hx

theorem hhalf_inv (f : Circle → ℂ) (hf : Hhalf f) (h1 : ∀ᵐ x ∂haar, ‖f x‖ = 1) :
    Hhalf (fun x => (f x)⁻¹) := by
  have hae := inv_ae f h1
  have hmem : MemLp (fun x => (starRingEnd ℂ) (f x)) 2 haar :=
    hf.1.congr_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => (Complex.norm_conj (f x)).symm)
  refine ⟨hmem.ae_eq hae.symm, ?_⟩
  have hc : ∀ n : ℤ, fourierCoeff (fun x => (f x)⁻¹) n =
      (starRingEnd ℂ) (fourierCoeff f (-n)) := by
    intro n
    rw [← coeff_conj]
    unfold fourierCoeff
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    simp only [hx]
  have hs := (Equiv.neg ℤ).summable_iff.mpr hf.2
  refine hs.congr (fun n => ?_)
  simp [hc, weight_neg]

end OMA.S_mo_141091

open OMA.S_mo_141091 in
theorem OMA.solution : type_of% @OMA.S_mo_141091.main := by
  intro f hf h1
  refine ⟨inv_ae f h1, hhalf_inv f hf h1, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h1] with x hx
    rw [norm_inv, hx, inv_one]
  · refine Summable.of_nonneg_of_le
      (fun n => div_nonneg (sq_nonneg _) (weight_pos n).le) (fun n => ?_) hf.2
    rw [norm_ang]
    exact real_aux2 _ _ _ (abs_nonneg _) (abs_le_weight n) (weight_pos n)
  · intro g hg
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((hg.2.add hf.2).mul_left (1 / 2))
    rw [norm_mul, Complex.norm_conj, norm_ang]
    exact real_aux _ _ _ _ (norm_nonneg _) (norm_nonneg _) (abs_le_weight n) (weight_pos n).le
  · have hterm : ∀ n : ℤ, (starRingEnd ℂ) (fourierCoeff f n) * angularDerivative f n =
        Complex.I * ((n : ℂ) * (‖fourierCoeff f n‖ : ℂ) ^ 2) := by
      intro n
      unfold angularDerivative
      rw [← Complex.conj_mul' (fourierCoeff f n)]
      ring
    rw [tsum_congr hterm, tsum_mul_left, mul_div_cancel_left₀ _ Complex.I_ne_zero]

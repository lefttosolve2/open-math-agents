import OMAStatements.S_mo_141091
import Mathlib

open MeasureTheory OMA.S_mo_141091

private theorem wpos (n : ℤ) : 0 < weight n := by
  unfold weight
  positivity

private theorem coeff_conj (f : OMA.S_mo_141091.Circle → ℂ) (n : ℤ) :
    fourierCoeff (fun x => (starRingEnd ℂ) (f x)) n =
      (starRingEnd ℂ) (fourierCoeff f (-n)) := by
  simp only [fourierCoeff, smul_eq_mul, neg_neg, ← integral_conj, map_mul, fourier_neg]

theorem OMA.solution : type_of% @OMA.S_mo_141091.main := by
  intro f ⟨hf, hs⟩ hu
  have hInv : (fun x => (f x)⁻¹) =ᵐ[haar] (fun x => (starRingEnd ℂ) (f x)) := by
    filter_upwards [hu] with x hx
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hx]
    norm_num
  have hUnit : ∀ᵐ x ∂haar, ‖(f x)⁻¹‖ = 1 := by
    filter_upwards [hu, hInv] with x hx he
    rwa [he, Complex.norm_conj]
  have hmeas : AEStronglyMeasurable (fun x => (f x)⁻¹) haar :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable).congr hInv.symm
  refine ⟨hInv, ⟨MemLp.of_bound hmeas 1 (hUnit.mono fun _ h => h.le), ?_⟩,
    hUnit, ?_, ?_, ?_⟩
  · have hneg := hs.comp_injective (Equiv.neg ℤ).injective
    simpa [Function.comp_def, fourierCoeff_congr_ae hInv, coeff_conj, Complex.norm_conj,
      weight, Int.cast_neg, abs_neg] using hneg
  · apply hs.of_nonneg_of_le
    · intro n
      exact div_nonneg (sq_nonneg _) (wpos n).le
    · intro n
      have ha := abs_nonneg (n : ℝ)
      have hw : |(n : ℝ)| ≤ weight n := by unfold weight; linarith
      rw [div_le_iff₀ (wpos n)]
      simp only [angularDerivative, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      calc
        (|(n : ℝ)| * ‖fourierCoeff f n‖) ^ 2 ≤
            (weight n * ‖fourierCoeff f n‖) ^ 2 := by
          gcongr
        _ = weight n * ‖fourierCoeff f n‖ ^ 2 * weight n := by ring
  · intro g hg
    apply (hs.add hg.2).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    simp only [angularDerivative, norm_mul, Complex.norm_conj,
      Complex.norm_I, one_mul, Complex.norm_intCast]
    calc
      ‖fourierCoeff g n‖ * (|(n : ℝ)| * ‖fourierCoeff f n‖) ≤
        ‖fourierCoeff g n‖ * (weight n * ‖fourierCoeff f n‖) := by
          gcongr
          unfold weight
          linarith
      _ ≤ weight n * ‖fourierCoeff f n‖ ^ 2 + weight n * ‖fourierCoeff g n‖ ^ 2 := by
        have h : ‖fourierCoeff g n‖ * ‖fourierCoeff f n‖ ≤
            ‖fourierCoeff f n‖ ^ 2 + ‖fourierCoeff g n‖ ^ 2 := by
          nlinarith [sq_nonneg (‖fourierCoeff f n‖ - ‖fourierCoeff g n‖),
            sq_nonneg ‖fourierCoeff f n‖, sq_nonneg ‖fourierCoeff g n‖]
        calc
          _ = weight n * (‖fourierCoeff g n‖ * ‖fourierCoeff f n‖) := by ring
          _ ≤ weight n * (‖fourierCoeff f n‖ ^ 2 + ‖fourierCoeff g n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h (wpos n).le
          _ = _ := by ring
  · have he (n : ℤ) : (starRingEnd ℂ) (fourierCoeff f n) * angularDerivative f n =
        Complex.I * ((n : ℂ) * (‖fourierCoeff f n‖ : ℂ) ^ 2) := by
      rw [← Complex.conj_mul']
      unfold angularDerivative
      ring
    simp_rw [he, tsum_mul_left]
    exact mul_div_cancel_left₀ _ Complex.I_ne_zero

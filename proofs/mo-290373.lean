import OMAStatements.S_mo_290373
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_290373.main := by
  intro α _ μ _ f g M θ hM hθ0 hθ1 hf hg hfM hgM hf2 hg2 hfg
  have bnd : ∀ (φ : α → ℝ), Measurable φ → ∀ C : ℝ, (∀ x, |φ x| ≤ C) → Integrable φ μ :=
    fun φ hφ C hC => Integrable.of_bound hφ.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hf2i : Integrable (fun x => f x ^ 2) μ := bnd _ (hf.pow_const 2) (M ^ 2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfM x) 2
  have hg2i : Integrable (fun x => g x ^ 2) μ := bnd _ (hg.pow_const 2) (M ^ 2) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgM x) 2
  have hfgi : Integrable (fun x => (f x * g x) ^ 2) μ :=
    bnd _ ((hf.mul hg).pow_const 2) (M ^ 2 * M ^ 2) fun x => by
      rw [abs_pow, abs_mul, mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hfM x) 2)
        (pow_le_pow_left₀ (abs_nonneg _) (hgM x) 2) (by positivity) (by positivity)
  have hfa : Integrable (fun x => |f x|) μ := bnd _ hf.abs M fun x => by rw [abs_abs]; exact hfM x
  have hga : Integrable (fun x => |g x|) μ := bnd _ hg.abs M fun x => by rw [abs_abs]; exact hgM x
  have hha : Integrable (fun x => |f x + g x|) μ := bnd _ (hf.add hg).abs (2 * M) fun x => by
    rw [abs_abs]; linarith [abs_add_le (f x) (g x), hfM x, hgM x]
  have hM1 : 1 ≤ M := by
    have h1 : ∫ x, f x ^ 2 ∂μ ≤ ∫ _x, M ^ 2 ∂μ :=
      integral_mono hf2i (integrable_const _) fun x => by
        have := pow_le_pow_left₀ (abs_nonneg _) (hfM x) 2
        rwa [sq_abs] at this
    rw [hf2, integral_const, probReal_univ, one_smul] at h1
    nlinarith
  have hfL : ∫ x, |f x| ∂μ ≤ 1 := by
    have h1 : ∫ x, |f x| ∂μ ≤ ∫ x, (1 + f x ^ 2) / 2 ∂μ :=
      integral_mono hfa ((((integrable_const 1).add hf2i)).div_const 2) fun x => by
        have := sq_nonneg (|f x| - 1)
        rw [sub_sq, sq_abs] at this
        show |f x| ≤ (1 + f x ^ 2) / 2
        linarith
    rw [integral_div, integral_add (integrable_const 1) hf2i, hf2, integral_const,
      probReal_univ, one_smul] at h1
    linarith
  have hgL : ∫ x, |g x| ∂μ ≤ 1 := by
    have h1 : ∫ x, |g x| ∂μ ≤ ∫ x, (1 + g x ^ 2) / 2 ∂μ :=
      integral_mono hga ((((integrable_const 1).add hg2i)).div_const 2) fun x => by
        have := sq_nonneg (|g x| - 1)
        rw [sub_sq, sq_abs] at this
        show |g x| ≤ (1 + g x ^ 2) / 2
        linarith
    rw [integral_div, integral_add (integrable_const 1) hg2i, hg2, integral_const,
      probReal_univ, one_smul] at h1
    linarith
  have key : ∫ x, (f x ^ 2 + g x ^ 2 - 1 - (f x * g x) ^ 2) ∂μ ≤
      ∫ x, 2 * M * |f x + g x| ∂μ :=
    integral_mono (((hf2i.add hg2i).sub (integrable_const 1)).sub hfgi) (hha.const_mul _)
      fun x => by
        have h1 := sq_nonneg (f x * g x + 1)
        have h2 : |f x + g x| ≤ 2 * M := by linarith [abs_add_le (f x) (g x), hfM x, hgM x]
        have h3 : (f x + g x) ^ 2 ≤ 2 * M * |f x + g x| := by
          rw [← sq_abs]; nlinarith [abs_nonneg (f x + g x)]
        show f x ^ 2 + g x ^ 2 - 1 - (f x * g x) ^ 2 ≤ 2 * M * |f x + g x|
        nlinarith
  have hB : Integrable (fun x => f x ^ 2 + g x ^ 2) μ := hf2i.add hg2i
  have hA : Integrable (fun x => f x ^ 2 + g x ^ 2 - 1) μ := hB.sub (integrable_const 1)
  rw [integral_sub hA hfgi, integral_sub hB (integrable_const 1), integral_add hf2i hg2i, hf2, hg2,
    integral_const, probReal_univ, one_smul, integral_const_mul] at key
  have hS : 0 ≤ ∫ x, |f x + g x| ∂μ := integral_nonneg fun x => abs_nonneg _
  have hfg0 : 0 ≤ (∫ x, |f x| ∂μ) + ∫ x, |g x| ∂μ :=
    add_nonneg (integral_nonneg fun x => abs_nonneg _) (integral_nonneg fun x => abs_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hfL hgL) (by linarith : (0:ℝ) ≤ 1 - θ)]

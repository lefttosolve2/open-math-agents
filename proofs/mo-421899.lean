import OMAStatements.S_mo_421899
import Mathlib

open MeasureTheory

namespace OMA.P_mo_421899

private lemma norm_le_norm_smul_add_isometry {n : ℕ}
    {w : EuclideanSpace ℝ (Fin (n + 1))}
    {ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hι : ∀ y, inner ℝ (ι y) w = 0) (b : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖b • w + ι y‖ := by
  have hsq : ‖y‖ ^ 2 ≤ ‖b • w + ι y‖ ^ 2 := by
    rw [norm_add_sq_real]
    have hinner : inner ℝ (b • w) (ι y) = 0 := by
      rw [real_inner_comm, inner_smul_right, hι y, mul_zero]
    rw [hinner, ι.norm_map y]
    nlinarith [sq_nonneg ‖b • w‖]
  nlinarith [norm_nonneg y, norm_nonneg (b • w + ι y)]

private lemma radon_integrable {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    {w : EuclideanSpace ℝ (Fin (n + 1))}
    {ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hι : ∀ y, inner ℝ (ι y) w = 0) (b : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => f (b • w + ι y)) volume := by
  set p := (volume : Measure (EuclideanSpace ℝ (Fin n))).integrablePower
  have hf0 : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖f (b • w + ι y)‖ ≤ SchwartzMap.seminorm ℝ 0 0 f := by
    intro y
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 f (b • w + ι y)
  have hfp : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y‖ ^ (0 + p) * ‖f (b • w + ι y)‖ ≤ SchwartzMap.seminorm ℝ p 0 f := by
    intro y
    rw [zero_add]
    have hle : ‖y‖ ^ p ≤ ‖b • w + ι y‖ ^ p :=
      pow_le_pow_left₀ (norm_nonneg y) (norm_le_norm_smul_add_isometry hι b y) p
    calc
      ‖y‖ ^ p * ‖f (b • w + ι y)‖ ≤ ‖b • w + ι y‖ ^ p * ‖f (b • w + ι y)‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ ≤ SchwartzMap.seminorm ℝ p 0 f := by
        simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ p 0 f (b • w + ι y)
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) => f (b • w + ι y)) :=
    f.continuous.comp (continuous_const.add ι.continuous)
  have hint := integrable_of_le_of_pow_mul_le (μ := volume) (k := 0) hf0 hfp hcont.aestronglyMeasurable
  exact hint.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by simp)

private lemma diff_bound_along_line {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : ‖w‖ = 1)
    {ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hι : ∀ y, inner ℝ (ι y) w = 0) (b b' : ℝ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖y‖ ^ k * ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤
      SchwartzMap.seminorm ℝ k 1 f * |b' - b| := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ => f (t • w + ι y)) (fderiv ℝ f (s • w + ι y) w) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => t • w + ι y) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).add_const (ι y)
    exact (f.differentiableAt.hasFDerivAt).comp_hasDerivAt s h1
  have hstep : ∀ u v : ℝ, u < v →
      ‖y‖ ^ k * ‖f (v • w + ι y) - f (u • w + ι y)‖ ≤
        SchwartzMap.seminorm ℝ k 1 f * (v - u) := by
    intro u v huv
    let g : ℝ → ℝ := fun t => f (t • w + ι y)
    have hcont : ContinuousOn g (Set.Icc u v) :=
      (f.continuous.comp ((continuous_id.smul continuous_const).add continuous_const)).continuousOn
    have hdiff : ∀ t ∈ Set.Ioo u v, HasDerivAt g (fderiv ℝ f (t • w + ι y) w) t :=
      fun t _ => hderiv t
    obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope g (fun t => fderiv ℝ f (t • w + ι y) w) huv hcont hdiff
    have hvu : 0 < v - u := sub_pos.mpr huv
    have hsub : f (v • w + ι y) - f (u • w + ι y) = fderiv ℝ f (s • w + ι y) w * (v - u) :=
      ((eq_div_iff (ne_of_gt hvu)).mp hs).symm
    rw [hsub, norm_mul, Real.norm_of_nonneg (le_of_lt hvu), ← mul_assoc]
    have hle_norm : ‖fderiv ℝ f (s • w + ι y) w‖ ≤ ‖iteratedFDeriv ℝ 1 f (s • w + ι y)‖ := by
      calc
        ‖fderiv ℝ f (s • w + ι y) w‖ ≤ ‖fderiv ℝ f (s • w + ι y)‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ w
        _ = ‖iteratedFDeriv ℝ 1 f (s • w + ι y)‖ := by
          rw [hw, mul_one, norm_iteratedFDeriv_one]
    have hle_y : ‖y‖ ^ k ≤ ‖s • w + ι y‖ ^ k :=
      pow_le_pow_left₀ (norm_nonneg y) (norm_le_norm_smul_add_isometry hι s y) k
    have hsem : ‖y‖ ^ k * ‖fderiv ℝ f (s • w + ι y) w‖ ≤ SchwartzMap.seminorm ℝ k 1 f := by
      calc
        ‖y‖ ^ k * ‖fderiv ℝ f (s • w + ι y) w‖
            ≤ ‖s • w + ι y‖ ^ k * ‖iteratedFDeriv ℝ 1 f (s • w + ι y)‖ :=
          mul_le_mul hle_y hle_norm (norm_nonneg _) (by positivity)
        _ ≤ SchwartzMap.seminorm ℝ k 1 f := SchwartzMap.le_seminorm ℝ k 1 f (s • w + ι y)
    exact mul_le_mul_of_nonneg_right hsem (le_of_lt hvu)
  rcases lt_trichotomy b b' with hlt | rfl | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt)]
    exact hstep b b' hlt
  · simp
  · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub, norm_sub_rev]
    exact hstep b' b hgt

end OMA.P_mo_421899

theorem OMA.solution : type_of% @OMA.S_mo_421899.main := by
  intro n f
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  set p : ℕ := μ.integrablePower
  set I : ℝ := ∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ (-(p : ℝ)) ∂μ
  have hI_nonneg : 0 ≤ I := integral_nonneg fun y => by positivity
  constructor
  · refine ⟨2 ^ p * I * (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ p 0 f), ?_⟩
    intro w _ ι hι b
    have hf0 : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖f (b • w + ι y)‖ ≤ SchwartzMap.seminorm ℝ 0 0 f := by
      intro y
      simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 f (b • w + ι y)
    have hfp : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖y‖ ^ (0 + p) * ‖f (b • w + ι y)‖ ≤ SchwartzMap.seminorm ℝ p 0 f := by
      intro y
      rw [zero_add]
      have hle : ‖y‖ ^ p ≤ ‖b • w + ι y‖ ^ p :=
        pow_le_pow_left₀ (norm_nonneg y)
          (OMA.P_mo_421899.norm_le_norm_smul_add_isometry hι b y) p
      calc
        ‖y‖ ^ p * ‖f (b • w + ι y)‖ ≤ ‖b • w + ι y‖ ^ p * ‖f (b • w + ι y)‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ ≤ SchwartzMap.seminorm ℝ p 0 f := by
          simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ p 0 f (b • w + ι y)
    have hbound := integral_pow_mul_le_of_le_of_pow_mul_le (μ := μ) (k := 0) hf0 hfp
    simp only [pow_zero, one_mul] at hbound
    calc
      |OMA.S_mo_421899.radonTransform f w ι b|
          = ‖∫ y : EuclideanSpace ℝ (Fin n), f (b • w + ι y) ∂μ‖ := by
            rfl
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖f (b • w + ι y)‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ ≤ 2 ^ p * I * (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ p 0 f) := hbound
  · set L : ℝ := 2 ^ p * I * (SchwartzMap.seminorm ℝ 0 1 f + SchwartzMap.seminorm ℝ p 1 f)
    have hL_nonneg : 0 ≤ L := by
      have h0 : 0 ≤ SchwartzMap.seminorm ℝ 0 1 f := apply_nonneg _ f
      have hp : 0 ≤ SchwartzMap.seminorm ℝ p 1 f := apply_nonneg _ f
      positivity
    refine ⟨1, L + 1, by norm_num, by linarith, ?_⟩
    intro w hw ι hι b b'
    rw [Real.rpow_one]
    have hint_b := OMA.P_mo_421899.radon_integrable f hι b
    have hint_b' := OMA.P_mo_421899.radon_integrable f hι b'
    have hsub_int : OMA.S_mo_421899.radonTransform f w ι b' - OMA.S_mo_421899.radonTransform f w ι b =
        ∫ y : EuclideanSpace ℝ (Fin n), (f (b' • w + ι y) - f (b • w + ι y)) ∂μ := by
      exact (integral_sub hint_b' hint_b).symm
    have h0 : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤ SchwartzMap.seminorm ℝ 0 1 f * |b' - b| := by
      intro y
      simpa using OMA.P_mo_421899.diff_bound_along_line f hw hι b b' y 0
    have hp : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖y‖ ^ (0 + p) * ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤
          SchwartzMap.seminorm ℝ p 1 f * |b' - b| := by
      intro y
      rw [zero_add]
      exact OMA.P_mo_421899.diff_bound_along_line f hw hι b b' y p
    have hbound := integral_pow_mul_le_of_le_of_pow_mul_le (μ := μ) (k := 0) h0 hp
    simp only [pow_zero, one_mul] at hbound
    calc
      |OMA.S_mo_421899.radonTransform f w ι b' - OMA.S_mo_421899.radonTransform f w ι b|
          = ‖∫ y : EuclideanSpace ℝ (Fin n), (f (b' • w + ι y) - f (b • w + ι y)) ∂μ‖ := by
            rw [hsub_int]; rfl
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖f (b' • w + ι y) - f (b • w + ι y)‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ ≤ 2 ^ p * I * (SchwartzMap.seminorm ℝ 0 1 f * |b' - b| +
            SchwartzMap.seminorm ℝ p 1 f * |b' - b|) := hbound
      _ = L * |b' - b| := by dsimp only [L]; ring
      _ ≤ (L + 1) * |b' - b| := by nlinarith [abs_nonneg (b' - b)]

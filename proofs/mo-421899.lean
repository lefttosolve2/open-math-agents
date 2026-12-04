import OMAStatements.S_mo_421899
open MeasureTheory
open OMA.S_mo_421899

namespace OMA.X_mo_421899

lemma decay {n : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖f x‖ ≤ K * (1 + ‖x‖) ^ (-((n : ℝ) + 1)) ∧
      ‖fderiv ℝ f x‖ ≤ K * (1 + ‖x‖) ^ (-((n : ℝ) + 1)) := by
  set K : ℝ := 2 ^ (n + 1) * (Finset.Iic ((n + 1, 1) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  refine ⟨K, by positivity, fun x => ?_⟩
  have hx : 0 < 1 + ‖x‖ := by positivity
  have e : (1 + ‖x‖) ^ (-((n : ℝ) + 1)) = ((1 + ‖x‖) ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg hx.le]; norm_cast
  have h0 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 1)) (k := n + 1) (n := 0)
    le_rfl (by norm_num) f x
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 1, 1)) (k := n + 1) (n := 1)
    le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  have hp : 0 < (1 + ‖x‖) ^ (n + 1) := by positivity
  rw [e]
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]; exact h0
  · rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]; exact h1

lemma norm_le {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hι : ∀ y, inner ℝ (ι y) w = 0) (b : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖b • w + ι y‖ := by
  have hin : inner ℝ (b • w) (ι y) = 0 := by
    rw [real_inner_smul_left, real_inner_comm, hι y, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real hin
  rw [ι.norm_map] at h
  nlinarith [norm_nonneg (b • w + ι y), norm_nonneg y, norm_nonneg (b • w)]

lemma weight_le {n : ℕ} (w : EuclideanSpace ℝ (Fin (n + 1)))
    (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hι : ∀ y, inner ℝ (ι y) w = 0) (b : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖b • w + ι y‖) ^ (-((n : ℝ) + 1)) ≤ (1 + ‖y‖) ^ (-((n : ℝ) + 1)) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le w ι hι b y]) (by linarith)

lemma weight_int (n : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => (1 + ‖y‖) ^ (-((n : ℝ) + 1))) := by
  apply integrable_one_add_norm
  simp


lemma slice_int {n : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin (n + 1))) ℝ) (K : ℝ)
    (hK : ∀ x, ‖f x‖ ≤ K * (1 + ‖x‖) ^ (-((n : ℝ) + 1)))
    (w : EuclideanSpace ℝ (Fin (n + 1)))
    (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hι : ∀ y, inner ℝ (ι y) w = 0) (b : ℝ) (hK0 : 0 ≤ K) :
    Integrable (fun y => f (b • w + ι y)) := by
  refine Integrable.mono' ((weight_int n).const_mul K) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (f.continuous.comp (continuous_const.add ι.continuous)).aestronglyMeasurable
  · exact (hK _).trans (mul_le_mul_of_nonneg_left (weight_le w ι hι b y) hK0)

end OMA.X_mo_421899

open OMA.X_mo_421899

theorem OMA.solution : type_of% @OMA.S_mo_421899.main := by
  intro n f
  obtain ⟨K, hK0, hK⟩ := decay f
  set I : ℝ := ∫ y : EuclideanSpace ℝ (Fin n), (1 + ‖y‖) ^ (-((n : ℝ) + 1))
  refine ⟨⟨K * I, fun w hw ι hι b => ?_⟩, ⟨1, K * I + 1, one_pos, ?_, fun w hw ι hι b b' => ?_⟩⟩
  · rw [← Real.norm_eq_abs, radonTransform, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((weight_int n).const_mul K) (Filter.Eventually.of_forall fun y => ?_)
    exact (hK _).1.trans (mul_le_mul_of_nonneg_left (weight_le w ι hι b y) hK0)
  · have : 0 ≤ I := integral_nonneg fun y => by positivity
    positivity
  · have hI : 0 ≤ I := integral_nonneg fun y => by positivity
    rw [Real.rpow_one, ← Real.norm_eq_abs, radonTransform, radonTransform,
      ← integral_sub (slice_int f K (fun x => (hK x).1) w ι hι b' hK0)
        (slice_int f K (fun x => (hK x).1) w ι hι b hK0)]
    have hpt : ∀ y, ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤
        (K * (1 + ‖y‖) ^ (-((n : ℝ) + 1))) * ‖b' - b‖ := by
      intro y
      have hder : ∀ s ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun s => f (s • w + ι y))
          (fderiv ℝ f (s • w + ι y) w) Set.univ s := by
        intro s _
        have h1 := (f.differentiableAt (x := s • w + ι y)).hasFDerivAt.comp_hasDerivAt s
          (((hasDerivAt_id s).smul_const w).add_const (ι y))
        simp only [one_smul] at h1
        exact h1.hasDerivWithinAt
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder (fun s _ => ?_) convex_univ
        (Set.mem_univ _) (Set.mem_univ _)
      calc ‖fderiv ℝ f (s • w + ι y) w‖ ≤ ‖fderiv ℝ f (s • w + ι y)‖ * ‖w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ f (s • w + ι y)‖ := by rw [hw, mul_one]
        _ ≤ K * (1 + ‖s • w + ι y‖) ^ (-((n : ℝ) + 1)) := (hK _).2
        _ ≤ K * (1 + ‖y‖) ^ (-((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (weight_le w ι hι s y) hK0
    calc ‖∫ y, (f (b' • w + ι y) - f (b • w + ι y))‖
        ≤ ∫ y, (K * (1 + ‖y‖) ^ (-((n : ℝ) + 1))) * ‖b' - b‖ :=
          norm_integral_le_of_norm_le (((weight_int n).const_mul K).mul_const _)
            (Filter.Eventually.of_forall hpt)
      _ = K * I * |b' - b| := by
          rw [integral_mul_const, integral_const_mul, Real.norm_eq_abs]
      _ ≤ (K * I + 1) * |b' - b| := by nlinarith [abs_nonneg (b' - b)]

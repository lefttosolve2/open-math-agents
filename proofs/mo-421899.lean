import OMAStatements.S_mo_421899
import Mathlib

/-!
The Radon transform of a Schwartz function is bounded and Lipschitz in `b`: decay of `f` and of its
derivative, `‖y‖ ≤ ‖b • w + ι y‖`, integrability of `(1 + ‖y‖) ^ (-(n+1))` (integrable_one_add_norm)
and the mean value theorem. Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_421899

open MeasureTheory

lemma decay {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : SchwartzMap E F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1 + ‖x‖) ^ k * ‖g x‖ ≤ C := by
  have H : ∀ x, (1 + ‖x‖) ^ k * ‖g x‖ ≤
      2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g := by
    intro x
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
      le_rfl le_rfl g x
    rwa [norm_iteratedFDeriv_zero] at this
  exact ⟨_, le_trans (by positivity) (H 0), H⟩

lemma norm_le {n : ℕ} {w : EuclideanSpace ℝ (Fin (n + 1))}
    {ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hι : ∀ y, inner ℝ (ι y) w = 0) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖s • w + ι y‖ := by
  have h : inner ℝ (s • w) (ι y) = 0 := by
    rw [real_inner_smul_left, real_inner_comm, hι y, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real h
  rw [ι.norm_map] at h2
  nlinarith [norm_nonneg (s • w + ι y), norm_nonneg (s • w), norm_nonneg y]

noncomputable def G (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖y‖) ^ (-((n + 1 : ℕ) : ℝ))

lemma G_int (n : ℕ) : Integrable (G n) := by
  unfold G
  exact integrable_one_add_norm (by simp [finrank_euclideanSpace_fin])

lemma G_nonneg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ G n y :=
  Real.rpow_nonneg (by positivity) _

lemma bound_aux {n : ℕ} {a D u : ℝ} (ha : 0 ≤ a) {y : EuclideanSpace ℝ (Fin n)} (htu : ‖y‖ ≤ u)
    (h : (1 + u) ^ (n + 1) * a ≤ D) : a ≤ D * G n y := by
  unfold G
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc a * (1 + ‖y‖) ^ (n + 1) ≤ a * (1 + u) ^ (n + 1) := by gcongr
    _ = (1 + u) ^ (n + 1) * a := mul_comm _ _
    _ ≤ D := h

lemma seg {n : ℕ} {w : EuclideanSpace ℝ (Fin (n + 1))}
    {ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {b b' : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ segment ℝ (b • w + ι y) (b' • w + ι y)) : ∃ s : ℝ, z = s • w + ι y := by
  obtain ⟨a, c, -, -, hac, rfl⟩ := hz
  obtain rfl : c = 1 - a := by linarith
  exact ⟨a * b + (1 - a) * b', by module⟩

end OMA.P_mo_421899

open MeasureTheory OMA.P_mo_421899 in
theorem OMA.solution : type_of% @OMA.S_mo_421899.main := by
  intro n f
  obtain ⟨C₀, hC₀, hf⟩ := decay f (n + 1)
  obtain ⟨C₁, hC₁, hf'⟩ :=
    decay (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ f) (n + 1)
  simp only [SchwartzMap.fderivCLM_apply] at hf'
  have pt : ∀ (w : EuclideanSpace ℝ (Fin (n + 1)))
      (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      (∀ y, inner ℝ (ι y) w = 0) → ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      ‖f (s • w + ι y)‖ ≤ C₀ * G n y ∧ ‖fderiv ℝ f (s • w + ι y)‖ ≤ C₁ * G n y := by
    intro w ι hι s y
    exact ⟨bound_aux (norm_nonneg _) (norm_le hι s y) (hf _),
      bound_aux (norm_nonneg _) (norm_le hι s y) (hf' _)⟩
  have integ : ∀ (w : EuclideanSpace ℝ (Fin (n + 1)))
      (ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      (∀ y, inner ℝ (ι y) w = 0) → ∀ s : ℝ, Integrable (fun y => f (s • w + ι y)) := by
    intro w ι hι s
    refine Integrable.mono' ((G_int n).const_mul C₀) ?_
      (Filter.Eventually.of_forall fun y => (pt w ι hι s y).1)
    exact (f.continuous.comp (continuous_const.add ι.continuous)).aestronglyMeasurable
  have Gi : 0 ≤ ∫ y, G n y := integral_nonneg fun y => G_nonneg y
  refine ⟨⟨C₀ * ∫ y, G n y, fun w _ ι hι b => ?_⟩,
    ⟨1, C₁ * (∫ y, G n y) + 1, one_pos, by positivity, fun w hw ι hι b b' => ?_⟩⟩
  · unfold OMA.S_mo_421899.radonTransform
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((G_int n).const_mul C₀)
      (Filter.Eventually.of_forall fun y => (pt w ι hι b y).1)
  · have hdiff : ∀ y, ‖f (b' • w + ι y) - f (b • w + ι y)‖ ≤ C₁ * G n y * |b' - b| := by
      intro y
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z => f z)
        (s := segment ℝ (b • w + ι y) (b' • w + ι y)) (C := C₁ * G n y)
        (fun z _ => f.differentiableAt) (fun z hz => by
          obtain ⟨s, rfl⟩ := seg hz
          exact (pt w ι hι s y).2) (convex_segment _ _) (left_mem_segment _ _ _)
        (right_mem_segment _ _ _)
      have e : b' • w + ι y - (b • w + ι y) = (b' - b) • w := by module
      rwa [e, norm_smul, hw, mul_one, Real.norm_eq_abs] at this
    have h1 := integ w ι hι b'
    have h2 := integ w ι hι b
    unfold OMA.S_mo_421899.radonTransform
    rw [← integral_sub h1 h2, ← Real.norm_eq_abs, Real.rpow_one]
    calc ‖∫ y, (f (b' • w + ι y) - f (b • w + ι y))‖ ≤ ∫ y, C₁ * G n y * |b' - b| :=
          norm_integral_le_of_norm_le (((G_int n).const_mul C₁).mul_const _)
            (Filter.Eventually.of_forall hdiff)
      _ = C₁ * (∫ y, G n y) * |b' - b| := by rw [integral_mul_const, integral_const_mul]
      _ ≤ (C₁ * (∫ y, G n y) + 1) * |b' - b| := by gcongr; linarith

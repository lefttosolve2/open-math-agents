import OMAStatements.S_mo_484099
import Mathlib

namespace OMA.W235c

open MeasureTheory ProbabilityTheory OMA.S_mo_484099

instance (n : ℕ) : IsProbabilityMeasure (gauss n) := by
  unfold gauss; infer_instance

lemma coord_int (n : ℕ) (i : Fin n) : Integrable (fun z : Fin n → ℝ => z i) (gauss n) := by
  unfold gauss
  exact integrable_eval ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num))

lemma coord_mean (n : ℕ) (i : Fin n) : ∫ z, z i ∂(gauss n) = 0 := by
  unfold gauss
  rw [integral_eval, integral_id_gaussianReal]

lemma norm_int (n : ℕ) : Integrable (fun z : Fin n → ℝ => ‖z‖) (gauss n) := by
  refine Integrable.mono' (g := fun z => ∑ i, |z i|) ?_ ?_ ?_
  · exact integrable_finsetSum _ (fun i _ => (coord_int n i).abs)
  · exact continuous_norm.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun z => ?_)
    rw [norm_norm]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (z i)))).2 ?_
    intro i
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |z i|) (fun j _ => abs_nonneg (z j))
      (Finset.mem_univ i)

lemma shift_int (n : ℕ) (x : Fin n → ℝ) : Integrable (fun z : Fin n → ℝ => ‖x + z‖) (gauss n) := by
  refine Integrable.mono' (g := fun z => ‖x‖ + ‖z‖) ((integrable_const _).add (norm_int n)) ?_ ?_
  · exact (continuous_norm.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun z => by rw [norm_norm]; exact norm_add_le _ _)

lemma lower (n : ℕ) (x : Fin n → ℝ) : ‖x‖ ≤ ∫ z, ‖x + z‖ ∂(gauss n) := by
  have h0 : 0 ≤ ∫ z, ‖x + z‖ ∂(gauss n) := integral_nonneg (fun z => norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg h0).2 (fun i => ?_)
  rw [Real.norm_eq_abs]
  rcases le_total 0 (x i) with hx | hx
  · rw [abs_of_nonneg hx]
    have : ∫ z, (x i + z i) ∂(gauss n) ≤ ∫ z, ‖x + z‖ ∂(gauss n) := by
      refine integral_mono ((integrable_const _).add (coord_int n i)) (shift_int n x) ?_
      intro z
      have := norm_le_pi_norm (x + z) i
      rw [Real.norm_eq_abs] at this
      simp only [Pi.add_apply] at this
      exact (le_abs_self _).trans this
    rw [integral_add (integrable_const _) (coord_int n i), coord_mean, integral_const] at this
    simpa using this
  · rw [abs_of_nonpos hx]
    have : ∫ z, (-x i - z i) ∂(gauss n) ≤ ∫ z, ‖x + z‖ ∂(gauss n) := by
      refine integral_mono ((integrable_const _).sub (coord_int n i)) (shift_int n x) ?_
      intro z
      have := norm_le_pi_norm (x + z) i
      rw [Real.norm_eq_abs] at this
      simp only [Pi.add_apply] at this
      exact (neg_le_abs _).trans' (by linarith) |>.trans this
    rw [integral_sub (integrable_const _) (coord_int n i), coord_mean, integral_const] at this
    simpa using this

end OMA.W235c

open OMA.W235c MeasureTheory OMA.S_mo_484099 in
theorem OMA.solution : type_of% @OMA.S_mo_484099.main := by
  intro n x hx
  have hF : F n x = ∫ z, ‖x + z‖ ∂(gauss n) - ∫ z, ‖z‖ ∂(gauss n) := by
    unfold F
    exact integral_sub (shift_int n x) (norm_int n)
  have hl := lower n x
  have hu : ∫ z, ‖x + z‖ ∂(gauss n) ≤ ∫ z, (‖x‖ + ‖z‖) ∂(gauss n) :=
    integral_mono (shift_int n x) ((integrable_const _).add (norm_int n))
      (fun z => norm_add_le _ _)
  rw [integral_add (integrable_const _) (norm_int n), integral_const] at hu
  simp only [probReal_univ, one_smul] at hu
  constructor <;> rw [hF] <;> linarith

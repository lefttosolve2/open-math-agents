import OMAStatements.S_mo_188257
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Regularity at every Lebesgue point

Source: https://mathoverflow.net/questions/188257
Credit: @Midvoy

The smooth approximation is the pointwise version of the mollifier argument in
`ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`. Applying
Markov's inequality on each ball gives the density conclusion separately.
-/

namespace OMA.S_mo_188257

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff Convolution Topology

private noncomputable def bump (d n : ℕ) : ContDiffBump (0 : E d) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- The same mollifiers work at every Lebesgue point of the given representative. -/
private theorem mollify_at {d : ℕ} {f : E d → ℝ} (hf : LocallyIntegrable f volume)
    {x : E d} (hx : LebesguePoint f x) :
    Tendsto (fun n ↦ ((bump d n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x) atTop (𝓝 (f x)) := by
  have hr : Tendsto (fun n ↦ (bump d n).rOut) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ (bump d n).rOut_pos⟩
  unfold LebesguePoint at hx
  simp only [convolution_eq_swap, lsmul_apply]
  apply tendsto_integral_smul_of_tendsto_average_norm_sub (2 ^ Module.finrank ℝ (E d)) (hx.comp hr)
  · exact Eventually.of_forall fun n ↦ hf.integrableOn_isCompact (isCompact_closedBall _ _)
  · apply tendsto_const_nhds.congr
    intro n
    rw [integral_sub_left_eq_self, (bump d n).integral_normed]
  · refine Eventually.of_forall fun n y hy ↦ ?_
    have hmem : x - y ∈ support ((bump d n).normed volume) := hy
    rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at hmem
    simpa only [mem_closedBall, dist_eq_norm_sub'] using hmem.le
  · refine Eventually.of_forall fun n y ↦ ?_
    have hscale : (bump d n).rOut ≤ 2 * (bump d n).rIn := by
      dsimp [bump]
      linarith
    rw [abs_of_nonneg (ContDiffBump.nonneg_normed _ _), addHaar_real_closedBall_center]
    exact (bump d n).normed_le_div_measure_closedBall_rOut volume 2 hscale _

private theorem density_bound {d : ℕ} {f : E d → ℝ} (hf : LocallyIntegrable f volume)
    (x : E d) (r ε : ℝ) (hε : 0 < ε) :
    volume.real ({y | ε ≤ ‖f y - f x‖} ∩ closedBall x r) / volume.real (closedBall x r) ≤
      (⨍ y in closedBall x r, ‖f y - f x‖) / ε := by
  have hi : IntegrableOn (fun y ↦ ‖f y - f x‖) (closedBall x r) volume :=
    ((hf.integrableOn_isCompact (isCompact_closedBall x r)).sub
      ((locallyIntegrable_const (f x)).integrableOn_isCompact (isCompact_closedBall x r))).norm
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun y ↦ norm_nonneg _) hi ε
  rw [measureReal_restrict_apply' measurableSet_closedBall] at h
  rw [le_div_iff₀ hε, setAverage_eq, smul_eq_mul]
  calc
    _ = (volume.real (closedBall x r))⁻¹ *
        (ε * volume.real ({y | ε ≤ ‖f y - f x‖} ∩ closedBall x r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end OMA.S_mo_188257

open Filter MeasureTheory OMA.S_mo_188257 ContinuousLinearMap
open scoped ContDiff Convolution Topology

theorem OMA.solution : type_of% @OMA.S_mo_188257.main := by
  intro d f hf h
  constructor
  · refine ⟨fun n ↦ (bump d n).normed volume ⋆[lsmul ℝ ℝ, volume] f, ?_, ?_⟩
    · intro n
      exact (bump d n).hasCompactSupport_normed.contDiff_convolution_left
        (lsmul ℝ ℝ) (bump d n).contDiff_normed hf
    · exact fun x ↦ mollify_at hf (h x)
  · intro x ε hε
    apply squeeze_zero (fun r ↦ div_nonneg measureReal_nonneg measureReal_nonneg)
      (fun r ↦ density_bound hf x r ε hε)
    have hx := h x
    unfold LebesguePoint at hx
    simpa using hx.div_const ε

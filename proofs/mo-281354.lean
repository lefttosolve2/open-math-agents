import OMAStatements.S_mo_281354
import Mathlib

namespace Aux281354
open OMA.S_mo_281354

theorem lap_translate {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    laplacian (fun z => g (z - x)) y = laplacian g (y - x) := by
  unfold laplacian
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : (fun z => fderiv ℝ (fun z => g (z - x)) z (EuclideanSpace.single i 1))
      = fun z => (fun w => fderiv ℝ g w (EuclideanSpace.single i 1)) (z - x) := by
    funext z
    rw [fderiv_comp_sub]
  rw [h1]
  exact congrArg (fun L => L (EuclideanSpace.single i (1 : ℝ)))
    (fderiv_comp_sub (𝕜 := ℝ) (f := fun w => fderiv ℝ g w (EuclideanSpace.single i 1))
      (x := y) x)

theorem lap_continuous {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ) (hg : ContDiff ℝ 2 g) :
    Continuous (laplacian g) := by
  unfold laplacian
  refine continuous_finsetSum _ (fun i _ => ?_)
  have h1 : ContDiff ℝ 1 (fun z => fderiv ℝ g z (EuclideanSpace.single i 1)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h2 : ContDiff ℝ 0 (fun y => fderiv ℝ (fun z => fderiv ℝ g z (EuclideanSpace.single i 1)) y
      (EuclideanSpace.single i 1)) :=
    (h1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const
  exact h2.continuous

end Aux281354

open Aux281354 OMA.S_mo_281354

theorem OMA.solution : type_of% @OMA.S_mo_281354.main := by
  intro N hN x₀ ρ hρ f M hM H K hK hKc
  obtain ⟨δ, hδ, hδK⟩ := hKc.exists_cthickening_subset_open Metric.isOpen_ball hK
  let b0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hcont : Continuous (fun w => |laplacian (b0 : EuclideanSpace ℝ (Fin N) → ℝ) w|) :=
    (lap_continuous _ b0.contDiff).abs
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * ρ)).bddAbove_image
    hcont.continuousOn
  have hB' : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * ρ),
      |laplacian (b0 : EuclideanSpace ℝ (Fin N) → ℝ) w| ≤ B :=
    fun w hw => hB ⟨w, hw, rfl⟩
  have hB0 : 0 ≤ B :=
    (abs_nonneg _).trans (hB' 0 (Metric.mem_closedBall_self (by positivity)))
  refine ⟨M * B, fun x hx => ?_⟩
  have hxb : x ∈ Metric.ball x₀ ρ := hK hx
  let bx : ContDiffBump x := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hbx : (bx : EuclideanSpace ℝ (Fin N) → ℝ) = fun y => b0 (y - x) := by
    funext y
    simp [ContDiffBump.apply, bx, b0]
  have key := H x hxb δ (δ / 4) (by positivity) (by linarith)
    ((Metric.closedBall_subset_cthickening hx δ).trans hδK) bx bx.contDiff
    (fun y => ⟨bx.nonneg, bx.le_one⟩)
    (by
      rw [bx.tsupport_eq]
      exact Metric.closedBall_subset_ball (by show δ / 2 < δ; linarith))
    (fun y hy => bx.one_of_mem_closedBall hy)
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hM.le)
  refine Real.sSup_le ?_ hB0
  rintro _ ⟨y, hy, rfl⟩
  show |laplacian (bx : EuclideanSpace ℝ (Fin N) → ℝ) y| ≤ B
  rw [hbx, lap_translate]
  apply hB'
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  have h1 : dist y x₀ < ρ := hy
  have h2 : dist x x₀ < ρ := hxb
  have h3 := dist_triangle_right y x x₀
  linarith

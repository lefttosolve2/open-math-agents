import OMAStatements.S_mo_343613
import Mathlib.Tactic

namespace OMA.P_mo_343613

open OMA.S_mo_343613 MeasureTheory
open scoped BigOperators ContDiff NNReal ENNReal

private lemma hasMeanCurvature_ball_zero {δ : ℝ} (x : E 1)
    (hx : x ∈ Metric.ball (0 : E 1) δ) :
    HasMeanCurvatureAt 1 (Metric.ball (0 : E 1) δ) x 0 := by
  let U : Set (E 1) := (fun u : E 1 => x + u) ⁻¹' Metric.ball (0 : E 1) δ
  have hUopen : IsOpen U := Metric.isOpen_ball.preimage (continuous_const.add continuous_id)
  have h0U : (0 : E 1) ∈ U := by simpa [U] using hx
  refine ⟨U, Metric.ball (0 : E 1) δ, LinearIsometry.id, fun _ => 0, hUopen, h0U, Metric.isOpen_ball,
    hx, contDiffOn_const, rfl, ?_, ?_, ?_, ?_⟩
  · exact (hasFDerivWithinAt_const (0 : E 1) (0 : E 1) U).fderivWithin (hUopen.uniqueDiffOn 0 h0U)
  · intro _ _ _; simp
  · ext y
    simp only [Set.mem_image, Set.mem_inter_iff, and_self, U, Set.mem_preimage,
      LinearIsometry.id_apply, add_zero]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hy
      refine ⟨y - x, ?_, add_sub_cancel x y⟩
      simpa [add_sub_cancel] using hy
  · simp

private lemma hasMeanCurvature_eq_zero_of_n1 {M : Set (E 1)} {x H : E 1}
    (h : HasMeanCurvatureAt 1 M x H) : H = 0 := by
  rcases h with ⟨U, V, L, f, hUopen, h0U, _, _, _, _, _, horth, _, rfl⟩
  have hLsurj : Function.Surjective L := LinearMap.surjective_of_injective L.injective
  have hf0 : Set.EqOn f (fun _ => 0) U := by
    intro u hu
    obtain ⟨v, hv⟩ := hLsurj (f u)
    have hinner : inner ℝ (f u) (f u) = 0 := by
      nth_rw 2 [← hv]
      exact horth u hu v
    exact inner_self_eq_zero.mp hinner
  have hiter : iteratedFDerivWithin ℝ 2 f U 0 = 0 := by
    have heq : iteratedFDerivWithin ℝ 2 f U 0 = iteratedFDerivWithin ℝ 2 (fun _ : E 1 => (0 : E 1)) U 0 :=
      iteratedFDerivWithin_congr hf0 h0U 2
    rw [heq]
    simp [iteratedFDerivWithin_const_of_ne]
  simp [hiter]

lemma main_disproof : ¬ (type_of% @OMA.S_mo_343613.main) := by
  intro hmain
  obtain ⟨ε, hε, hM⟩ := hmain 1 1
  let μ : Measure (E 1) := Measure.euclideanHausdorffMeasure 1
  have hμ_eq : μ = volume := EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1
  let δ : ℝ := ((2 : ℝ) ^ (2020 : ℕ))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    dsimp [δ]
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (2020 : ℕ) := one_lt_pow₀ (by norm_num) (by norm_num)
    exact inv_lt_one_of_one_lt₀ h1
  let M : Set (E 1) := Metric.ball (0 : E 1) δ
  have hMsmooth : IsSmoothSubmanifold 1 M := fun x hx => ⟨0, hasMeanCurvature_ball_zero x hx⟩
  have h0M : (0 : E 1) ∈ M := Metric.mem_ball_self hδ_pos
  have hD : M ∩ Metric.ball (0 : E 1) 1 = M :=
    Set.inter_eq_left.mpr (Metric.ball_subset_ball (le_of_lt hδ_lt1))
  have hcurv0 : ∀ x ∈ M, meanCurvature 1 M x = 0 := by
    intro x hx
    unfold meanCurvature
    have hex : ∃ H : E 1, HasMeanCurvatureAt 1 M x H := hMsmooth x hx
    rw [dif_pos hex]
    exact hasMeanCurvature_eq_zero_of_n1 (Classical.choose_spec hex)
  have hint0 : (∫⁻ x in M ∩ Metric.ball (0 : E 1) 1,
      ENNReal.ofReal (‖meanCurvature 1 M x‖ ^ 1) ∂μ) = 0 := by
    rw [hD]
    have hzero : ∀ x ∈ M, ENNReal.ofReal (‖meanCurvature 1 M x‖ ^ 1) = 0 := by
      intro x hx
      rw [hcurv0 x hx]
      simp
    rw [setLIntegral_congr_fun Metric.isOpen_ball.measurableSet hzero]
    simp
  have hbound := hM M hMsmooth h0M (by rw [hint0]; exact bot_le)
  rw [hD] at hbound
  change ((2 : ENNReal) ^ (2019 : ℕ))⁻¹ * volume (Metric.ball (0 : E 1) 1) ≤ μ M at hbound
  rw [hμ_eq] at hbound
  have hball : volume (Metric.ball (0 : E 1) δ) = ENNReal.ofReal δ * volume (Metric.ball (0 : E 1) 1) := by
    have h1 := Measure.addHaar_ball (volume : Measure (E 1)) (0 : E 1) (le_of_lt hδ_pos)
    have hfin : Module.finrank ℝ (E 1) = 1 := by simp [E]
    simpa [hfin] using h1
  rw [hball] at hbound
  have hvol_ne0 : volume (Metric.ball (0 : E 1) 1) ≠ 0 :=
    ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one)
  have hvol_ne_top : volume (Metric.ball (0 : E 1) 1) ≠ ⊤ :=
    ne_of_lt MeasureTheory.measure_ball_lt_top
  have hcoeff : ((2 : ENNReal) ^ (2019 : ℕ))⁻¹ ≤ ENNReal.ofReal δ :=
    (ENNReal.mul_le_mul_iff_left hvol_ne0 hvol_ne_top).mp hbound
  have hlt : ENNReal.ofReal δ < ((2 : ENNReal) ^ (2019 : ℕ))⁻¹ := by
    have h2 : ((2 : ENNReal) ^ (2019 : ℕ))⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ (2019 : ℕ))⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      simp
    rw [h2]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    dsimp [δ]
    have hpow : (2 : ℝ) ^ (2019 : ℕ) < (2 : ℝ) ^ (2020 : ℕ) :=
      pow_lt_pow_right₀ (by norm_num) (by norm_num)
    exact inv_strictAnti₀ (by positivity) hpow
  exact not_le_of_gt hlt hcoeff

end OMA.P_mo_343613

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343613.main) :=
  OMA.P_mo_343613.main_disproof

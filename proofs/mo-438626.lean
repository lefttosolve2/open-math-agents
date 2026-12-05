import OMAStatements.S_mo_438626
import Mathlib
open OMA.S_mo_438626
namespace OMAAux_S_mo_438626
open Real
theorem main_aux : ¬ (∀ ρ : ℝ, 0 ≤ ρ →
      Metric.hausdorffDist T (Metric.closedBall 0 ρ₀) ≤
        Metric.hausdorffDist T (Metric.closedBall 0 ρ)) := by
  intro h
  have hρ : OMA.S_mo_438626.ρ₀ = (1 + √3) / 2 := by
    unfold OMA.S_mo_438626.ρ₀
    have e : π / 3 / 2 = π / 6 := by ring
    rw [e, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg _
  have h31 : 1 < √3 := by nlinarith
  have h32 : √3 < 2 := by nlinarith
  have hρ0 : 0 ≤ OMA.S_mo_438626.ρ₀ := by rw [hρ]; positivity
  set T := OMA.S_mo_438626.T with hT
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    intro y
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hmem : ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ T ↔
      -1 ≤ y 1 ∧ √3 * y 0 + y 1 ≤ 2 ∧ -(√3 * y 0) + y 1 ≤ 2 := fun y => Iff.rfl
  have hTbound : ∀ y ∈ T, ‖y‖ ≤ 2 := by
    intro y hy
    obtain ⟨a, b, c⟩ := (hmem y).1 hy
    have hy1 : y 1 ≤ 2 := by linarith
    have hsq : (√3 * y 0) ^ 2 ≤ (2 - y 1) ^ 2 := by
      apply sq_le_sq' <;> linarith
    rw [mul_pow, h3] at hsq
    have hn : ‖y‖ ^ 2 ≤ 2 ^ 2 := by
      rw [hnorm]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 - y 1) (by linarith : (0:ℝ) ≤ y 1 + 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hn
  have hdisk : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 → y ∈ T := by
    intro y hy
    have hn : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
      rw [← hnorm]
      exact pow_le_one₀ (norm_nonneg _) hy
    have hcs : ∀ s : ℝ, s ^ 2 = 3 → s * y 0 + y 1 ≤ 2 := by
      intro s hs
      have : (s * y 0 + y 1) ^ 2 ≤ 2 ^ 2 := by
        have e : (s ^ 2 + 1) * (y 0 ^ 2 + y 1 ^ 2) - (s * y 0 + y 1) ^ 2 = (s * y 1 - y 0) ^ 2 := by ring
        rw [hs] at e
        nlinarith [sq_nonneg (s * y 1 - y 0)]
      exact le_of_abs_le (abs_le_of_sq_le_sq this (by norm_num))
    refine (hmem y).2 ⟨?_, hcs _ h3, ?_⟩
    · nlinarith [sq_nonneg (y 0)]
    · have := hcs (-√3) (by rw [neg_sq, h3])
      rwa [neg_mul] at this
  set v : EuclideanSpace ℝ (Fin 2) := !₂[0, 2] with hv
  have hv0 : v 0 = 0 := by simp [hv]
  have hv1 : v 1 = 2 := by simp [hv]
  have hvT : v ∈ T := by
    refine (hmem v).2 ⟨?_, ?_, ?_⟩ <;> rw [hv1] <;> simp [hv0] <;> norm_num
  have hvn : ‖v‖ = 2 := by
    have : ‖v‖ ^ 2 = 2 ^ 2 := by rw [hnorm, hv0, hv1]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 this
  have hTbd : Bornology.IsBounded T := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
      fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    exact hTbound y hy
  have hupper : Metric.hausdorffDist T (Metric.closedBall 0 (3 / 2)) ≤ 1 / 2 := by
    refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) (fun x hx => ?_) (fun x hx => ?_)
    · have hx2 := hTbound x hx
      refine ⟨(3 / 4 : ℝ) • x, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      · have e : x - (3 / 4 : ℝ) • x = (1 / 4 : ℝ) • x := by module
        rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
    · rw [mem_closedBall_zero_iff] at hx
      refine ⟨(2 / 3 : ℝ) • x, hdisk _ ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      · have e : x - (2 / 3 : ℝ) • x = (1 / 3 : ℝ) • x := by module
        rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
  have hlower : 2 - OMA.S_mo_438626.ρ₀ ≤ Metric.hausdorffDist T (Metric.closedBall 0 OMA.S_mo_438626.ρ₀) := by
    have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) OMA.S_mo_438626.ρ₀).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hρ0⟩
    have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨v, hvT⟩ hne hTbd
      Metric.isBounded_closedBall
    refine le_trans ?_ (Metric.infDist_le_hausdorffDist_of_mem hvT fin)
    refine (Metric.le_infDist hne).2 fun y hy => ?_
    rw [mem_closedBall_zero_iff] at hy
    have := norm_sub_norm_le v y
    rw [dist_eq_norm]
    linarith
  have h1 := h (3 / 2) (by norm_num)
  have : OMA.S_mo_438626.ρ₀ < 3 / 2 := by rw [hρ]; linarith
  linarith
end OMAAux_S_mo_438626

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438626.main) := by exact @OMAAux_S_mo_438626.main_aux

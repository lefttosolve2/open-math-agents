import OMAStatements.S_mo_438626
import Mathlib

open OMA.S_mo_438626

theorem OMA.sq438626 (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, Real.sqrt_le_iff]
  exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩

theorem OMA.normT438626 (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ T) : ‖x‖ ≤ 2 := by
  rw [OMA.sq438626 x 2 (by norm_num)]
  obtain ⟨h1, h2, h3⟩ := hx
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : 4 - x 0 ^ 2 - x 1 ^ 2
      = 2 / 3 * ((x 1 + 1) * (2 - Real.sqrt 3 * x 0 - x 1)
          + (x 1 + 1) * (2 + Real.sqrt 3 * x 0 - x 1))
        + 1 / 3 * ((2 - Real.sqrt 3 * x 0 - x 1) * (2 + Real.sqrt 3 * x 0 - x 1)) := by
    linear_combination (1 / 3 * x 0 ^ 2) * hs2
  have ha : 0 ≤ x 1 + 1 := by linarith
  have hb : 0 ≤ 2 - Real.sqrt 3 * x 0 - x 1 := by linarith
  have hc : 0 ≤ 2 + Real.sqrt 3 * x 0 - x 1 := by linarith
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]

theorem OMA.disk438626 (y : EuclideanSpace ℝ (Fin 2)) (hy : ‖y‖ ≤ 1) : y ∈ T := by
  rw [OMA.sq438626 y 1 (by norm_num)] at hy
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : (Real.sqrt 3 * y 0 + y 1) ^ 2
      = 4 * (y 0 ^ 2 + y 1 ^ 2) - (y 0 - Real.sqrt 3 * y 1) ^ 2 := by
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * hs2
  have e2 : (-(Real.sqrt 3 * y 0) + y 1) ^ 2
      = 4 * (y 0 ^ 2 + y 1 ^ 2) - (y 0 + Real.sqrt 3 * y 1) ^ 2 := by
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * hs2
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 + 1)]
  · nlinarith [sq_nonneg (y 0 - Real.sqrt 3 * y 1), sq_nonneg (Real.sqrt 3 * y 0 + y 1 - 2)]
  · nlinarith [sq_nonneg (y 0 + Real.sqrt 3 * y 1), sq_nonneg (-(Real.sqrt 3 * y 0) + y 1 - 2)]

theorem OMA.rho438626 : ρ₀ = 1 / 2 * (1 + Real.sqrt 3) := by
  unfold ρ₀
  rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438626.main) := by
  intro h
  have h1 := h (3 / 2) (by norm_num)
  have hs3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hρ : ρ₀ < 3 / 2 := by
    rw [OMA.rho438626]
    linarith
  have hρ0 : 0 ≤ ρ₀ := by
    rw [OMA.rho438626]
    have := Real.sqrt_nonneg 3
    linarith
  have hup : Metric.hausdorffDist T (Metric.closedBall 0 (3 / 2)) ≤ 1 / 2 := by
    apply Metric.hausdorffDist_le_of_mem_dist (by norm_num)
    · intro x hx
      refine ⟨(3 / 4 : ℝ) • x, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        have := OMA.normT438626 x hx
        linarith
      · have e : x - (3 / 4 : ℝ) • x = (1 / 4 : ℝ) • x := by
          module
        rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        have := OMA.normT438626 x hx
        linarith
    · intro x hx
      rw [mem_closedBall_zero_iff] at hx
      refine ⟨(2 / 3 : ℝ) • x, ?_, ?_⟩
      · apply OMA.disk438626
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        linarith
      · have e : x - (2 / 3 : ℝ) • x = (1 / 3 : ℝ) • x := by
          module
        rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        linarith
  have hv : (!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) ∈ T := by
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num
  have hvn : ‖(!₂[0, 2] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hTne : T.Nonempty := ⟨_, hv⟩
  have hfin : Metric.hausdorffEDist T (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀) ≠ ⊤ := by
    refine Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hTne
      ⟨0, Metric.mem_closedBall_self hρ0⟩ ?_ Metric.isBounded_closedBall
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact OMA.normT438626 x hx
  have hlow := Metric.infDist_le_hausdorffDist_of_mem hv hfin
  have hinf : 2 - ρ₀ ≤ Metric.infDist (!₂[0, 2] : EuclideanSpace ℝ (Fin 2))
      (Metric.closedBall 0 ρ₀) := by
    rw [Metric.le_infDist ⟨0, Metric.mem_closedBall_self hρ0⟩]
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    rw [dist_eq_norm]
    have := norm_sub_norm_le (!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) y
    rw [hvn] at this
    linarith
  linarith

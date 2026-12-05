import OMAStatements.S_mo_438626

namespace OMA.X_mo_438626
open OMA.S_mo_438626

lemma nsq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma rho0 : ρ₀ = (1 + Real.sqrt 3) / 2 := by
  have h1 : Real.pi / 3 / 2 = Real.pi / 6 := by ring
  rw [ρ₀, h1, Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

lemma normT {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T) : ‖x‖ ≤ 2 := by
  obtain ⟨a, b, c⟩ := hx
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have e : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [nsq]
    have p1 : 0 ≤ (2 - Real.sqrt 3 * x 0 - x 1) * (2 + Real.sqrt 3 * x 0 - x 1) :=
      mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ (x 1 + 1) * (2 - x 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  nlinarith [norm_nonneg x]

lemma ballT {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) : y ∈ T := by
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
    rw [← nsq]; nlinarith [norm_nonneg y]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (y 0)]
  · nlinarith [sq_nonneg (Real.sqrt 3 * y 1 - y 0), sq_nonneg (Real.sqrt 3 * y 0 + y 1 - 2)]
  · nlinarith [sq_nonneg (Real.sqrt 3 * y 1 + y 0), sq_nonneg (-(Real.sqrt 3 * y 0) + y 1 - 2)]

lemma upper : Metric.hausdorffDist T (Metric.closedBall 0 (3 / 2)) ≤ 1 / 2 := by
  apply Metric.hausdorffDist_le_of_mem_dist (by norm_num)
  · intro x hx
    refine ⟨(3 / 4 : ℝ) • x, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul]
      have := normT hx
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    · rw [dist_eq_norm, show x - (3 / 4 : ℝ) • x = (1 / 4 : ℝ) • x by module, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have := normT hx; linarith
  · intro x hx
    rw [mem_closedBall_zero_iff] at hx
    refine ⟨(2 / 3 : ℝ) • x, ballT ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    · rw [dist_eq_norm, show x - (2 / 3 : ℝ) • x = (1 / 3 : ℝ) • x by module, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith

lemma lower : (3 - Real.sqrt 3) / 2 ≤ Metric.hausdorffDist T (Metric.closedBall 0 ρ₀) := by
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hr : 0 ≤ ρ₀ := by rw [rho0]; positivity
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 2 with hv
  have v0 : v 0 = 0 := by simp [hv]
  have v1 : v 1 = 2 := by simp [hv]
  have vT : v ∈ T := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [v0, v1] <;> norm_num
  have nv : ‖v‖ = 2 := by
    have := nsq v; rw [v0, v1] at this
    nlinarith [norm_nonneg v]
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ₀).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr⟩
  have Tb : Bornology.IsBounded T := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨2, fun x hx => by rw [mem_closedBall_zero_iff]; exact normT hx⟩
  have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨v, vT⟩ hne Tb
    Metric.isBounded_closedBall
  refine le_trans ?_ (Metric.infDist_le_hausdorffDist_of_mem vT fin)
  rw [Metric.le_infDist hne]
  intro y hy
  rw [mem_closedBall_zero_iff] at hy
  rw [dist_eq_norm]
  have := norm_sub_norm_le v y
  rw [rho0] at hy
  linarith

end OMA.X_mo_438626

open OMA.X_mo_438626 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438626.main) := by
  intro h
  have h1 := h (3 / 2) (by norm_num)
  have h2 := OMA.X_mo_438626.upper
  have h3 := OMA.X_mo_438626.lower
  have s3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

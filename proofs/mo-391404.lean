import OMAStatements.S_mo_391404

open EuclideanGeometry

theorem OMA.solution : type_of% @OMA.S_mo_391404.main := by
  intro A B C D
  have hA := EuclideanGeometry.law_cos D A B
  have hC := EuclideanGeometry.law_cos B C D
  simp only [dist_comm D B, dist_comm B A] at hA
  simp only [dist_comm D C] at hC
  have trig (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 ∧
      Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    have h : 2 * (x / 2) = x := by ring
    constructor
    · conv_lhs => rw [← h]
      exact Real.cos_two_mul_eq_one_sub (x / 2)
    · conv_lhs => rw [← h]
      exact Real.cos_two_mul (x / 2)
  constructor
  · rw [(trig _).1] at hA
    rw [(trig _).2] at hC
    nlinarith only [hA, hC]
  · rw [(trig _).2] at hA
    rw [(trig _).1] at hC
    nlinarith only [hA, hC]

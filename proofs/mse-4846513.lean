import OMAStatements.S_mse_4846513
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4846513.main := by
  intro n z hn hs
  have L : ∀ s : Finset ℕ, ‖∏ j ∈ s, z j‖ ≤ ∏ j ∈ s, (1 + ‖1 - z j‖) ∧
      ‖1 - ∏ j ∈ s, z j‖ ≤ ∏ j ∈ s, (1 + ‖1 - z j‖) - 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      have hz : ‖z j‖ ≤ 1 + ‖1 - z j‖ := by
        have : z j = 1 - (1 - z j) := by ring
        calc ‖z j‖ = ‖1 - (1 - z j)‖ := by rw [← this]
          _ ≤ ‖(1 : ℂ)‖ + ‖1 - z j‖ := norm_sub_le _ _
          _ = 1 + ‖1 - z j‖ := by simp
      have hQ : 0 ≤ ∏ j ∈ s, (1 + ‖1 - z j‖) := Finset.prod_nonneg (fun i _ => by positivity)
      constructor
      · rw [norm_mul]
        exact mul_le_mul hz ih1 (norm_nonneg _) (by positivity)
      · have : 1 - z j * ∏ i ∈ s, z i = (1 - ∏ i ∈ s, z i) + (1 - z j) * ∏ i ∈ s, z i := by ring
        rw [this]
        calc ‖(1 - ∏ i ∈ s, z i) + (1 - z j) * ∏ i ∈ s, z i‖
            ≤ ‖1 - ∏ i ∈ s, z i‖ + ‖1 - z j‖ * ‖∏ i ∈ s, z i‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul]
          _ ≤ (∏ i ∈ s, (1 + ‖1 - z i‖) - 1) + ‖1 - z j‖ * ∏ i ∈ s, (1 + ‖1 - z i‖) := by
              gcongr
          _ = (1 + ‖1 - z j‖) * ∏ i ∈ s, (1 + ‖1 - z i‖) - 1 := by ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hs
  set S := ∑ j ∈ Finset.Icc 1 m, ‖1 - z j‖ with hS
  set Q := ∏ j ∈ Finset.Icc 1 m, (1 + ‖1 - z j‖) with hQdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hQexp : Q ≤ Real.exp S := by
    rw [hS, Real.exp_sum]
    apply Finset.prod_le_prod (fun i _ => by positivity)
    intro i _
    have := Real.add_one_le_exp (‖1 - z i‖)
    linarith
  have hexp : Real.exp S ≤ 1 + 2 * S := by
    have h1 := Real.add_one_le_exp (-S)
    have h2 : Real.exp S * Real.exp (-S) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp S := Real.exp_pos S
    nlinarith
  have hQ : Q ≤ 1 + 2 * S := hQexp.trans hexp
  obtain ⟨L1, L2⟩ := L (Finset.Icc 1 m)
  rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  set P := ∏ j ∈ Finset.Icc 1 m, z j
  have : 1 - P * z (m + 1) = (1 - P) + P * (1 - z (m + 1)) := by ring
  rw [this]
  calc ‖(1 - P) + P * (1 - z (m + 1))‖ ≤ ‖1 - P‖ + ‖P‖ * ‖1 - z (m + 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ (Q - 1) + Q * ‖1 - z (m + 1)‖ := by gcongr
    _ ≤ 2 * S + 2 * ‖1 - z (m + 1)‖ := by
        have : Q ≤ 2 := by linarith
        have := norm_nonneg (1 - z (m + 1))
        nlinarith
    _ = 2 * (S + ‖1 - z (m + 1)‖) := by ring

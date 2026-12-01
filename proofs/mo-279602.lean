import OMAStatements.S_mo_279602
open OMA.S_mo_279602

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz
    have nz : z ≠ 0 := by
      intro h; simp [h] at hz
    have hpow (r : ℝ) : ‖z ^ (r : ℂ)‖ = 1 := by
      rw [Complex.norm_cpow_of_ne_zero nz]
      simp [hz]
    calc
      ‖S N z‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ := by
        unfold S
        exact norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact hpow (H n)
      _ = N := by simp
  · simp [S, Finset.sum_const]

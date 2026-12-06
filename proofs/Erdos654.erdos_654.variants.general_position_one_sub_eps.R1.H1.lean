import OMAReductions.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1

/-!
Proof of `H1` for `Erdos654.erdos_654.variants.general_position_one_sub_eps.R1`.
-/

theorem OMA.solution :
    OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1.H1 := by
  intro h ε hε
  filter_upwards [h ε hε] with n hn A hAn hAgp
  have hsum := hn A hAn hAgp
  by_contra hno
  push_neg at hno
  have hle : ∑ x ∈ A, (Erdos654.distinctDistancesFrom A x : ℝ) ≤
      ∑ _x ∈ A, (1 - ε) * (n : ℝ) := Finset.sum_le_sum hno
  rw [Finset.sum_const, nsmul_eq_mul, hAn] at hle
  linarith

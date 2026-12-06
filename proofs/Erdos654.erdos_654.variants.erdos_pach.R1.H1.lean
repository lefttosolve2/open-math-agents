import OMAReductions.R_Erdos654_erdos_654_variants_erdos_pach_R1

/-!
Proof of `H1` for `Erdos654.erdos_654.variants.erdos_pach.R1`.
-/

theorem OMA.solution :
    OMA.R_Erdos654_erdos_654_variants_erdos_pach_R1.H1 := by
  intro h ε hε
  filter_upwards [h ε hε] with n hn A hAn hAgp hAc
  have hsum := hn A hAn hAgp hAc
  by_contra hno
  push Not at hno
  have hle : ∑ x ∈ A, (distinctDistancesFrom A x : ℝ) ≤
      ∑ _x ∈ A, (1 - ε) * (n : ℝ) := Finset.sum_le_sum hno
  simp only [Finset.sum_const, nsmul_eq_mul, hAn] at hle
  linarith

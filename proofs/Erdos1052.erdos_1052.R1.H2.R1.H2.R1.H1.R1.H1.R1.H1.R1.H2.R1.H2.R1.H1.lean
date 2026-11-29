import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! The components at 19 and 137089 both contribute a factor of 5 to the unitary divisor sum.
Credit: @proxical. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hlarge
  intros
  have h19 : 19 ∣ n := by assumption
  have h137sq : 137089 ^ 2 ∣ n := by assumption
  have hodd : n.factorization 137089 % 2 = 1 := by assumption
  have no_small_square (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hsmall : p < 128) :
      ¬ p ^ 2 ∣ n := by
    intro hsq
    exact (Nat.not_le_of_lt hsmall) (hlarge p ((hS p).2 ⟨hp, hodd, hsq⟩)).1
  have prime19 : Nat.Prime 19 := by decide
  have exp19 : n.factorization 19 = 1 := by
    have lower : 1 ≤ n.factorization 19 :=
      (prime19.pow_dvd_iff_le_factorization hn.2.ne').1 (by simpa using h19)
    have upper : ¬ 2 ≤ n.factorization 19 := fun h =>
      no_small_square 19 prime19 (by decide) (by decide)
        ((prime19.pow_dvd_iff_le_factorization hn.2.ne').2 h)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge upper)) lower
  have h137 : 137089 ∣ n :=
    (dvd_pow_self 137089 (by decide : 2 ≠ 0)).trans h137sq
  apply False.elim
  apply no_small_square 5 (by decide) (by decide) (by decide)
  apply Fermat6New.square_from_two hn prime19 (by norm_num : Nat.Prime 137089)
    h19 h137 (by decide) (by decide)
  · rw [exp19]
    decide
  · exact Fermat6New.residue_dvd (b := 137089) (d := 1) (p := 5) hodd (by decide)

import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_all_odd_R1_H2_R1.H1 := by
  intro n a hn ha hbound
  obtain ⟨k, hk⟩ := hn
  have evenPow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
  have h3 : ¬ 3 ∣ 2 ^ a :=
    fun h => (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  have h5 : ¬ 5 ∣ 2 ^ a :=
    fun h => (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  have clean : ∃ i : ℕ, i < 3 ∧ ¬ 4 ∣ n - 2 ^ (a + i) ∧
      ¬ 9 ∣ n - 2 ^ (a + i) ∧ ¬ 25 ∣ n - 2 ^ (a + i) := by
    by_contra! bad
    have b0 := bad 0 (by decide)
    have b1 := bad 1 (by decide)
    have b2 := bad 2 (by decide)
    simp only [pow_add, pow_zero, pow_one, mul_one, show (2 : ℕ) ^ 2 = 4 by decide]
      at b0 b1 b2 hbound
    omega
  obtain ⟨i, hi, h4, h9, h25⟩ := clean
  refine ⟨i, hi, ?_⟩
  intro p hp hlt
  interval_cases p <;> first | exact h4 | exact h9 | exact h25 | exact absurd hp (by decide)

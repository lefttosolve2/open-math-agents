import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1

/-! The valuation at three of one plus a positive power. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1.H1 := by
  intro q e he
  split_ifs with h
  · rcases h with ⟨hq, ho⟩
    have hsum : 3 ∣ q + 1 := by omega
    have hq3 : ¬ 3 ∣ q := by omega
    simp only [Nat.factorization_def _ Nat.prime_three]
    simpa [add_comm] using padicValNat.pow_add_pow (by decide : Odd 3) hsum hq3 ho
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hp : q ^ e % 3 = 2 := by omega
    have hm := Nat.pow_mod q e 3
    have hq : q % 3 = 2 := by
      by_contra hn
      have cases : q % 3 = 0 ∨ q % 3 = 1 := by omega
      rcases cases with hz | hu
      · simp [hz, zero_pow he.ne', hp] at hm
      · simp [hu, hp] at hm
    apply h
    refine ⟨hq, ?_⟩
    by_contra hn
    obtain ⟨k, hk⟩ := (Nat.not_odd_iff_even.mp hn)
    have hs : q ^ 2 ≡ 1 [MOD 3] := by
      change q ^ 2 % 3 = 1 % 3
      rw [Nat.pow_mod, hq]
    have hk' : e = 2 * k := by omega
    have hkmod := hs.pow k
    change (q ^ 2) ^ k % 3 = 1 ^ k % 3 at hkmod
    simp [← pow_mul, ← hk', hp] at hkmod

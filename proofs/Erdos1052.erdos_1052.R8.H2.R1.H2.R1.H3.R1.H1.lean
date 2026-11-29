import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R1_H3_R1.H1 := by
  intro p e hp hp2 hv
  have hodd : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun h => by
    rcases Nat.even_or_odd p with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact absurd (hp.eq_one_or_self_of_dvd 2 ⟨r, by omega⟩) (by omega)
    · omega)
  have h4 : 4 ∣ p ^ e + 1 := by
    have h1 := pow_padicValNat_dvd (p := 2) (n := p ^ e + 1)
    exact (pow_dvd_pow 2 hv).trans h1
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hr : p % 4 = 3 := by
    rcases hp4 with h | h
    · exfalso
      have : p ^ e % 4 = 1 := by rw [Nat.pow_mod, h]; simp
      omega
    · exact h
  have ho : Odd e := by
    rcases Nat.even_or_odd e with ⟨j, hj⟩ | h
    · exfalso
      have : p ^ e % 4 = 1 := by
        rw [hj, ← two_mul, pow_mul, Nat.pow_mod]
        have : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hr]
        rw [this]; simp
      omega
    · exact h
  refine ⟨hr, ho, ?_⟩
  obtain ⟨m, rfl⟩ := ho
  have key : ∀ m : ℕ, ∃ k, k % 2 = 1 ∧ p ^ (2 * m + 1) + 1 = (p + 1) * k := by
    intro m
    induction m with
    | zero => exact ⟨1, rfl, by ring⟩
    | succ m ih =>
      obtain ⟨k, hk, hk'⟩ := ih
      have hp1 : 1 ≤ p := hp.one_lt.le
      have hle : p - 1 ≤ p ^ 2 * k := by
        have : 1 ≤ k := by omega
        have h2 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
        have h3 : p ^ 2 ≤ p ^ 2 * k := Nat.le_mul_of_pos_right _ this
        omega
      refine ⟨p ^ 2 * k - (p - 1), ?_, ?_⟩
      · have : p ^ 2 * k % 2 = 1 := by
          rw [Nat.mul_mod, Nat.pow_mod, hodd, hk]
        omega
      · zify [hle, hp1] at hk' ⊢
        have : (p : ℤ) ^ (2 * (m + 1) + 1) = p ^ 2 * p ^ (2 * m + 1) := by ring
        rw [this]
        linear_combination (p : ℤ) ^ 2 * hk'
  obtain ⟨k, hk, hk'⟩ := key m
  rw [hk', padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ k), add_zero]

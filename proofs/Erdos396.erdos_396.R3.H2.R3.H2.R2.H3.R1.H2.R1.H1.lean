import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1

/- Each j in 1..a contributes exactly 1: n ≡ -1 (mod p^j) gives ⌊2n/p^j⌋ = 2⌊n/p^j⌋ + 1. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1.H1 := by
  intro p a n hp hn h
  have hle : p ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) h
  have ha : a < p ^ a := Nat.lt_pow_self hp.one_lt
  have hterm : ∀ j ∈ Finset.Ico 1 (a + 1), (2 * n) / p ^ j - 2 * (n / p ^ j) = 1 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hq : 2 ≤ p ^ j := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    obtain ⟨c, hc⟩ := (pow_dvd_pow p (show j ≤ a by omega)).trans h
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by
      rcases c with _ | c
      · simp at hc
      · omega⟩
    generalize p ^ j = q at hc hq
    have e1 : n / q = d := by
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    have e2 : (2 * n) / q = 2 * d + 1 := by
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    rw [e1, e2]; omega
  calc a = ∑ j ∈ Finset.Ico 1 (a + 1), 1 := by simp
    _ = ∑ j ∈ Finset.Ico 1 (a + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        (Finset.sum_congr rfl hterm).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))

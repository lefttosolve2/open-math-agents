import OMAStatements.S_oeis_a047239

open OMA.S_oeis_a047239

theorem OMA.solution : type_of% @OMA.S_oeis_a047239.main := by
  intro n hn
  have am {k} (hk : 1 ≤ k) : a k % 6 = 1 ∨ a k % 6 = 2 := by unfold a; split_ifs <;> omega
  have mono : StrictMono a := strictMono_nat_of_lt_succ fun _ => by unfold a; split_ifs <;> omega
  refine ⟨⟨by have := am (by omega : 1 ≤ n); omega, mono (by omega), fun i j k hi _ _ hk _ => ?_⟩,
    fun m ⟨_, hlo, hno⟩ => by_contra fun hlt => ?_⟩
  · have := am hi; have := am (by omega : 1 ≤ j); have := am (by omega : 1 ≤ k)
    have := am (by omega : 1 ≤ n); omega
  · push Not at hlt
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · have e1 : a (n - 1) = 6 * t - 5 := by unfold a; split_ifs <;> omega
      have e2 : a n = 6 * t - 4 := by unfold a; split_ifs <;> omega
      omega
    · have a1 : a 1 = 1 := rfl
      have a2 : a 2 = 2 := rfl
      have e0 : a (2 * t - 1) = 6 * t - 5 := by unfold a; split_ifs <;> omega
      have e1 : a (2 * t) = 6 * t - 4 := by unfold a; split_ifs <;> omega
      have e2 : a n = 6 * t + 1 := by unfold a; split_ifs <;> omega
      have e1' : a (n - 1) = 6 * t - 4 := by rw [show n - 1 = 2 * t by omega, e1]
      rw [e1'] at hlo; rw [e2] at hlt
      rcases (by omega : m = 6 * t - 3 ∨ m = 6 * t - 2 ∨ m = 6 * t - 1 ∨ m = 6 * t) with h | h | h | h
      · exact hno 1 1 (2 * t - 1) le_rfl le_rfl (by omega) (by omega) (by rw [a1, e0]; omega)
      · exact hno 1 1 (2 * t) le_rfl le_rfl (by omega) (by omega) (by rw [a1, e1]; omega)
      · exact hno 1 2 (2 * t) le_rfl (by decide) (by omega) (by omega) (by rw [a1, a2, e1]; omega)
      · exact hno 2 2 (2 * t) (by decide) le_rfl (by omega) (by omega) (by rw [a2, e1]; omega)

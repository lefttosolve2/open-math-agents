import OMAReductions.R_oeis_a367711_R1_H2_R2_H1_R1

namespace OMA.A367711Init

open OMA.S_oeis_a367711

theorem next_eq (l : List ℕ) (m : ℕ)
    (h : 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (sopfr (l.headD 0)))
    (hlow : ∀ k < m, ¬ (0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (sopfr (l.headD 0)))) :
    next l = m := by
  unfold next
  apply le_antisymm (Nat.sInf_le h)
  apply le_csInf ⟨m, h⟩
  intro k hk
  by_contra hlt
  exact hlow k (by omega) hk

theorem n1 : next [2] = 4 := by
  apply next_eq
  · refine ⟨by norm_num, by simp, ?_⟩
    simp [sopfr]
  · intro k hk ⟨hp, hn, hs⟩
    interval_cases k <;> simp_all [sopfr]

theorem n2 : next [4, 2] = 6 := by
  apply next_eq
  · refine ⟨by norm_num, by simp, ?_⟩
    simp [sopfr]
  · intro k hk ⟨hp, hn, hs⟩
    interval_cases k <;> simp_all [sopfr]

theorem n3 : next [6, 4, 2] = 5 := by
  apply next_eq
  · refine ⟨by norm_num, by simp, ?_⟩
    simp [sopfr]
  · intro k hk ⟨hp, hn, hs⟩
    interval_cases k <;> simp_all [sopfr]

theorem n4 : next [5, 6, 4, 2] = 10 := by
  apply next_eq
  · refine ⟨by norm_num, by simp, ?_⟩
    simp [sopfr]
  · intro k hk ⟨hp, hn, hs⟩
    interval_cases k <;> simp_all [sopfr]

theorem n5 : next [10, 5, 6, 4, 2] = 7 := by
  apply next_eq
  · refine ⟨by norm_num, by simp, ?_⟩
    simp [sopfr]
  · intro k hk ⟨hp, hn, hs⟩
    interval_cases k <;> simp_all [sopfr]

theorem n6 : next [7, 10, 5, 6, 4, 2] = 14 := by
  apply next_eq
  · refine ⟨by norm_num, by simp, ?_⟩
    simp [sopfr]
  · intro k hk ⟨hp, hn, hs⟩
    interval_cases k <;> simp_all [sopfr]

theorem n7 : next [14, 7, 10, 5, 6, 4, 2] = 3 := by
  apply next_eq
  · refine ⟨by norm_num, by simp, ?_⟩
    simp [sopfr]
  · intro k hk ⟨hp, hn, hs⟩
    interval_cases k <;> simp_all [sopfr]

end OMA.A367711Init

open OMA.A367711Init in
theorem OMA.solution : OMA.R_oeis_a367711_R1_H2_R2_H1_R1.H1 := by
  intro n h1 h2
  interval_cases n <;>
    simp [OMA.S_oeis_a367711.a, OMA.S_oeis_a367711.terms, n1, n2, n3, n4, n5, n6, n7]

import OMAReductions.R_oeis_a353408_R1_H2_R1

namespace OMA.A353408Seed

open OMA.S_oeis_a353408

theorem next_eq (l : List ℕ) (m : ℕ)
    (h : m.Prime ∧ m ∉ l ∧ (l.headD 0 + m).primeFactorsList.length = 2)
    (hlow : ∀ k < m, ¬ (k.Prime ∧ k ∉ l ∧ (l.headD 0 + k).primeFactorsList.length = 2)) :
    next l = m := by
  unfold next
  apply le_antisymm (Nat.sInf_le h)
  apply le_csInf ⟨m, h⟩
  intro k hk
  by_contra hlt
  exact hlow k (by omega) hk

theorem t1 : next [2] = 7 := by
  apply next_eq
  · refine ⟨by norm_num, by simp, ?_⟩
    simp [Nat.primeFactorsList_ofNat]
  · intro k hk ⟨hp, hn, hs⟩
    interval_cases k <;> simp_all [Nat.primeFactorsList_ofNat] <;> norm_num at hp

theorem t2 : next [7, 2] = 3 := by
  apply next_eq
  · refine ⟨by norm_num, by simp, ?_⟩
    simp [Nat.primeFactorsList_ofNat]
  · intro k hk ⟨hp, hn, hs⟩
    interval_cases k <;> simp_all [Nat.primeFactorsList_ofNat] <;> norm_num at hp

theorem t3 : next [3, 7, 2] = 11 := by
  apply next_eq
  · refine ⟨by norm_num, by simp, ?_⟩
    simp [Nat.primeFactorsList_ofNat]
  · intro k hk ⟨hp, hn, hs⟩
    interval_cases k <;> simp_all [Nat.primeFactorsList_ofNat] <;> norm_num at hp

end OMA.A353408Seed

theorem OMA.solution : OMA.R_oeis_a353408_R1_H2_R1.H1 := by
  refine ⟨4, by norm_num, ?_⟩
  simp only [OMA.S_oeis_a353408.a, OMA.S_oeis_a353408.terms]
  rw [OMA.A353408Seed.t1, OMA.A353408Seed.t2, OMA.A353408Seed.t3]
  rfl

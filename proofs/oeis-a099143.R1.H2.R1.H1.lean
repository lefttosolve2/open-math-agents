import OMAReductions.R_oeis_a099143_R1_H2_R1

open OMA.S_oeis_a099143

theorem top_sol (k m : ℕ) (hk : 1 ≤ k) (h : kempner k = m) (hm : m.Prime) : m ∣ k := by
  have h1 := (OMA.R_oeis_a099143_R1_H2_R1.kempner_mem (m := m) hk).1 (le_of_eq h)
  by_contra hc
  have hcop : Nat.Coprime k m := (hm.coprime_iff_not_dvd.2 hc).symm
  have h2m := hm.two_le
  have h3 : k ∣ (m - 1).factorial := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [Nat.mul_factorial_pred (by omega)]
    exact h1.2
  have := (OMA.R_oeis_a099143_R1_H2_R1.kempner_mem (m := m - 1) hk).2 ⟨by omega, h3⟩
  omega

theorem sf3_sol (n : ℕ) (hn : 1 < n) (hs : Squarefree n) (ho : Odd n) (j : ℕ) (hj : 1 ≤ j)
    (h : kempner n = kempner j) (hd : kempner n ∣ n → kempner n ∣ 6) : n = 3 := by
  have e := OMA.R_oeis_a099143_R1_H2_R1.kempner_of_squarefree hn hs
  have hmem := Finset.max'_mem n.primeFactors (Nat.nonempty_primeFactors.mpr (by omega))
  rw [← e] at hmem
  have hp := Nat.prime_of_mem_primeFactors hmem
  have h6 := hd (Nat.dvd_of_mem_primeFactors hmem)
  have hle : kempner n ≤ 3 := by
    have h6' : kempner n ∣ 2 * 3 := h6
    rcases (Nat.Prime.dvd_mul hp).1 h6' with h | h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · exact Nat.le_of_dvd (by omega) h
  have hsub : n.primeFactors ⊆ {3} := by
    intro q hq
    have h1 : q ≤ kempner n := e ▸ Finset.le_max' _ _ hq
    have h2 := (Nat.prime_of_mem_primeFactors hq).two_le
    have h3 : q ≠ 2 := by
      rintro rfl
      have := Nat.dvd_of_mem_primeFactors hq
      rw [Nat.odd_iff] at ho
      omega
    rw [Finset.mem_singleton]
    omega
  have hpr := Nat.prod_primeFactors_of_squarefree hs
  rcases Finset.subset_singleton_iff.1 hsub with h | h
  · rw [h, Finset.prod_empty] at hpr
    omega
  · rw [h, Finset.prod_singleton] at hpr
    omega

theorem OMA.solution : OMA.R_oeis_a099143_R1_H2_R1.H1 := by
  intro k hk ho _ _ _ hs heq
  have hn : 1 < k + 6 := by omega
  have e := OMA.R_oeis_a099143_R1_H2_R1.kempner_of_squarefree hn hs
  have hmem := Finset.max'_mem (k + 6).primeFactors (Nat.nonempty_primeFactors.mpr (by omega))
  rw [← e] at hmem
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hpk : kempner (k + 6) ∣ k := top_sol k _ hk heq hp
  have h3 := sf3_sol (k + 6) hn hs (by rw [Nat.odd_iff] at ho ⊢; omega) k hk heq.symm
    (fun h => (Nat.dvd_add_right hpk).1 h)
  omega

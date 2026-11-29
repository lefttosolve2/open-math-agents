import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H2.R1.H3
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H2_R1.H3 := by
  intro n hn hEq
  let f := fun p => (1 + p ^ n.factorization p).factorization 2
  have hpos : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := by
    intro p hp
    omega
  have hsumAll : ∑ p ∈ n.primeFactors, f p = (2 * n).factorization 2 := by
    have hprod := Nat.factorization_prod hpos
    have : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
        ∑ p ∈ n.primeFactors, f p := by
      rw [hprod, Finset.sum_apply']
    rw [← this, hEq]
  have hR : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    have hmul := Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (Nat.ne_of_gt hn)
    have : (2 * n).factorization 2 = Nat.factorization 2 2 + n.factorization 2 := by
      simpa [Finsupp.add_apply] using congrArg (fun g : ℕ →₀ ℕ => g 2) hmul
    rw [this, Nat.Prime.factorization_self Nat.prime_two]
    omega
  have hge : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ f p := by
    intro p hp
    have hp' : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp'
    have hmod : p % 2 = 1 := by
      have hlt : p % 2 < 2 := Nat.mod_lt _ (by decide)
      have hne0 : p % 2 ≠ 0 := by
        intro z
        have hd : 2 ∣ p := (Nat.dvd_iff_mod_eq_zero).mpr z
        exact hne (Eq.symm ((Nat.Prime.eq_one_or_self_of_dvd hpr hd).resolve_left (by decide)))
      omega
    have hpow : (p ^ n.factorization p) % 2 = 1 := by
      have : ∀ k, (p ^ k) % 2 = 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.pow_succ, Nat.mul_mod, ih, hmod]
          omega
      exact this _
    have hdvd : 2 ∣ 1 + p ^ n.factorization p := by
      have h := Nat.div_add_mod (p ^ n.factorization p) 2
      rw [hpow] at h
      exact ⟨(p ^ n.factorization p) / 2 + 1, by omega⟩
    have hne0 : f p ≠ 0 := by
      intro h0
      rw [Nat.factorization_def _ Nat.prime_two, padicValNat.eq_zero_iff] at h0
      rcases h0 with h | h | h
      · cases h
      · omega
      · exact h hdvd
    omega
  have hcard : (n.primeFactors.erase 2).card ≤ ∑ p ∈ n.primeFactors.erase 2, f p := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hge
  by_cases h2 : 2 ∈ n.primeFactors
  · have hsplit : ∑ p ∈ n.primeFactors, f p =
        f 2 + ∑ p ∈ n.primeFactors.erase 2, f p := by
      rw [← Finset.insert_erase h2, Finset.sum_insert (Finset.notMem_erase 2 n.primeFactors)]
    have hterm : f 2 = 0 := by
      have hd : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2
      have ha : 1 ≤ n.factorization 2 := by
        have hne0 : n.factorization 2 ≠ 0 := by
          intro h0
          rw [Nat.factorization_def n Nat.prime_two, padicValNat.eq_zero_iff] at h0
          rcases h0 with h | h | h
          · cases h
          · omega
          · exact h hd
        omega
      have heven : 2 ∣ 2 ^ n.factorization 2 := Nat.dvd_pow_self 2 (by omega : n.factorization 2 ≠ 0)
      have hmod : (2 ^ n.factorization 2) % 2 = 0 := (Nat.dvd_iff_mod_eq_zero).mp heven
      have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
        intro hd2
        have h := Nat.div_add_mod (2 ^ n.factorization 2) 2
        rw [hmod] at h
        have : (1 + 2 ^ n.factorization 2) % 2 = 1 := by omega
        rw [Nat.dvd_iff_mod_eq_zero] at hd2
        omega
      exact Nat.factorization_eq_zero_of_not_dvd hodd
    have hsumP : ∑ p ∈ n.primeFactors.erase 2, f p = n.factorization 2 + 1 := by
      have : f 2 + ∑ p ∈ n.primeFactors.erase 2, f p = n.factorization 2 + 1 := by
        rw [← hsplit, hsumAll, hR]
      rw [hterm, Nat.zero_add] at this
      exact this
    exact le_trans hcard (le_of_eq hsumP)
  · have hv0 : n.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact h2 (Nat.Prime.mem_primeFactors Nat.prime_two hd (Nat.ne_of_gt hn))
    have herase : n.primeFactors.erase 2 = n.primeFactors := by
      ext q
      simp only [Finset.mem_erase]
      constructor
      · intro h
        exact h.2
      · intro hq
        exact ⟨fun h => h2 (h ▸ hq), hq⟩
    have hsumP : ∑ p ∈ n.primeFactors.erase 2, f p = n.factorization 2 + 1 := by
      rw [herase, hsumAll, hR, hv0]
      omega
    exact le_trans hcard (le_of_eq hsumP)


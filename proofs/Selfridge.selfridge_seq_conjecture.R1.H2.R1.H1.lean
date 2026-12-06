import OMAReductions.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1

/-! Seven prime-power slots supply an upper bound on the number of distinct factors. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1.H1 := by
  rintro ⟨n, hn, ps, es, hpr, hprod⟩
  refine ⟨n, by omega, ?_⟩
  change (2 ^ (2 ^ n) + 1 : ℕ).primeFactors.card ≤ 7
  rw [hprod]
  calc
    _ ≤ (Finset.univ.image ps).card := by
      apply Finset.card_le_card
      intro p hp
      have pp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have pd := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨i, hi, hpi⟩ := Prime.exists_mem_finset_dvd pp.prime pd
      have h := (Nat.dvd_prime (hpr i).1).mp (pp.dvd_of_dvd_pow hpi)
      exact Finset.mem_image.mpr ⟨i, hi, (h.resolve_left pp.ne_one).symm⟩
    _ ≤ 7 := Finset.card_image_le.trans (by simp)

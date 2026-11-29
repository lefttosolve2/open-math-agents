import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R3.H1
-- Credit: @DPS0340

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R3.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hbal : ∀ q ∈ n.primeFactors.erase 2, 1 + q ^ n.factorization q ∣ 2 * n := by
    intro q hq
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) (Finset.mem_of_mem_erase hq)
  have hmem_of_dvd : ∀ {r : ℕ}, r.Prime → r ≠ 2 → r ∣ 2 * n → r ∈ n.primeFactors.erase 2 := by
    intro r hr hr2 hrd
    have hcop : r.Coprime 2 := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
    exact Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hcop.dvd_of_dvd_mul_left hrd, hn0⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hp1; have h := hbal p hp; rwa [hp1, pow_one, add_comm] at h
  · intro p hp hp1 r hr hr2 hrp
    have h := hbal p hp; rw [hp1, pow_one, add_comm] at h
    exact hmem_of_dvd hr hr2 (hrp.trans h)
  · intro q hq r hr hr2 hrq
    exact hmem_of_dvd hr hr2 (hrq.trans (hbal q hq))

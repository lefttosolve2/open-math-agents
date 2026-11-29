import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R2
-- Credit: @pawvazelk-arch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H1 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hv : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have h2dvd : 2 ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := (padicValNat_dvd_iff_le hpos.ne').mpr hv
    simpa using this
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hfac := congrArg (fun t : ℕ => t.factorization 2) hbal
  dsimp only at hfac
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_same,
    Nat.factorization_def n Nat.prime_two] at hfac
  rw [← Finset.add_sum_erase _ (fun p : ℕ => (1 + p ^ n.factorization p).factorization 2) h2mem] at hfac
  have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hf2 : 1 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; exact hv
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd
    omega
  rw [hodd2, zero_add] at hfac
  refine ⟨by omega, fun p hp => ?_⟩
  obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
  have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpmem).odd_of_ne_two hp2
  have h2p : 2 ∣ 1 + p ^ n.factorization p := by
    rw [add_comm, ← even_iff_two_dvd]
    exact (hodd.pow).add_one
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2p

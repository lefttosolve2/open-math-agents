import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3

theorem L1 : ∀ (n : ℕ), 1 ≤ n.factorization 2 → (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n → 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
  intro n ha hprod
  have hs : 2 ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
  have hmem : 2 ∈ n.primeFactors := by
    simpa only [Nat.support_factorization] using hs
  have he := Finset.mul_prod_erase n.primeFactors (fun p : ℕ => 1 + p ^ n.factorization p) hmem
  refine ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), ?_⟩
  rw [Nat.add_comm (2 ^ n.factorization 2) 1]
  exact (he.trans hprod).symm

theorem L2 : ∀ (a : ℕ), 1 ≤ a → Nat.Coprime (2 ^ a + 1) (2 * 2 ^ a) := by
  intro a ha
  have hnd : ¬ 2 ∣ 2 ^ a + 1 := by
    cases a with
    | zero => omega
    | succ b =>
      rw [pow_succ']
      rintro ⟨k, hk⟩
      omega
  have hc : Nat.Coprime 2 (2 ^ a + 1) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr hnd
  have hp := hc.pow_left (a + 1)
  rw [pow_succ'] at hp
  exact hp.symm

theorem L3 : ∀ (n : ℕ), 1 ≤ n.factorization 2 → 2 * n = (2 * 2 ^ n.factorization 2) * (n / 2 ^ n.factorization 2) := by
  intro n ha
  have hn : n ≠ 0 := by
    intro h
    subst n
    simpa using ha
  have hd : 2 ^ n.factorization 2 ∣ n := by
    first
    | exact (Nat.pow_dvd_iff_le_factorization Nat.prime_two hn).2 le_rfl
    | apply Nat.ordProj_dvd
  calc
    2 * n = 2 * (n / 2 ^ n.factorization 2 * 2 ^ n.factorization 2) :=
      congrArg (fun m : ℕ => 2 * m) (Nat.div_mul_cancel hd).symm
    _ = (2 * 2 ^ n.factorization 2) * (n / 2 ^ n.factorization 2) := by ac_rfl

theorem L4 : ∀ (n : ℕ), 1 ≤ n.factorization 2 → (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  intro n ha hprod
  have hd := L1 n ha hprod
  rw [L3 n ha] at hd
  exact (L2 (n.factorization 2) ha).dvd_of_dvd_mul_left hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3.H3 := by
  intro n ha hprod
  exact L4 n ha hprod

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1

private lemma prod_primes_dvd_ordCompl {p : ℕ} {T : Finset ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hT : ∀ q ∈ T, q.Prime ∧ 3 ≤ q ∧ q ∣ 1 + p) :
    (∏ q ∈ T, q) ∣ ordCompl[2] (1 + p) := by
  have hdvd : (∏ q ∈ T, q) ∣ 1 + p := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have ha := hT a (Finset.mem_insert_self a s)
      have hs := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
      have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq =>
          (Nat.coprime_primes ha.1 (hT q (Finset.mem_insert_of_mem hq)).1).mpr (fun h => has (h ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd ha.2.2 hs
  have hodd : ¬ 2 ∣ ∏ q ∈ T, q := by
    intro h2
    obtain ⟨q, hq, h2q⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hT q hq).1).mp h2q
    have := (hT q hq).2.1
    omega
  exact Nat.dvd_ordCompl_of_dvd_not_dvd hdvd hodd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H3 := by
  intro r M hr hr3 hM
  have hT : ∀ q ∈ M, q.Prime ∧ 3 ≤ q ∧ q ∣ 1 + r := fun q hq =>
    ⟨(hM q hq).1, by have := (hM q hq).2.1; omega, (hM q hq).2.2⟩
  have hdvd := prod_primes_dvd_ordCompl hr hr3 hT
  have hleP : ∏ q ∈ M, q ≤ ordCompl[2] (1 + r) := Nat.le_of_dvd (Nat.ordCompl_pos 2 (by omega)) hdvd
  have h7pow : 7 ^ M.card ≤ ∏ q ∈ M, q := by
    calc 7 ^ M.card = ∏ _q ∈ M, 7 := by simp
      _ ≤ ∏ q ∈ M, q := Finset.prod_le_prod' fun q hq => (hM q hq).2.1
  have h2r : 2 ∣ 1 + r := by
    obtain ⟨k, hk⟩ := hr.odd_of_ne_two (by omega); exact ⟨k + 1, by omega⟩
  have hv1 : 1 ≤ (1 + r).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h2r)
  have h2pow : 2 ≤ 2 ^ ((1 + r).factorization 2) :=
    (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) hv1
  have h1r : 1 + r = 2 ^ ((1 + r).factorization 2) * ordCompl[2] (1 + r) :=
    (Nat.ordProj_mul_ordCompl_eq_self (1 + r) 2).symm
  refine ⟨le_trans h7pow hleP, by nlinarith, fun q hq => ?_⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two (hM q hq).1).mpr (by have := (hM q hq).2.1; omega)
  have h2q : 2 * q ≤ 1 + r := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2r (hM q hq).2.2)
  exact ⟨by omega, h2q⟩

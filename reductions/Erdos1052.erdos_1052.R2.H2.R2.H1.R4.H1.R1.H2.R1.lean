import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4_H1_R1_H2_R1

/-- A prime spent on the seed cannot also occur in a shifted support factor. -/
def H1 : Prop :=
  ∀ (c d : ℕ) (S : Finset ℕ), (∀ q ∈ S, q.Prime) →
    d * (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c * ∏ q ∈ S, q →
    ∀ p : ℕ, p.Prime → 3 ≤ p → ¬p ∣ c → p ∣ d → ∀ q ∈ S, ¬p ∣ 1+q

/-- Among any two sufficiently large support primes, one occurs in a shifted
support factor. The threshold depends only on the fixed odd core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ p ∈ S, ∀ r ∈ S, p ≠ r → B < p → B < r →
        ∃ q ∈ S, p ∣ 1+q ∨ r ∣ 1+q

lemma seed_exclusion : H1 := by
  intro c d S hS budget p hp hp3 hpc hpd q hq hd
  have hodd : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hpart := Nat.dvd_ordCompl_of_dvd_not_dvd hd hodd
  have hprod := hpart.trans (Finset.dvd_prod_of_mem (fun t : ℕ => ordCompl[2] (1+t)) hq)
  have hsq : p^2 ∣ c * ∏ t ∈ S, t := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hpd hprod).trans budget
  have square : Squarefree (∏ t ∈ S, t) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun s hs t ht hne => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hS s hs) (hS t ht)).mpr hne))
      (fun t ht => (hS t ht).squarefree)
  exact (Nat.squarefree_iff_prime_squarefree.mp square p hp)
    (by simpa only [pow_two] using
          ((hp.coprime_iff_not_dvd.mpr hpc).pow_left 2).dvd_of_dvd_mul_left hsq)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4_H1_R1.H2 := by
  intro exclude cover c hc hpow
  obtain ⟨B, hB⟩ := cover c hc hpow
  refine ⟨B, ?_⟩
  intro a S b u ha hs hsub hprime heq budget p hp r hr hne hpd hrd
  by_contra! hlarge
  obtain ⟨q, hq, hit⟩ := hB a S ha hs hsub hprime heq p hp r hr hne
    (lt_of_lt_of_le hlarge (min_le_left _ _)) (lt_of_lt_of_le hlarge (min_le_right _ _))
  have miss (t : ℕ) (ht : t ∈ S) (hd : t ∣ 2^a+1) : ¬t ∣ 1+q :=
    exclude c _ S (fun z hz => (hprime z hz).1) budget t (hprime t ht).1
      (Finset.mem_Icc.mp (hsub ht)).1
      (fun h => (hprime t ht).2 (dvd_mul_of_dvd_right h _)) hd q hq
  exact hit.elim (miss p hp hpd) (miss r hr hrd)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4_H1_R1_H2_R1

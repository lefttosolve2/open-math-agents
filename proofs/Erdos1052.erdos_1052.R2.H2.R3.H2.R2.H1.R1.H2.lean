import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1
/-! Odd-demand divisibility and prime-source trichotomy for simple odd primes in S. -/

private lemma u_eq_seed_mul_c {c a : ℕ} (hc : Odd c) (ha5 : 5 ≤ a) :
    ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2a0 : 2 ^ a ≠ 0 := by positivity
  have h2ndvd_c : ¬ 2 ∣ c := by
    intro h2c
    obtain ⟨k, hk⟩ := hc
    omega
  have h2notc : 2 ∉ c.primeFactors := fun h => h2ndvd_c (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_pow 2 (by omega),
      Nat.Prime.primeFactors Nat.prime_two, Finset.singleton_union]
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2ndvd_c, add_zero]
  rw [hpf, Finset.prod_insert h2notc, hfac2, add_comm 1 (2 ^ a)]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : p ≠ 2 := fun h => h2notc (h ▸ hp)
  have hfacp : (2 ^ a * c).factorization p = c.factorization p := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2, zero_add]
  rw [hfacp]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1.H2 := by
  intro c a hc ha5 S
  dsimp only
  intro hpS hbal
  have hu := u_eq_seed_mul_c hc ha5
  constructor
  · have hdvd1 : (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ ∏ q ∈ S, (1 + q) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1 + q) 2
    have hdvd2 : (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
      have hrhs : (2 * (2 ^ a * c)) * ∏ q ∈ S, q = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
        rw [pow_succ']; ring
      rw [← hrhs, ← hbal]
      exact hdvd1.trans (dvd_mul_left _ _)
    have hcop : Nat.Coprime (∏ q ∈ S, ordCompl[2] (1 + q)) (2 ^ (a + 1)) := by
      refine Nat.Coprime.pow_right _ (Nat.Coprime.prod_left fun q _ => ?_)
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by positivity))).symm
    exact hcop.dvd_of_dvd_mul_left hdvd2
  · intro r hr
    obtain ⟨hr_pr, hr_nb⟩ := hpS r hr
    have hr_dvd_rhs : r ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p :=
      (Finset.dvd_prod_of_mem (fun p => p) hr).trans (dvd_mul_left _ _)
    rw [← hbal] at hr_dvd_rhs
    rcases hr_pr.dvd_mul.mp hr_dvd_rhs with hr_u | hr_prod
    · rw [hu] at hr_u
      rcases hr_pr.dvd_mul.mp hr_u with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · obtain ⟨p, hp_mem, hr_dvd_p⟩ := hr_pr.prime.exists_mem_finset_dvd hr_prod
      refine Or.inr (Or.inr ⟨p, hp_mem, ?_, hr_dvd_p⟩)
      obtain ⟨hp_pr, hp_nb⟩ := hpS p hp_mem
      have h2b : 2 ∣ 2 ^ a * c := (dvd_pow_self 2 (by omega)).trans (dvd_mul_right _ _)
      have hr2 : r ≠ 2 := fun h => hr_nb (h ▸ h2b)
      have hp2 : p ≠ 2 := fun h => hp_nb (h ▸ h2b)
      have hne : r ≠ p := by
        rintro rfl
        have h1 : r ∣ 1 := (Nat.dvd_add_left dvd_rfl).mp hr_dvd_p
        exact hr_pr.not_dvd_one h1
      have hle : r ≤ 1 + p := Nat.le_of_dvd (by positivity) hr_dvd_p
      have hne_succ : r ≠ p + 1 := by
        intro heq
        obtain ⟨k, hk⟩ := hp_pr.odd_of_ne_two hp2
        obtain ⟨m, hm⟩ := hr_pr.odd_of_ne_two hr2
        omega
      omega

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R1
-- Credit: @defvs
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ∣ padicValNat 2 n →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     let P := (n.primeFactors.erase 2) \ S     4 ≤ padicValNat 2 n ∧     (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =       2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) ∧     S.card + P.card ≤ padicValNat 2 n + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro n hn h4 S hS
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpow := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  have hfa : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha0 : padicValNat 2 n ≠ 0 := by
    intro ha
    have h2 : 2 ∉ n.primeFactors := by
      intro h
      have := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors h)
      omega
    have hfe : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
      apply Finset.filter_true_of_mem
      intro p hp hp2
      exact h2 (hp2 ▸ hp)
    have hc : n.primeFactors.card ≤ 1 := by
      have := hcard
      rw [hfe] at this
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h
    · rw [Finset.card_eq_zero.mp h, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
      rw [hp, Finset.prod_singleton] at hprod hpow
      have h1 : n = 1 := by omega
      subst h1
      have hm : p ∈ Nat.primeFactors 1 := by rw [hp]; exact Finset.mem_singleton_self p
      simp at hm
  have ha4 : 4 ≤ padicValNat 2 n := by omega
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by rw [hfa]; omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro q hq
    obtain ⟨hqp, hq2, hqd⟩ := (hS q).mp hq
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr
      ⟨hqp, (dvd_pow_self q two_ne_zero).trans hqd, hn0⟩⟩
  have hsub : n.primeFactors.erase 2 ⊆ n.primeFactors.filter (fun p => p ≠ 2) := by
    intro p hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp⟩
  intro P
  have hunion : S ∪ P = n.primeFactors.erase 2 := Finset.union_sdiff_of_subset hSsub
  have hdisj : Disjoint S P := Finset.disjoint_sdiff
  have key : ∀ f : ℕ → ℕ, n.primeFactors.prod f = f 2 * (S.prod f * P.prod f) := by
    intro f
    rw [← Finset.mul_prod_erase n.primeFactors f h2mem, ← hunion, Finset.prod_union hdisj]
  have hP1 : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    have hp' : p ∈ n.primeFactors.erase 2 \ S := hp
    obtain ⟨hpe, hpS⟩ := Finset.mem_sdiff.mp hp'
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpe
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
    have h1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn0).mp hpd
    have h2 : ¬ 2 ≤ n.factorization p := by
      intro h
      exact hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have e1 : (1 + 2 ^ n.factorization 2) * ((∏ q ∈ S, (1 + q ^ n.factorization q)) *
      ∏ p ∈ P, (1 + p ^ n.factorization p)) = 2 * n :=
    (key (fun p => 1 + p ^ n.factorization p)).symm.trans hprod
  have e2 : 2 ^ n.factorization 2 * ((∏ q ∈ S, q ^ n.factorization q) *
      ∏ p ∈ P, p ^ n.factorization p) = n :=
    (key (fun p => p ^ n.factorization p)).symm.trans hpow
  have hPa : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (1 + p) :=
    Finset.prod_congr rfl (fun p hp => by rw [hP1 p hp, pow_one])
  have hPb : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
    Finset.prod_congr rfl (fun p hp => by rw [hP1 p hp, pow_one])
  rw [hPa, hfa] at e1
  rw [hPb, hfa] at e2
  refine ⟨ha4, ?_, ?_⟩
  · calc _ = (1 + 2 ^ padicValNat 2 n) * ((∏ q ∈ S, (1 + q ^ n.factorization q)) *
          ∏ p ∈ P, (1 + p)) := by ring
      _ = 2 * n := e1
      _ = 2 * (2 ^ padicValNat 2 n * ((∏ q ∈ S, q ^ n.factorization q) * ∏ p ∈ P, p)) := by
          rw [e2]
      _ = _ := by ring
  · have hc1 := Finset.card_union_add_card_inter S P
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, hunion] at hc1
    have hc2 := Finset.card_le_card hsub
    omega

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2

/-! A maximal family of pairwise coprime odd halves supplies a prime cover. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2_H2_R1

-- Bound the size of a packing of mutually coprime odd halves.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ P : Finset ℕ, (∀ q ∈ P, q ∈ n.primeFactors ∧ q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      Even (n.factorization q) ∧ q ^ (n.factorization q / 2) % 5 ∈ ({0, 1, 4} : Finset ℕ)) →
      (∀ q ∈ P, ∀ t ∈ P, q ≠ t →
        Nat.Coprime ((1 + q ^ n.factorization q) / 2) ((1 + t ^ n.factorization t) / 2)) →
      P.card ≤ A

-- Bound the number of distinct prime factors of an individual eligible odd half.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q → Even (n.factorization q) →
    q ^ (n.factorization q / 2) % 5 ∈ ({0, 1, 4} : Finset ℕ) →
    ((1 + q ^ n.factorization q) / 2).primeFactors.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn hs => ?_⟩
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧
    Even (n.factorization q) ∧ q ^ (n.factorization q / 2) % 5 ∈ ({0, 1, 4} : Finset ℕ))
  let d := fun q : ℕ => (1 + q ^ n.factorization q) / 2
  let packed (P : Finset ℕ) : Prop := ∀ q ∈ P, ∀ t ∈ P, q ≠ t → Nat.Coprime (d q) (d t)
  let F := S.powerset.filter packed
  have h0 : ∅ ∈ F := by simp [F, packed]
  obtain ⟨P, hP, hmax⟩ := F.exists_max_image Finset.card ⟨_, h0⟩
  obtain ⟨hsub, hpair⟩ := Finset.mem_filter.mp hP
  have hPS : P ⊆ S := Finset.mem_powerset.mp hsub
  have hcard := hA n hn hs P (fun q hq => Finset.mem_filter.mp (hPS hq)) hpair
  let U := P.biUnion (fun q => (d q).primeFactors)
  refine ⟨U ∩ n.primeFactors.erase 2, Finset.inter_subset_right, ?_, ?_⟩
  · calc
      _ ≤ U.card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ ∑ q ∈ P, (d q).primeFactors.card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ P, B := Finset.sum_le_sum fun q hq => by
        obtain ⟨hp, hne, he, hev, hm⟩ := Finset.mem_filter.mp (hPS hq)
        exact hB n q hn hs hp hne he hev hm
      _ = P.card * B := by simp
      _ ≤ A * B := Nat.mul_le_mul_right B hcard
  · intro q hp hne he hev hm
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hp, hne, he, hev, hm⟩
    have hleast := OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1.least_factor_of_half hn hp hne he hev
    have hodd (t) (ht : t ∈ S) : Odd (d t) := by
      obtain ⟨htp, htne, _, ⟨k, hk⟩, _⟩ := Finset.mem_filter.mp ht
      obtain ⟨a, ha⟩ := ((Nat.prime_of_mem_primeFactors htp).odd_of_ne_two htne).pow (n := k)
      refine ⟨a*a+a, ?_⟩
      dsimp [d]
      rw [hk, pow_add, ha]
      ring_nf <;> omega
    have hpos (t) (ht : t ∈ S) : d t ≠ 0 := by
      obtain ⟨a, ha⟩ := hodd t ht
      omega
    have hdvd : d q ∣ 1 + q ^ n.factorization q := by
      have hoddq := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hne
      obtain ⟨a, ha⟩ := hoddq.pow (n := n.factorization q)
      exact Nat.div_dvd_of_dvd (by rw [ha]; omega)
    by_cases hqP : q ∈ P
    · refine ⟨(d q).minFac, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨q, hqP, ?_⟩,
        hleast.1⟩, hleast.2⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hleast.1),
        Nat.minFac_dvd _, hpos q hqS⟩
    have hex : ∃ t ∈ P, ¬ Nat.Coprime (d q) (d t) := by
      by_contra! hall
      have hi : insert q P ∈ F := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hqS hPS), ?_⟩
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxq | hxP
        · rcases Finset.mem_insert.mp hy with hyq | hyP
          · exact False.elim (hxy (hxq.trans hyq.symm))
          · rw [hxq]
            exact hall _ hyP
        · rcases Finset.mem_insert.mp hy with hyq | hyP
          · rw [hyq]
            exact (hall _ hxP).symm
          · exact hpair _ hxP _ hyP hxy
      have := hmax _ hi
      simp [Finset.card_insert_of_notMem hqP] at this
    obtain ⟨t, ht, hbad⟩ := hex
    let g := Nat.gcd (d q) (d t)
    have hr := Nat.minFac_prime (show g ≠ 1 from hbad)
    have hrq := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
    have hrt := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
    have hshift := hrq.trans hdvd
    have htwo : g.minFac ≠ 2 := by
      intro h
      rw [h] at hrq
      obtain ⟨a, ha⟩ := hodd q hqS
      omega
    have hprod : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp
    have hrn := (hr.dvd_mul.mp (hshift.trans hprod)).resolve_left
      (fun h => htwo ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
    exact ⟨_, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, ht,
      Nat.mem_primeFactors.mpr ⟨hr, hrt, hpos t (hPS ht)⟩⟩,
      Finset.mem_erase.mpr ⟨htwo, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩⟩⟩, hshift⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2_H2_R1

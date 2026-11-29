import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1

/-! Odd-part seed divisibility and repeated-prime cross-divisibility from split unitary balance. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro n hn ha4 S hS
  dsimp only
  intro hbal
  have hpos : 0 < n := hn.2
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2a_dvd : 2 ^ padicValNat 2 n ∣ n := by rw [← ha]; exact Nat.ordProj_dvd n 2
  have h2mem : 2 ∈ n.primeFactors := by
    have h2n : 2 ∣ n := (dvd_pow_self 2 (by omega)).trans h2a_dvd
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩
  set P := (n.primeFactors.erase 2) \ S
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpr, hp2, hp2n⟩ := (hS p).mp hp
    have hpn : p ∣ n := (dvd_pow_self p (by decide)).trans hp2n
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpr, hpn, hpos.ne'⟩⟩
  have hdisj : Disjoint S P := disjoint_sdiff_self_right
  have hunion : S ∪ P = n.primeFactors.erase 2 := Finset.union_sdiff_of_subset hSsub
  have hPfac1 : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    have hmem := Finset.mem_sdiff.mp hp
    have her := Finset.mem_erase.mp hmem.1
    have hpr := Nat.prime_of_mem_primeFactors her.2
    have hpn := Nat.dvd_of_mem_primeFactors her.2
    have hpos_f := hpr.factorization_pos_of_dvd hpos.ne' hpn
    have hlt2 : n.factorization p < 2 := by
      by_contra hge
      have hp2n : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
      exact hmem.2 ((hS p).mpr ⟨hpr, her.1, hp2n⟩)
    omega
  have hodd_prod : (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ padicValNat 2 n := by
    have hPeq : ∏ p ∈ P, p = ∏ p ∈ P, p ^ n.factorization p :=
      Finset.prod_congr rfl fun p hp => by rw [hPfac1 p hp, pow_one]
    have hmul_eq : 2 ^ padicValNat 2 n * ((∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p)) = n := by
      rw [hPeq, ← Finset.prod_union hdisj, hunion, ← ha]
      rw [Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem]
      exact (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
    have hcancel : 2 ^ padicValNat 2 n * ((∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p)) =
        2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := by
      rw [hmul_eq, Nat.mul_div_cancel' h2a_dvd]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hcancel
  constructor
  · have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      rw [← hodd_prod, ← mul_assoc, ← hbal, add_comm (2 ^ padicValNat 2 n) 1, mul_assoc]
      exact dvd_mul_right _ _
    have hodd : Odd (2 ^ padicValNat 2 n + 1) := by
      obtain ⟨k, hk⟩ := (Nat.even_pow' (by omega : padicValNat 2 n ≠ 0)).mpr even_two
      exact ⟨k, by omega⟩
    have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
      Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
    exact hcop.dvd_of_dvd_mul_left hdvd
  · intro q hq
    have hq_dvd_rhs : q ^ n.factorization q ∣
        2 ^ (padicValNat 2 n + 1) * (∏ r ∈ S, r ^ n.factorization r) * (∏ p ∈ P, p) := by
      have h1 : q ^ n.factorization q ∣ ∏ r ∈ S, r ^ n.factorization r :=
        Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq
      exact (h1.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
    rw [← hbal] at hq_dvd_rhs
    have hsplit : (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) =
        (1 + q ^ n.factorization q) *
          ((1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) *
            (∏ p ∈ P, (1 + p))) := by
      rw [← Finset.mul_prod_erase S (fun r => 1 + r ^ n.factorization r) hq]
      ring
    rw [hsplit] at hq_dvd_rhs
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      rw [add_comm]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hcop.dvd_of_dvd_mul_left hq_dvd_rhs

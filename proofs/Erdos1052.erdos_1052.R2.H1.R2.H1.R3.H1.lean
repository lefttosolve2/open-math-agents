import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R3
-- Credit: @Fd44fdg

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3.H1 := by
  intro n hn
  dsimp only
  intro hS4
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set c := ∏ q ∈ R, q ^ n.factorization q
  set b := 2 ^ n.factorization 2 * c
  set u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
  have hS_sub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hS_prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (hS_sub hp), (Finset.mem_filter.mp hp).2.1⟩
  have hRpr : ∀ q ∈ R, q.Prime ∧ 3 ≤ q ∧ 2 ≤ n.factorization q := by
    intro q hq
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_ne2 : q ≠ 2 := (Finset.mem_filter.mp hq).2.1
    have hq_ne1 : n.factorization q ≠ 1 := (Finset.mem_filter.mp hq).2.2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_two : 2 ≤ q := hq_prime.two_le
    have hq_pos : 1 ≤ n.factorization q :=
      hq_prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq_mem)
    exact ⟨hq_prime, by omega, by omega⟩
  have hodd_c : Odd c := (decompose hn).1
  have h2_pow_dvd : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨hp_prime, hp_ne2⟩ := hS_prime p hp
    obtain ⟨k, hk⟩ := (hp_prime.odd_of_ne_two hp_ne2).pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hS_dvd_all : (∏ p ∈ S, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hS_sub
  have h4_dvd : 2 ^ 2 ∣ 2 * n :=
    dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ S.card)) (dvd_trans h2_pow_dvd hS_dvd_all)
  have h2_dvd_n : 2 ∣ n := by
    obtain ⟨k, hk⟩ := h4_dvd
    exact ⟨k, by omega⟩
  have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd_n, hn0⟩
  have hR_eq : R = (n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1) := by
    ext p
    simp [R, and_assoc, and_left_comm, and_comm]
  have hS_eq : S = (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p ≠ 1) := by
    ext p
    simp [S, and_assoc, and_left_comm, and_comm]
  have hn_eq : n = b * ∏ p ∈ S, p := by
    have hself := prod_primeFactors_pow_self hn0
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2_mem] at hself
    have hsplit :
        ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
          (∏ q ∈ R, q ^ n.factorization q) * ∏ p ∈ S, p ^ n.factorization p := by
      rw [hR_eq, hS_eq, Finset.prod_filter_mul_prod_filter_not]
    have hS_pow : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hsplit, hS_pow, ← mul_assoc] at hself
    exact hself.symm
  have hbal : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) := by
    rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2_mem] at hsum
    have hsplit :
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
          (∏ q ∈ R, (1 + q ^ n.factorization q)) * ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      rw [hR_eq, hS_eq, Finset.prod_filter_mul_prod_filter_not]
    have hS_pow : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (1 + p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hsplit, hS_pow, ← mul_assoc] at hsum
    calc
      u * (∏ p ∈ S, (1 + p)) = 2 * n := hsum
      _ = 2 * (b * ∏ p ∈ S, p) := congrArg (2 * ·) hn_eq
      _ = (2 * b) * ∏ p ∈ S, p := by ring
  have hu_pos : 0 < u :=
    Nat.mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)
  have hS_icc : S ⊆ Finset.Icc 3 u := support_bound hu_pos hS_prime hbal
  have huniq : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      u * (∏ p ∈ T, (1 + p)) = (2 * b) * (∏ p ∈ T, p) → T = S := by
    intro T hT_prime hT_bal
    exact (unique_squarefree_completion hu_pos.ne' hS_prime hT_prime hbal hT_bal).symm
  exact ⟨hodd_c, hRpr, hbal, hS_icc, huniq⟩

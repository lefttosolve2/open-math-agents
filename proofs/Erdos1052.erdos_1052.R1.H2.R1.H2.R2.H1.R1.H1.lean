import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1

/-! Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R1.H1.
The split unitary balance follows from `kernel_balance` with `N = S`; evenness of `n` gives
`4 ≤ a` from `4 ∣ a`; the count comes from `card_odd_primeFactors_le`. -/

namespace OMA.P_Erdos1052_R1_H2_R1_H2_R2_H1_R1_H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul prod_primeFactors_pow_self kernel_balance)

/-- A unitary perfect number is even (same argument as in a sibling reduction). -/
theorem two_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
    rw [add_comm]
    exact even_iff_two_dvd.mp (hpo.pow (n := n.factorization p)).add_one
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  have hself := prod_primeFactors_pow_self hn0
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

end OMA.P_Erdos1052_R1_H2_R1_H2_R2_H1_R1_H1

open OMA.P_Erdos1052_R1_H2_R1_H2_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro n hn h4 S hS P
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 := two_dvd hn
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hapos : 0 < padicValNat 2 n := by
    rw [← hfac]
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2
  -- odd primes outside S are simple
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have h1 : 1 ≤ n.factorization r :=
      hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    exact hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro q hq
    obtain ⟨hqp, hq2, hqd⟩ := (hS q).mp hq
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr
      ⟨hqp, (dvd_pow_self q two_ne_zero).trans hqd, hn0⟩⟩
  have eS : (n.primeFactors.erase 2).filter (fun r => r ∈ S) = S := by
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hSsub h, h⟩⟩
  have eP : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) = P := by
    ext q
    simp [P, Finset.mem_sdiff]
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance (N := S) hn h2 hs
  rw [eS, eP, hfac] at E
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := h4
    rcases k with _ | k
    · omega
    · omega
  · have e1 : ∏ p ∈ P, (1 + p) = ∏ p ∈ P, (p + 1) := Finset.prod_congr rfl fun p _ => add_comm 1 p
    rw [e1, add_comm 1]
    exact E
  · have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
    have hunion : S ∪ P = n.primeFactors.erase 2 := Finset.union_sdiff_of_subset hSsub
    have hdisj : Disjoint S P := Finset.disjoint_sdiff
    have herase : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
      ext p; simp [and_comm]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, herase]
    exact hcard

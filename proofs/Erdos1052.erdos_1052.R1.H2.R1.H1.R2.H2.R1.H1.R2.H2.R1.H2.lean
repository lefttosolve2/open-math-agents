import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1.H2 := by
  intro n q hn ha S hS hq hq2 hqS hnsg
  have hpad : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha1 : 1 ≤ n.factorization 2 := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha1, hn0⟩
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  set a := n.factorization 2
  set E := n.primeFactors.erase 2
  have hbal : (1 + 2 ^ a) * ∏ p ∈ E, (1 + p ^ n.factorization p) =
      2 ^ (a + 1) * ∏ p ∈ E, p ^ n.factorization p := by
    have hL : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        (1 + 2 ^ a) * ∏ p ∈ E, (1 + p ^ n.factorization p) :=
      (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem).symm
    have hR : n = 2 ^ a * ∏ p ∈ E, p ^ n.factorization p :=
      hself.symm.trans (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).symm
    calc (1 + 2 ^ a) * ∏ p ∈ E, (1 + p ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := hL.symm
      _ = 2 * n := hprod
      _ = 2 * (2 ^ a * ∏ p ∈ E, p ^ n.factorization p) := congrArg (2 * ·) hR
      _ = 2 ^ (a + 1) * ∏ p ∈ E, p ^ n.factorization p := by rw [pow_succ]; ring
  have hE_odd : ∀ p ∈ E, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), (Finset.mem_erase.mp hp).1⟩
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hq1 : n.factorization q = 1 := by
    have h1 : 1 ≤ n.factorization q := (hqp.dvd_iff_one_le_factorization hn0).mp hqd
    have hlt2 : n.factorization q < 2 := by
      by_contra hge; push Not at hge
      exact hqS ((hS q).mpr ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have htri : q = 3 ∨ 4 ∣ q + 1 ∨ (q % 4 = 1 ∧ ∃ r : ℕ, r.Prime ∧ r ∣ (q + 1) / 2 ∧ r < (q + 1) / 2) := by
    by_cases hq3 : q = 3
    · exact Or.inl hq3
    · have hqodd : q % 2 = 1 := (hqp.eq_two_or_odd).resolve_left hq2
      by_cases hq4 : q % 4 = 3
      · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero (by omega)))
      · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
        have hqge5 : 5 ≤ q := by
          have := hqp.two_le; omega
        set m := (q + 1) / 2
        have hm3 : 3 ≤ m := by omega
        have hminp : m.minFac.Prime := Nat.minFac_prime (by omega)
        have hmind : m.minFac ∣ m := Nat.minFac_dvd m
        have hminle : m.minFac ≤ m := Nat.le_of_dvd (by omega) hmind
        have hminne : m.minFac ≠ m := fun heq => hnsg (heq ▸ hminp)
        exact ⟨m.minFac, hminp, hmind, by omega⟩
  have hqE : q ∈ E := Finset.mem_erase.mpr ⟨hq2, hq⟩
  have hqshift : q ∣ (1 + 2 ^ a) * ∏ r ∈ E.erase q, (1 + r ^ n.factorization r) := by
    have hLHS : q ^ n.factorization q ∣
        (1 + q ^ n.factorization q) * ((1 + 2 ^ a) * ∏ r ∈ E.erase q, (1 + r ^ n.factorization r)) := by
      have heq : (1 + q ^ n.factorization q) * ((1 + 2 ^ a) * ∏ r ∈ E.erase q, (1 + r ^ n.factorization r)) =
          (1 + 2 ^ a) * ∏ r ∈ E, (1 + r ^ n.factorization r) := by
        rw [← Finset.mul_prod_erase E (fun r => 1 + r ^ n.factorization r) hqE]; ring
      rw [heq, hbal]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hqE) _
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      simpa [add_comm] using (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q ^ n.factorization q)))
    have hd := hcop.dvd_of_dvd_mul_left hLHS
    simpa [hq1] using hd
  exact ⟨hq1, htri, hqshift⟩

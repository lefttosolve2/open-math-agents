import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R1_H2_R1_H2_R2.H2 := by
  intro n hn ha hnsq S hS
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
  have hdiv_eq : n / 2 ^ padicValNat 2 n = ∏ p ∈ E, p ^ n.factorization p := by
    have hR : n = 2 ^ a * ∏ p ∈ E, p ^ n.factorization p :=
      hself.symm.trans (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).symm
    calc n / 2 ^ padicValNat 2 n
        = (2 ^ a * ∏ p ∈ E, p ^ n.factorization p) / 2 ^ a := by rw [← hpad]; exact congrArg (· / 2 ^ a) hR
      _ = ∏ p ∈ E, p ^ n.factorization p := Nat.mul_div_right _ (by positivity)
  have hSne : S.Nonempty := by
    set m := n / 2 ^ padicValNat 2 n
    have hm_ne : m ≠ 0 := by
      rw [hdiv_eq]
      exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hE_odd p hp).1.ne_zero
    have h2nm : ¬ 2 ∣ m := by
      rw [hdiv_eq]
      intro hd
      obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hd
      have h2p' := Nat.prime_two.dvd_of_dvd_pow h2p
      exact (hE_odd p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hE_odd p hp).1).mp h2p').symm
    rw [Squarefree] at hnsq
    push Not at hnsq
    obtain ⟨x, hx2, hxnu⟩ := hnsq
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx2; exact hm_ne hx2
    have hx1 : x ≠ 1 := fun h => hxnu (h ▸ isUnit_one)
    set p := x.minFac
    have hpp : p.Prime := Nat.minFac_prime (by omega)
    have hpx : p ∣ x := Nat.minFac_dvd x
    have hp2m : p ^ 2 ∣ m := by
      rw [pow_two]; exact (Nat.mul_dvd_mul hpx hpx).trans hx2
    have hp2 : p ≠ 2 := fun h => h2nm ((dvd_pow_self 2 (by decide)).trans (h ▸ hp2m))
    have hmn : m ∣ n := by
      have h2an : 2 ^ padicValNat 2 n ∣ n := by
        rw [← hpad]; exact Nat.ordProj_dvd n 2
      exact Nat.div_dvd_of_dvd h2an
    exact ⟨p, (hS p).mpr ⟨hpp, hp2, hp2m.trans hmn⟩⟩
  have h2c : 2 ≤ E.card := by
    obtain ⟨p0, hp0S⟩ := hSne
    obtain ⟨hp0, hp02, hp02n⟩ := (hS p0).mp hp0S
    have hp0e : 2 ≤ n.factorization p0 := (hp0.pow_dvd_iff_le_factorization hn0).mp hp02n
    have hp0E : p0 ∈ E := Finset.mem_erase.mpr ⟨hp02, Nat.mem_primeFactors.mpr
      ⟨hp0, (dvd_pow_self p0 (by decide)).trans hp02n, hn0⟩⟩
    by_contra hlt; push Not at hlt
    have hcard1 : E.card = 1 := by have := Finset.card_pos.mpr ⟨p0, hp0E⟩; omega
    obtain ⟨q, hEq⟩ := Finset.card_eq_one.mp hcard1
    have hqp : q = p0 := (Finset.mem_singleton.mp (hEq ▸ hp0E)).symm
    subst hqp
    rw [hEq, Finset.prod_singleton, Finset.prod_singleton] at hbal
    have h2ge : 2 ≤ 2 ^ a := (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by norm_num) ha1)
    have hq3 : 3 ≤ q := by have := hp0.two_le; omega
    have hqge : 9 ≤ q ^ n.factorization q := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
        _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right (by omega) hp0e
    have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    rw [h2a1] at hbal
    nlinarith
  exact ⟨hSne, h2c, hdiv_eq⟩

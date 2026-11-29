import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1

/- Unitary perfect numbers are even. Split the unitary balance `∏ (1 + p^e) = 2n` over `2`, the
repeated odd primes and the simple odd primes; each odd prime contributes a factor of `2`. -/

namespace OMA.UPSplit

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

lemma one_le_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hbal := prod_eq_two_mul hn
  have hfac_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  by_contra h0
  have hf2 : n.factorization 2 = 0 := by omega
  have h2_not_dvd : ¬ 2 ∣ n := by
    intro hd
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    omega
  have h2_not_pf : 2 ∉ n.primeFactors := fun h => h2_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hne : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
  have hdvd : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp_ne2 : p ≠ 2 := fun h2 => h2_not_pf (h2 ▸ hp)
    have hodd : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp_ne2).pow
    exact even_iff_two_dvd.mp (odd_one.add_odd hodd)
  rw [hbal] at hdvd
  have hv_rhs : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2, add_zero]
  have hv_le := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hdvd
  have hcard_eq1 : n.primeFactors.card = 1 := by omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
  have hn_eq := prod_primeFactors_pow_self hpos.ne'
  rw [hq_eq, Finset.prod_singleton] at hbal
  rw [hq_eq, Finset.prod_singleton] at hn_eq
  omega

lemma split_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n)
    (S P : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hP : ∀ p, p ∈ P ↔ p ∈ n.primeFactors.erase 2 ∧ p ∉ S) :
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =
        2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) ∧
      S.card + P.card ≤ padicValNat 2 n + 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2a : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have hA : (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hmem
  rw [h2a, prod_eq_two_mul hn] at hA
  have hB : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
      = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) hmem
  rw [h2a, prod_primeFactors_pow_self hn0] at hB
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpp, hp2, hpd⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr
      ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, (dvd_pow_self p two_ne_zero).trans hpd, hn0⟩⟩
  have hPeq : P = n.primeFactors.erase 2 \ S := by
    ext p
    rw [hP, Finset.mem_sdiff]
  have hPexp : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpe, hpS⟩ := (hP p).mp hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpe
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have h1 : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpf)
    have h2 : ¬ 2 ≤ n.factorization p := fun h =>
      hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have hsplit : ∀ f : ℕ → ℕ,
      (∏ p ∈ P, f p) * (∏ p ∈ S, f p) = ∏ p ∈ n.primeFactors.erase 2, f p := by
    intro f
    rw [hPeq]
    exact Finset.prod_sdiff hSsub
  have hP1 : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (1 + p) :=
    Finset.prod_congr rfl fun p hp => by rw [hPexp p hp, pow_one]
  have hP2 : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
    Finset.prod_congr rfl fun p hp => by rw [hPexp p hp, pow_one]
  have e1 : (∏ p ∈ P, (1 + p)) * (∏ q ∈ S, (1 + q ^ n.factorization q))
      = ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← hP1]
    exact hsplit (fun p => 1 + p ^ n.factorization p)
  have e2 : (∏ p ∈ P, p) * (∏ q ∈ S, q ^ n.factorization q)
      = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    rw [← hP2]
    exact hsplit (fun p => p ^ n.factorization p)
  refine ⟨?_, ?_⟩
  · calc (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p))
        = (1 + 2 ^ padicValNat 2 n) *
            ((∏ p ∈ P, (1 + p)) * (∏ q ∈ S, (1 + q ^ n.factorization q))) := by ring
      _ = 2 * n := by rw [e1]; exact hA
      _ = 2 * (2 ^ padicValNat 2 n * ((∏ p ∈ P, p) * (∏ q ∈ S, q ^ n.factorization q))) := by
            rw [e2, hB]
      _ = 2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) := by
            ring
  · have hcard : S.card + P.card = (n.primeFactors.erase 2).card := by
      rw [hPeq, add_comm]
      exact Finset.card_sdiff_add_card_eq_card hSsub
    have hdvd : 2 ^ (n.primeFactors.erase 2).card
        ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
      have hodd : Odd (p ^ n.factorization p) :=
        ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
      exact even_iff_two_dvd.mp (odd_one.add_odd hodd)
    have h2n : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
      rw [← hA]
      exact dvd_mul_of_dvd_right hdvd _
    have hfac : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
      rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
        Nat.prime_two.factorization_self, h2a, add_comm]
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp h2n
    omega

lemma simple_mem {n : ℕ} (hn0 : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (p : ℕ) :
    p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ↔
      p ∈ n.primeFactors.erase 2 ∧ p ∉ S := by
  rw [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hpf, hp2, h1⟩
    refine ⟨⟨hp2, hpf⟩, fun hpS => ?_⟩
    obtain ⟨hpp, _, hpd⟩ := (hS p).mp hpS
    have := (hpp.pow_dvd_iff_le_factorization hn0).mp hpd
    omega
  · rintro ⟨⟨hp2, hpf⟩, hpS⟩
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have h1 : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpf)
    have h2 : ¬ 2 ≤ n.factorization p := fun h =>
      hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    exact ⟨hpf, hp2, by omega⟩

end OMA.UPSplit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1.H1 := by
  intro n hn S hS P
  have ha := OMA.UPSplit.one_le_two hn
  exact ⟨ha, OMA.UPSplit.split_balance hn ha S P hS
    (fun p => OMA.UPSplit.simple_mem hn.2.ne' S hS p)⟩

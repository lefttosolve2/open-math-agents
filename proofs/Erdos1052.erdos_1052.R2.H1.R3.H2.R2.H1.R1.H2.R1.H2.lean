import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R1
import Mathlib

namespace OMAE1052UP2A

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma sum_udiv_of_up {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  have hself : n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
    rw [mem_udiv, Nat.div_self hpos]; exact ⟨dvd_rfl, hpos.ne', Nat.coprime_one_right n⟩
  have hprop : Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
      Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd, hc⟩; exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
    · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
      exact ⟨⟨Nat.pos_of_ne_zero hd0,
        lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩
  have hadd : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
    rw [hprop, Finset.sum_erase_add _ _ hself]
  rw [hadd, hs]; ring

private lemma fac_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem prod_eq_2n {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_up h
  have hn : n ≠ 0 := hpos.ne'
  refine ⟨hpos, ?_⟩
  rw [← hsum, Finset.prod_one_add]
  symm
  refine Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ?_) (fun d hd => ?_) (fun S hS => ?_) (fun d hd => ?_)
  · have hsub := Finset.mem_powerset.mp hS
    have h0 : ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hsub hp)).ne_zero
    have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
      rw [← Nat.factorization_le_iff_dvd h0 hn]; intro q; rw [fac_ppart hsub]; split_ifs <;> simp
    refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
    have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero h0)).ne'
    have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
    have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
    rw [fac_ppart hsub] at e1
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, fac_ppart hsub] at e2
    split_ifs at e1 e2 <;> omega
  · obtain ⟨hd, _, hc⟩ := mem_udiv.mp hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    have hq : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hd) (Nat.pos_of_ne_zero hd0)).ne'
    have hsub := Nat.primeFactors_mono hd hn
    have h0 : ∏ p ∈ d.primeFactors, p ^ n.factorization p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hsub hp)).ne_zero
    refine (Nat.eq_of_factorization_eq hd0 h0 fun q => ?_).symm
    rw [fac_ppart hsub]
    split_ifs with hqm
    · have hqp := Nat.prime_of_mem_primeFactors hqm
      have hnd : ¬ q ∣ n / d := fun h' => hqp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqm) h')
      have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
      conv_rhs => rw [hmul]
      rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · by_contra hne
      exact hqm (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hne)
  · have hsub := Finset.mem_powerset.mp hS
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, fac_ppart hsub]
    split_ifs with hq
    · simp only [hq, iff_true]
      exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hsub hq)
    · simp [hq]
  · obtain ⟨hd, _, hc⟩ := mem_udiv.mp hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    have hq : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hd) (Nat.pos_of_ne_zero hd0)).ne'
    have hsub := Nat.primeFactors_mono hd hn
    have h0 : ∏ p ∈ d.primeFactors, p ^ n.factorization p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hsub hp)).ne_zero
    refine Nat.eq_of_factorization_eq hd0 h0 fun q => ?_
    rw [fac_ppart hsub]
    split_ifs with hqm
    · have hqp := Nat.prime_of_mem_primeFactors hqm
      have hnd : ¬ q ∣ n / d := fun h' => hqp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqm) h')
      have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
      conv_rhs => rw [hmul]
      rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · by_contra hne
      exact hqm (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hne)

theorem main_fac : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := prod_eq_2n hn
  have hn0 : n ≠ 0 := hpos.ne'
  have hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h; exact h
  have h2d : 2 ∣ n := by
    by_contra hodd
    have hne2 : ∀ p ∈ n.primeFactors, p ≠ 2 := fun p hp h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have h1 : ∏ _p ∈ n.primeFactors, 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
        (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two (hne2 p hp)).pow).two_dvd
    rw [Finset.prod_const, hsum] at h1
    have hk1 : n.primeFactors.card ≤ 1 := by
      by_contra h
      have h3 : 4 ∣ 2 * n := (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ (pow_dvd_pow 2 (by omega)).trans h1
      omega
    rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1'
    · have h2 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [h2, Finset.prod_empty] at hsum; omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
      have hpm : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
      rw [hp, Finset.prod_singleton] at hsum hpp
      have hpr := Nat.prime_of_mem_primeFactors hpm
      have hpd := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hpm)
      have h2 := hpr.two_le; omega
  have ha : 1 ≤ n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2d
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn0⟩
  have hdvd : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hsum, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2mul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
  rw [h2mul] at hdvd
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right, Nat.odd_iff]
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : n.factorization 2 ≠ 0)
    omega
  exact ⟨ha, hcop.dvd_of_dvd_mul_left hdvd⟩

theorem main_padic : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  intro n hn
  rw [← Nat.factorization_def n Nat.prime_two]
  have h := main_fac n hn
  exact ⟨by omega, h.2⟩

theorem bal_eq : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := prod_eq_2n hn
  have ha : 1 ≤ n.factorization 2 := (main_fac n hn).1
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hF : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 = 1 + n.factorization 2 := by
    have h := congrArg (fun x => x.factorization 2) hsum
    rw [Nat.factorization_prod (fun p _ => (by omega : 1 + p ^ n.factorization p ≠ 0)),
        Finsupp.finsetSum_apply, Nat.factorization_mul two_ne_zero hpos.ne',
        Finsupp.add_apply, Nat.prime_two.factorization_self] at h
    exact h
  have hz : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : n.factorization 2 ≠ 0)
    exact Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hA := Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem
  omega

end OMAE1052UP2A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R1.H2 :=
  fun _ hn => (OMAE1052UP2A.prod_eq_2n hn).2

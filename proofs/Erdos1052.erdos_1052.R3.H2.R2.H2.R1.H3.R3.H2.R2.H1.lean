import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2
import Mathlib

namespace OMAUdiv38

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private lemma sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
  ring

private lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private lemma sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

private lemma unitary_prod_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  exact ⟨hpos, (sum_udiv_eq_prod hpos.ne').symm.trans hs⟩

end OMAUdiv38

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2.H1 := by
  intro n hn hodd_card
  obtain ⟨hpos, hprod⟩ := OMAUdiv38.unitary_prod_eq hn
  by_contra hgt
  rw [not_le] at hgt
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_pf : (n / 2 ^ n.factorization 2).primeFactors = n.primeFactors.erase 2 := by
    have hdvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
    have hq_ne : n / 2 ^ n.factorization 2 ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (by positivity)).ne'
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_div hdvd,
      Finsupp.tsub_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply,
      Finset.mem_erase, ← Nat.support_factorization, Finsupp.mem_support_iff]
    by_cases hp2 : p = 2
    · subst hp2; simp
    · simp [hp2, Ne.symm hp2]
  rw [hodd_pf] at hodd_card
  have hnf : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (Nat.factorization_prod_pow_eq_self hpos.ne').symm
  have h2a_ge : 8 ≤ 2 ^ n.factorization 2 := by
    have : 2 ^ 3 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcard_cases : (n.primeFactors.erase 2).card = 0 ∨ (n.primeFactors.erase 2).card = 1 ∨
      (n.primeFactors.erase 2).card = 2 := by omega
  rcases hcard_cases with hc0 | hc1 | hc2
  · have hemp : n.primeFactors.erase 2 = ∅ := Finset.card_eq_zero.mp hc0
    have hpf : n.primeFactors = {2} := by rw [← Finset.insert_erase h2mem, hemp]; rfl
    rw [hpf, Finset.prod_singleton] at hprod hnf
    omega
  · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hc1
    have hq_mem_er : q ∈ n.primeFactors.erase 2 := by rw [hq_eq]; simp
    have hq_ne2 : q ≠ 2 := (Finset.mem_erase.mp hq_mem_er).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq_mem_er).2
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hpf : n.primeFactors = {2, q} := by rw [← Finset.insert_erase h2mem, hq_eq]
    rw [hpf, Finset.prod_pair hq_ne2.symm] at hprod hnf
    have hqe : 1 ≤ n.factorization q := by
      have := Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hq_mem)
      omega
    have hq3 : 3 ≤ q := by have := hq_pr.two_le; omega
    have hqpow : 3 ≤ q ^ n.factorization q := le_trans hq3 (le_self_pow₀ hq_pr.one_le (by omega))
    nlinarith
  · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hc2
    have hp_er : p ∈ n.primeFactors.erase 2 := by rw [hpq_eq]; simp
    have hq_er : q ∈ n.primeFactors.erase 2 := by rw [hpq_eq]; simp
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp_er).1
    have hq_ne2 : q ≠ 2 := (Finset.mem_erase.mp hq_er).1
    have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp_er).2
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq_er).2
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hpf : n.primeFactors = insert 2 {p, q} := by rw [← Finset.insert_erase h2mem, hpq_eq]
    have h2not : (2 : ℕ) ∉ ({p, q} : Finset ℕ) := by simp [hp_ne2.symm, hq_ne2.symm]
    rw [hpf, Finset.prod_insert h2not, Finset.prod_pair hpq] at hprod hnf
    set A := 2 ^ n.factorization 2
    set B := p ^ n.factorization p
    set C := q ^ n.factorization q
    have hpe : 1 ≤ n.factorization p := by
      have := Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp_mem); omega
    have hqe : 1 ≤ n.factorization q := by
      have := Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hq_mem); omega
    have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
    have hq3 : 3 ≤ q := by have := hq_pr.two_le; omega
    have hp5_or_q5 : (3 ≤ p ∧ 5 ≤ q) ∨ (5 ≤ p ∧ 3 ≤ q) := by
      have hp_ne4 : p ≠ 4 := fun h => by subst h; exact absurd hp_pr (by decide)
      have hq_ne4 : q ≠ 4 := fun h => by subst h; exact absurd hq_pr (by decide)
      omega
    have hB_ge : p ≤ B := le_self_pow₀ hp_pr.one_le (by omega)
    have hC_ge : q ≤ C := le_self_pow₀ hq_pr.one_le (by omega)
    have hBC : (3 ≤ B ∧ 5 ≤ C) ∨ (5 ≤ B ∧ 3 ≤ C) := by
      rcases hp5_or_q5 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by omega, by omega⟩
      · right; exact ⟨by omega, by omega⟩
    have hineq : 120 * ((1 + A) * ((1 + B) * (1 + C))) ≤ 216 * (A * (B * C)) := by
      have hA8 : 8 * (1 + A) ≤ 9 * A := by omega
      rcases hBC with ⟨hB3, hC5⟩ | ⟨hB5, hC3⟩
      · have hB' : 3 * (1 + B) ≤ 4 * B := by omega
        have hC' : 5 * (1 + C) ≤ 6 * C := by omega
        have h1 := Nat.mul_le_mul hA8 (Nat.mul_le_mul hB' hC')
        linarith
      · have hB' : 5 * (1 + B) ≤ 6 * B := by omega
        have hC' : 3 * (1 + C) ≤ 4 * C := by omega
        have h1 := Nat.mul_le_mul hA8 (Nat.mul_le_mul hB' hC')
        linarith
    have hABC_pos : 0 < A * (B * C) := by
      rcases hBC with ⟨hB3, hC5⟩ | ⟨hB5, hC3⟩ <;> positivity
    rw [hnf] at hprod
    linarith

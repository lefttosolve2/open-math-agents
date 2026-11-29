import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3
import Mathlib

-- Credit: @adammcarter (unitary divisor product helpers from R1)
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

private lemma sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

private lemma sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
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

private lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

private lemma one_le_fac_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ n.factorization 2 := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hself := prod_primeFactors_pow_self hpos.ne'
  by_contra hlt
  have hf0 : n.factorization 2 = 0 := by omega
  have hnot2 : ¬ 2 ∣ n := fun hd => by
    have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    omega
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := fun e => hnot2 (e ▸ hpn)
    obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hsum, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hfac2n : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf0, add_zero]
  have hcard_le : n.primeFactors.card ≤ 1 := by
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd
    omega
  have h01 : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
  rcases h01 with hc0 | hc1
  · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty] at hsum
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    rw [hp, Finset.prod_singleton] at hsum hself
    have hn1 : n = 1 := by omega
    rw [hn1] at hp
    simp at hp

private lemma one_le_Q_card {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    1 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card := by
  let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  by_contra hlt
  change ¬ 1 ≤ Q.card at hlt
  have hQ0 : Q.card = 0 := by omega
  have hQemp : Q = ∅ := Finset.card_eq_zero.mp hQ0
  apply hnsq
  rw [Nat.squarefree_iff_prime_squarefree]
  intro r hr hrr
  obtain ⟨hnpos, _⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hpv_eq : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rw [hpv_eq] at hrr
  have hdvd2 : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hm0 : n / 2 ^ n.factorization 2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hnpos hdvd2) (by positivity)).ne'
  have hr2_dvd : r ^ 2 ∣ n / 2 ^ n.factorization 2 := by simpa only [sq] using hrr
  have hfac_ge2 : 2 ≤ (n / 2 ^ n.factorization 2).factorization r :=
    (hr.pow_dvd_iff_le_factorization hm0).mp hr2_dvd
  rw [Nat.factorization_div hdvd2, Finsupp.tsub_apply, Nat.prime_two.factorization_pow] at hfac_ge2
  by_cases hr2 : r = 2
  · subst hr2
    simp at hfac_ge2
  · simp only [Finsupp.single_apply, Ne.symm hr2, ↓reduceIte, tsub_zero] at hfac_ge2
    have hrmem : r ∈ Q := by
      refine Finset.mem_filter.mpr ⟨?_, hr2, by omega⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      omega
    rw [hQemp] at hrmem
    exact Finset.notMem_empty r hrmem

private lemma one_le_fac2_one_add_odd {m : ℕ} (hm : Odd m) :
    1 ≤ (1 + m).factorization 2 := by
  obtain ⟨k, rfl⟩ := hm
  have hd : 2 ^ 1 ∣ 1 + (2 * k + 1) := ⟨k + 1, by ring⟩
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H1_R3.H3 := by
  classical
  intro n hn hnsq
  dsimp only
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have ha1_fac : 1 ≤ n.factorization 2 := one_le_fac_two hn
  have hpv_eq : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun p hp hq =>
    (Finset.mem_filter.mp hq).2.2 (Finset.mem_filter.mp hp).2.2
  have hunion : P ∪ Q = n.primeFactors.erase 2 := by
    ext p
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    by_cases h : n.factorization p = 1 <;> tauto
  have hcard_eq : (n.primeFactors.erase 2).card = P.card + Q.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hodd_seed : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have hpos_a : n.factorization 2 = (n.factorization 2 - 1) + 1 := by omega
    have heq : 1 + 2 ^ n.factorization 2 = 1 + 2 * 2 ^ (n.factorization 2 - 1) := by
      conv_lhs => rw [hpos_a, pow_succ']
    omega
  have hseed_fac0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hodd_seed
  have hrhs : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
    rw [hpv_eq, Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm]
  have hlhs : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod_apply (fun _ _ => by omega),
      ← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem,
      hseed_fac0, zero_add]
  have hcard_le : (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
    calc (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum fun p hp => by
            obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
            exact one_le_fac2_one_add_odd (((Nat.prime_of_mem_primeFactors hpmem).odd_of_ne_two hp2).pow)
      _ = padicValNat 2 n + 1 := by rw [← hlhs, hsum, hrhs]
  refine ⟨hcard_eq, hcard_le, one_le_Q_card hn hnsq, ?_⟩
  intro q hq
  have hprod_split : (1 + q ^ n.factorization q) *
      ((1 + 2 ^ padicValNat 2 n) * (∏ r ∈ Q.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) =
      2 * n := by
    have e1 := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
    rw [← hunion, Finset.prod_union hdisj, ← Finset.mul_prod_erase Q _ hq] at e1
    have hP_eq : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (1 + p) :=
      Finset.prod_congr rfl fun p hp => by simp only [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hP_eq, ← hpv_eq] at e1
    calc (1 + q ^ n.factorization q) *
          ((1 + 2 ^ padicValNat 2 n) * (∏ r ∈ Q.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)))
        = (1 + 2 ^ padicValNat 2 n) *
          ((∏ p ∈ P, (1 + p)) * ((1 + q ^ n.factorization q) * ∏ r ∈ Q.erase q, (1 + r ^ n.factorization r))) := by ring
      _ = 2 * n := e1.trans hsum
  have hqe_dvd_n : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  have hqe_dvd_2n : q ^ n.factorization q ∣ 2 * n := dvd_mul_of_dvd_right hqe_dvd_n 2
  rw [← hprod_split] at hqe_dvd_2n
  have hcop : (q ^ n.factorization q).Coprime (1 + q ^ n.factorization q) :=
    Nat.coprime_of_dvd fun l hl h1 h2 => hl.not_dvd_one ((Nat.dvd_add_left h1).mp h2)
  exact hcop.dvd_of_dvd_mul_left hqe_dvd_2n

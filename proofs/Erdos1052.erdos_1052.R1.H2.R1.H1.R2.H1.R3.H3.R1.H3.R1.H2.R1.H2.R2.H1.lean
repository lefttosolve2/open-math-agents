import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R2

/-! Dyadic cancellation for unitary perfect numbers. The product formula follows the Graham proof by @adammcarter. -/
namespace Graham1052

-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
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

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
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

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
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

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs


private lemma two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  by_contra habs
  have hprod := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hn.2.ne'
  have hodd : ¬ 2 ∣ n := fun hd => habs (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩)
  by_cases hcard : 2 ≤ n.primeFactors.card
  · have hd : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have ho := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two (fun he => habs (he ▸ hp))
      exact (by simpa [add_comm] using (ho.pow : Odd (p ^ n.factorization p)).add_one.two_dvd)
    rw [hprod] at hd
    have := (pow_dvd_pow 2 hcard).trans hd
    norm_num at this
    omega
  · interval_cases hc : n.primeFactors.card <;> try omega
    all_goals first
      | have he := Finset.card_eq_zero.mp hc
        rw [he] at hprod hself
        simp at hprod
        omega
      | obtain ⟨p, he⟩ := Finset.card_eq_one.mp hc
        rw [he, Finset.prod_singleton] at hprod hself
        have hmem : p ∈ n.primeFactors := he ▸ Finset.mem_singleton_self p
        have := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hmem)
        have := (Nat.prime_of_mem_primeFactors hmem).two_le
        omega

end Graham1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R2.H1 := by
  intro n hn
  classical
  let a := n.factorization 2
  let m := n / 2 ^ a
  have he : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm : m ≠ 0 := by intro hz; simp [hz] at he; exact hn.2.ne' he.symm
  have ho : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.2.ne'
  have ha : a ≠ 0 := (Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors (Graham1052.two_mem hn))).ne'
  have hnot : 2 ∉ m.primeFactors := fun h => ho (Nat.dvd_of_mem_primeFactors h)
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpf : n.primeFactors = {2} ∪ m.primeFactors := by
    rw [← he, Nat.primeFactors_mul hpow hm, Nat.primeFactors_prime_pow ha Nat.prime_two]
  have hf (p) (hp : p ∈ m.primeFactors) : n.factorization p = m.factorization p := by
    have hne : p ≠ 2 := fun e => hnot (e ▸ hp)
    conv_lhs => rw [← he, Nat.factorization_mul hpow hm, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hne, zero_add]
  have hb := Graham1052.prod_eq_two_mul hn
  rw [hpf, Finset.prod_union (Finset.disjoint_singleton_left.mpr hnot), Finset.prod_singleton,
    Finset.prod_congr rfl (fun p hp => congrArg (fun e => 1 + p ^ e) (hf p hp)),
    ← Graham1052.sum_udiv_eq_prod hm, Graham1052.sum_udiv_eq_sum_proper_add hm] at hb
  change (1 + 2 ^ a) * _ = 2 * n at hb
  rw [add_comm 1, ← he, ← mul_assoc] at hb
  have hcop : Nat.Coprime (2 ^ a + 1) (2 * 2 ^ a) := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.symm
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      have hd := dvd_pow_self (2 : ℕ) ha
      omega
    · exact Nat.coprime_self_add_left.mpr (by simp)
  obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_left (Dvd.intro _ hb)
  have htodd : Odd t := Nat.odd_iff.mpr (by
    have : ¬ 2 ∣ t := fun hd => ho (ht ▸ hd.mul_left _)
    omega)
  dsimp only
  rw [← Nat.factorization_def n Nat.prime_two]
  refine ⟨t, htodd, he.symm.trans (congrArg (fun x => 2 ^ a * x) ht), ?_⟩
  rw [← ht]
  have hc : (∑ d ∈ Erdos1052.properUnitaryDivisors m, d) + m = (2 * 2 ^ a) * t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2 ^ a))
    calc
      _ = (2 * 2 ^ a) * m := hb
      _ = _ := by rw [ht, Nat.succ_eq_add_one]; ring
  nlinarith [ht]

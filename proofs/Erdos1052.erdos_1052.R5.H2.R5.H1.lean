import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R5

-- Step Erdos1052.erdos_1052.R5.H2.R5.H1
-- Credit: @trnorga

-- The unitary-divisor product formula below (namespace OMA.U) is reproduced from
-- @adammcarter's lemmas as they appear in the merged reduction Erdos1052.erdos_1052.R2,
-- because a proof file may only import its own reduction.
namespace OMA.U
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
end OMA.U
open OMA.U in
lemma OMA.bal {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← sum_udiv_eq_prod hn.2.ne']; exact (sum_udiv_of_isUnitaryPerfect hn).2

lemma OMA.two_pow_dvd {O : Finset ℕ} {n : ℕ} (hO : ∀ p ∈ O, p.Prime ∧ p ≠ 2) :
    2 ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
  rw [← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  obtain ⟨k, hk⟩ := ((hO p hp).1.odd_of_ne_two (hO p hp).2).pow (n := n.factorization p)
  exact ⟨k + 1, by omega⟩

open OMA.U in
lemma OMA.a_pos {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  by_contra h0
  have hv : n.factorization 2 = 0 := by rw [Nat.factorization_def n Nat.prime_two]; omega
  have h2 : 2 ∉ n.primeFactors := fun h => by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at h; exact h hv
  have hd := OMA.two_pow_dvd (n := n) (O := n.primeFactors)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, fun e => h2 (e ▸ hp)⟩)
  rw [OMA.bal hn] at hd
  have hodd : ¬ 2 ∣ n := fun h => h2 (Nat.mem_primeFactors.2 ⟨Nat.prime_two, h, hpos.ne'⟩)
  have hc : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans hd
    omega
  have hne : n ≠ 1 := by
    rintro rfl; simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (le_antisymm hc
    (Finset.card_pos.2 (Nat.nonempty_primeFactors.2 (by omega))))
  have hb := OMA.bal hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  rw [hq, Finset.prod_singleton] at hb hself
  omega

-- The unitary balance split over {2} and a partition S ∪ P of the odd prime factors,
-- with n.factorization p = 1 on P, and the count bound S.card + P.card ≤ a + 1.
open OMA.U in
lemma OMA.split {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S P : Finset ℕ)
    (hSP : Disjoint S P) (hU : S ∪ P = n.primeFactors.erase 2)
    (hP : ∀ p ∈ P, n.factorization p = 1) :
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) ∧
    S.card + P.card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := hn.2
  have ha := OMA.a_pos hn
  have hv : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hsplit : ∀ f : ℕ → ℕ, ∏ p ∈ n.primeFactors, f p = f 2 * ((∏ q ∈ S, f q) * ∏ p ∈ P, f p) :=
    fun f => by rw [← Finset.mul_prod_erase _ _ h2, ← hU, Finset.prod_union hSP]
  have hPe : ∀ g : ℕ → ℕ, ∏ p ∈ P, g (p ^ n.factorization p) = ∏ p ∈ P, g p :=
    fun g => Finset.prod_congr rfl fun p hp => by rw [hP p hp, pow_one]
  have hb := OMA.bal hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  rw [hsplit] at hb hself
  rw [hPe (fun x => 1 + x)] at hb
  rw [show ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p from
    Finset.prod_congr rfl fun p hp => by rw [hP p hp, pow_one]] at hself
  rw [hv] at hb hself
  refine ⟨?_, ?_⟩
  · rw [pow_succ]; linarith [hb, hself]
  · have hO : ∀ p ∈ n.primeFactors.erase 2, p.Prime ∧ p ≠ 2 := fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), Finset.ne_of_mem_erase hp⟩
    have hd := OMA.two_pow_dvd (n := n) hO
    rw [← hU, Finset.prod_union hSP, Finset.card_union_of_disjoint hSP, hPe (fun x => 1 + x)] at hd
    have hd2 : 2 ^ (S.card + P.card) ∣ 2 ^ (padicValNat 2 n + 1) * ((∏ q ∈ S, q ^ n.factorization q) * ∏ p ∈ P, p) := by
      exact hd.trans (Dvd.intro_left (1 + 2 ^ padicValNat 2 n) (by rw [pow_succ]; linarith [hb, hself]))
    have hodd : Nat.Coprime (2 ^ (S.card + P.card)) ((∏ q ∈ S, q ^ n.factorization q) * ∏ p ∈ P, p) := by
      refine Nat.Coprime.pow_left _ (Nat.Coprime.mul_right ?_ ?_) <;>
      refine Nat.Coprime.prod_right fun p hp => ?_
      · exact Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two
          (hO p (hU ▸ Finset.mem_union_left _ hp)).1).2 (hO p (hU ▸ Finset.mem_union_left _ hp)).2.symm)
      · exact (Nat.coprime_primes Nat.prime_two
          (hO p (hU ▸ Finset.mem_union_right _ hp)).1).2 (hO p (hU ▸ Finset.mem_union_right _ hp)).2.symm
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (hodd.dvd_of_dvd_mul_right hd2)

lemma OMA.memS {n p : ℕ} (hn0 : n ≠ 0) :
    (p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ↔ p ∈ n.primeFactors.erase 2 ∧ 2 ≤ n.factorization p := by
  constructor
  · rintro ⟨hp, h2, hd⟩
    exact ⟨Finset.mem_erase.2 ⟨h2, Nat.mem_primeFactors.2
      ⟨hp, (dvd_pow_self p two_ne_zero).trans hd, hn0⟩⟩, (hp.pow_dvd_iff_le_factorization hn0).1 hd⟩
  · rintro ⟨hm, he⟩
    obtain ⟨h2, hm⟩ := Finset.mem_erase.1 hm
    have hp := Nat.prime_of_mem_primeFactors hm
    exact ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn0).2 he⟩

lemma OMA.fpos {n p : ℕ} (h : p ∈ n.primeFactors.erase 2) : 1 ≤ n.factorization p := by
  have hm := Finset.mem_of_mem_erase h
  exact (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd
    (Nat.mem_primeFactors.1 hm).2.2 (Nat.dvd_of_mem_primeFactors hm)

lemma OMA.partA {n : ℕ} (hn0 : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    Disjoint S (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) ∧
    S ∪ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) = n.primeFactors.erase 2 ∧
    ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), n.factorization p = 1 := by
  refine ⟨Finset.disjoint_left.2 fun p h1 h2 => ?_, ?_, fun p hp => (Finset.mem_filter.1 hp).2.2⟩
  · have := ((OMA.memS hn0).1 ((hS p).1 h1)).2
    have := (Finset.mem_filter.1 h2).2.2; omega
  · ext p
    rw [Finset.mem_union, hS, OMA.memS hn0, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h1, h2, _⟩)
      · exact h
      · exact Finset.mem_erase.2 ⟨h2, h1⟩
    · intro h
      have := OMA.fpos h
      by_cases he : 2 ≤ n.factorization p
      · exact Or.inl ⟨h, he⟩
      · exact Or.inr ⟨Finset.mem_of_mem_erase h, Finset.ne_of_mem_erase h, by omega⟩

lemma OMA.partB {n : ℕ} (hn0 : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    Disjoint S ((n.primeFactors.erase 2) \ S) ∧
    S ∪ ((n.primeFactors.erase 2) \ S) = n.primeFactors.erase 2 ∧
    ∀ p ∈ (n.primeFactors.erase 2) \ S, n.factorization p = 1 := by
  have hsub : S ⊆ n.primeFactors.erase 2 := fun p hp => ((OMA.memS hn0).1 ((hS p).1 hp)).1
  refine ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
  rw [hS, OMA.memS hn0] at h2
  have := OMA.fpos h1
  by_contra h; exact h2 ⟨h1, by omega⟩
open OMA.U in
lemma OMA.abund {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← sum_udiv_eq_prod hpos.ne']; exact (sum_udiv_of_isUnitaryPerfect hn).2
  rw [Finset.prod_congr rfl (fun (p : ℕ) hp => show 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) by
      have : ((p : ℚ) ^ n.factorization p) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero)
      push_cast; field_simp; ring), Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hbal,
    prod_primeFactors_pow_self hpos.ne']
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast; field_simp

lemma OMA.two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    2 ∈ n.primeFactors := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_def n Nat.prime_two]
  omega

lemma OMA.fer_dvd_two_n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
  rw [← OMA.bal hn, add_comm, ← Nat.factorization_def n Nat.prime_two]
  exact Finset.dvd_prod_of_mem _ (OMA.two_mem hn ha)

lemma OMA.fer_odd (a : ℕ) (ha : 1 ≤ a) : (2 ^ a + 1).Coprime 2 := by
  rw [Nat.coprime_two_right]; exact Even.add_one (Nat.even_pow.2 ⟨even_two, by omega⟩)

lemma OMA.fer_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hFn : 2 ^ padicValNat 2 n + 1 ∣ n :=
    (OMA.fer_odd _ ha).dvd_of_dvd_mul_left (OMA.fer_dvd_two_n hn ha)
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [Nat.factorization_def n Nat.prime_two] at hsplit
  have h' : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := by
    rw [hsplit]; exact hFn
  exact (Nat.Coprime.pow_right _ (OMA.fer_odd _ ha)).dvd_of_dvd_mul_left h'

lemma OMA.fer_pf {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact Nat.Prime.one_lt Nat.prime_two |>.ne' (Nat.Coprime.eq_one_of_dvd (OMA.fer_odd _ ha).symm hqd)
  have hqn : q ∣ n := (Nat.Coprime.dvd_of_dvd_mul_left
    ((Nat.coprime_primes hqp Nat.prime_two).2 hq2) (hqd.trans (OMA.fer_dvd_two_n hn ha)))
  exact Finset.mem_erase.2 ⟨hq2, Nat.mem_primeFactors.2 ⟨hqp, hqn, hn.2.ne'⟩⟩

lemma OMA.s_ne {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) : S.Nonempty := by
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hpd⟩ := hsq
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [Nat.factorization_def n Nat.prime_two] at hsplit
  have hodd : ¬ 2 ∣ n / 2 ^ padicValNat 2 n := by
    have := Nat.coprime_ordCompl Nat.prime_two hn.2.ne'
    rw [Nat.factorization_def n Nat.prime_two] at this
    intro h; exact Nat.Prime.one_lt Nat.prime_two |>.ne' (Nat.Coprime.eq_one_of_dvd this h)
  have hp2 : p ≠ 2 := by
    rintro rfl; exact hodd ((dvd_mul_left 2 2).trans hpd)
  refine ⟨p, (hS p).2 ⟨hp, hp2, ?_⟩⟩
  rw [← hsplit, pow_two]; exact Dvd.dvd.mul_left hpd _

lemma OMA.cop_succ (m : ℕ) : m.Coprime (1 + m) := by
  exact Nat.coprime_add_self_right.2 (Nat.coprime_one_right m)

lemma OMA.cross {n : ℕ} (S P : Finset ℕ)
    (hb : (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p)) :
    ∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) := by
  intro q hq
  have h1 : q ^ n.factorization q ∣ (1 + q ^ n.factorization q) *
      ((1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) := by
    have : q ^ n.factorization q ∣ 2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hq) _) _
    rw [← hb, ← Finset.mul_prod_erase _ _ hq] at this
    convert this using 1; ring
  exact (OMA.cop_succ _).dvd_of_dvd_mul_left h1

lemma OMA.rest_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 4 ≤ padicValNat 2 n)
    (h3 : n.factorization 3 = 1) :
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (24 / 17 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  have hv : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2 := OMA.two_mem hn (by omega)
  have h3m : 3 ∈ n.primeFactors.erase 2 := by
    refine Finset.mem_erase.2 ⟨by norm_num, ?_⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hA := OMA.abund hn
  rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ h3m, h3, hv] at hA
  set R := ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
  have hE : (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) * R = 2 := by
    push_cast at hA; linear_combination hA
  refine ⟨hE, ?_⟩
  have h16 : (16 : ℚ) ≤ 2 ^ padicValNat 2 n := by
    calc (16 : ℚ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ha
  have hi : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h16
  have hi0 : 0 ≤ ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  nlinarith

lemma OMA.odd_prime_of_not_pow {m : ℕ} (hm : m ≠ 0) (h : m ≠ 2 ^ m.factorization 2) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ m := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self m 2
  have h1 : ordCompl[2] m ≠ 1 := fun e => h (by rw [e, mul_one] at hsplit; exact hsplit.symm)
  have hr := Nat.minFac_prime h1
  refine ⟨_, hr, fun e => ?_, (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd m 2)⟩
  have := Nat.coprime_ordCompl Nat.prime_two hm
  have hd2 := Nat.minFac_dvd (ordCompl[2] m)
  rw [e] at hd2
  exact Nat.prime_two.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hd2)



lemma OMA.ordl (a r : ℕ) (ha : 1 ≤ a) (hr : r.Prime) (hr3 : 3 ≤ r) (hdvd : r ∣ 2 ^ a + 1) :
    2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7 := by
  have := Fact.mk hr
  have : Fact (2 < r) := ⟨by omega⟩
  have h1 : (2 : ZMod r) ^ a = -1 := by
    have : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    push_cast at this; linear_combination this
  have h20 : (2 : ZMod r) ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at h1
    exact (neg_ne_zero.2 one_ne_zero) h1.symm
  set o := orderOf (2 : ZMod r) with ho
  have ho2 : o ∣ 2 * a := orderOf_dvd_of_pow_eq_one (by rw [pow_mul', h1]; norm_num)
  have hno : ¬ o ∣ a := fun h => by
    have := orderOf_dvd_iff_pow_eq_one.1 h
    rw [h1] at this; exact ZMod.neg_one_ne_one this
  set s := a.factorization 2
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self a 2
  set m := ordCompl[2] a
  have hm : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hopos : o ≠ 0 := (orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * a, by omega,
    by rw [pow_mul', h1]; norm_num⟩)).ne'
  have hosplit := Nat.ordProj_mul_ordCompl_eq_self o 2
  set t := o.factorization 2
  set o' := ordCompl[2] o
  have ho' : Nat.Coprime 2 o' := Nat.coprime_ordCompl Nat.prime_two hopos
  have h2a : 2 * a = 2 ^ (s + 1) * m := by rw [← hsplit, pow_succ]; ring
  have ho'm : o' ∣ m := by
    have : o' ∣ 2 ^ (s + 1) * m := h2a ▸ (Nat.ordCompl_dvd o 2).trans ho2
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right _ ho'.symm) this
  have ht : s + 1 ≤ t := by
    by_contra hlt
    apply hno
    rw [← hosplit, ← hsplit]
    exact mul_dvd_mul (pow_dvd_pow 2 (by omega)) ho'm
  have hdo : 2 ^ (s + 1) ∣ o := (pow_dvd_pow 2 ht).trans (Nat.ordProj_dvd o 2)
  have hor : o ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one h20
  refine ⟨hdo.trans hor, fun h7 => ?_⟩
  have hsq : IsSquare (2 : ZMod r) := (ZMod.exists_sq_eq_two_iff (by omega)).2 (Or.inr h7)
  have he := (ZMod.euler_criterion r h20).1 hsq
  have hoh : o ∣ r / 2 := orderOf_dvd_of_pow_eq_one he
  have h2o : 2 ∣ o := (dvd_pow_self 2 (by omega)).trans hdo
  have := h2o.trans hoh
  omega

lemma OMA.fac_dvd {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← OMA.bal hn]; exact Finset.dvd_prod_of_mem _ hq

lemma OMA.odd_mem {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hr2 : r ≠ 2)
    (h : r ∣ 2 * n) : r ∈ n.primeFactors.erase 2 :=
  Finset.mem_erase.2 ⟨hr2, Nat.mem_primeFactors.2 ⟨hr, (Nat.Coprime.dvd_of_dvd_mul_left
    ((Nat.coprime_primes hr Nat.prime_two).2 hr2) h), hn.2.ne'⟩⟩

lemma OMA.v2_one {x : ℕ} (h : x % 4 = 2) : x.factorization 2 = 1 := by
  rw [show x = 2 * (x / 2) by omega, Nat.factorization_mul two_ne_zero (by omega),
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by omega)]

lemma OMA.v2_ge {x k : ℕ} (hx : x ≠ 0) (h : 2 ^ k ∣ x) : k ≤ x.factorization 2 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization hx).1 h

lemma OMA.odd_of_mem {n q : ℕ} (hq : q ∈ n.primeFactors.erase 2) : q % 2 = 1 := by
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h (Finset.ne_of_mem_erase hq)
  · exact h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R5.H1 := by
  intro n hn ha
  have hpos : 0 < n := hn.2
  have h2 := OMA.two_mem hn (by omega)
  have hv : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hb := OMA.bal hn
  have hself := OMA.U.prod_primeFactors_pow_self hpos.ne'
  rw [← Finset.mul_prod_erase _ _ h2] at hb hself
  rw [hv] at hb hself
  have hx : 4 ≤ 2 ^ padicValNat 2 n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ha
  by_contra hc
  push Not at hc
  rcases Nat.lt_or_ge (n.primeFactors.erase 2).card 1 with h0 | h1
  · rw [Finset.card_eq_zero.1 (show (n.primeFactors.erase 2).card = 0 by omega)] at hb hself
    simp only [Finset.prod_empty, mul_one] at hb hself
    omega
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (show (n.primeFactors.erase 2).card = 1 by omega)
    rw [hq, Finset.prod_singleton] at hb hself
    have hy : 1 ≤ q ^ n.factorization q := Nat.one_le_pow _ _
      (Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_erase (hq ▸ Finset.mem_singleton_self q)))
    have hb' : (1 + 2 ^ padicValNat 2 n) * (1 + q ^ n.factorization q) =
        2 * (2 ^ padicValNat 2 n * q ^ n.factorization q) := by rw [hb, hself]
    set x := 2 ^ padicValNat 2 n
    set y := q ^ n.factorization q
    rcases Nat.lt_or_ge y 2 with hy1 | hy2
    · have : y = 1 := by omega
      rw [this] at hb'; omega
    · nlinarith [Nat.mul_le_mul_right y hx, Nat.mul_le_mul_left x hy2]

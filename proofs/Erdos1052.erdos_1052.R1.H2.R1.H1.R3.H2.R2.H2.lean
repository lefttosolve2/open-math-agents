import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H2
-- Credit: @trnorga

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 in
lemma OMA.bal {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← sum_udiv_eq_prod hn.2.ne']; exact (sum_udiv_of_isUnitaryPerfect hn).2

lemma OMA.two_pow_dvd {O : Finset ℕ} {n : ℕ} (hO : ∀ p ∈ O, p.Prime ∧ p ≠ 2) :
    2 ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
  rw [← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  obtain ⟨k, hk⟩ := ((hO p hp).1.odd_of_ne_two (hO p hp).2).pow (n := n.factorization p)
  exact ⟨k + 1, by omega⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 in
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
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 in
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
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 in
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


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H2 := by
  intro n hn hsq ha S hS hfe _ _
  have hsub : (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := fun q hq => by
    have h1 := OMA.fer_pf hn ha hq
    exact Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase h1, Finset.ne_of_mem_erase h1,
      hfe q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)⟩
  refine ⟨OMA.s_ne hn hsq S hS, hsub, ?_⟩
  obtain ⟨h1, h2, h3⟩ := OMA.partA hn.2.ne' S hS
  have := (OMA.split hn S _ h1 h2 h3).2
  have := Finset.card_le_card hsub
  omega

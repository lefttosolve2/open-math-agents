import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1
-- Credit: @heftystepon123-bit

lemma udiv_ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

lemma udiv_factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

lemma udiv_primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, udiv_factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

lemma udiv_ppart_mem {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
  have h0 := udiv_ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [udiv_factorization_ppart hS]
    split_ifs <;> simp
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨hdvd, hn⟩, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [udiv_factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, udiv_factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

lemma udiv_eq_ppart {n d : ℕ}
    (h : d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d))) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at h
  obtain ⟨⟨hd, hn⟩, hc⟩ := h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hsub := Nat.primeFactors_mono hd hn
  refine Nat.eq_of_factorization_eq hd0 (udiv_ppart_ne_zero hsub) fun p => ?_
  rw [udiv_factorization_ppart hsub]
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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1.H1 := by
  intro n hn
  obtain ⟨hs, hpos⟩ := hn
  refine ⟨hpos, ?_⟩
  have hn0 : n ≠ 0 := hpos.ne'
  let U := n.divisors.filter (fun d => Nat.Coprime d (n / d))
  have hself : n ∈ U := by
    simp [U, hn0, Nat.div_self hpos]
  have hproper : Erdos1052.properUnitaryDivisors n = U.erase n := by
    ext d
    simp only [U, Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd, hc⟩
      exact ⟨h2.ne, ⟨hd, hn0⟩, hc⟩
    · rintro ⟨hne, ⟨hd, _⟩, hc⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hn0 (zero_dvd_iff.mp hd)
      exact ⟨⟨Nat.pos_of_ne_zero hd0,
        lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hne⟩, hd, hc⟩
  have hsum_eq : ∑ d ∈ U, d = 2 * n := by
    have h1 := Finset.sum_erase_add U (fun d => d) hself
    rw [← hproper, hs] at h1
    omega
  rw [← hsum_eq, Finset.prod_one_add]
  symm
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hn0))
    (fun S hS => udiv_ppart_mem hn0 (Finset.mem_powerset.mp hS))
    (fun d hd => (udiv_eq_ppart hd).symm)
    (fun S hS => udiv_primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => udiv_eq_ppart hd)

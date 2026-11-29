import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1

/-! Positivity, evenness, and Euler product identity for unitary perfect numbers. -/

namespace OMA.UnitaryEulerR3

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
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

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply]]
  simp

private lemma primeFactors_ppart {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [Nat.mem_primeFactors_of_ne_zero (ppart_ne_zero hS)]
  constructor
  · rintro ⟨hq, hqd⟩
    by_contra hqS
    have hpos := hq.factorization_pos_of_dvd (ppart_ne_zero hS) hqd
    rw [factorization_ppart hS, if_neg hqS] at hpos
    omega
  · intro hqS
    have hqn := hS hqS
    have hqp := Nat.prime_of_mem_primeFactors hqn
    refine ⟨hqp, ?_⟩
    have hpos := hqp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hqn)
    have hfac : 0 < (∏ p ∈ S, p ^ n.factorization p).factorization q := by
      rw [factorization_ppart hS, if_pos hqS]; exact hpos
    exact Nat.dvd_of_factorization_pos hfac.ne'

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  set d := ∏ p ∈ S, p ^ n.factorization p
  have hd0 : d ≠ 0 := ppart_ne_zero hS
  have hd : d ∣ n := (Nat.factorization_le_iff_dvd hd0 hn).mp fun q => by
    rw [factorization_ppart hS]; split_ifs <;> omega
  rw [mem_udiv]
  refine ⟨hd, hn, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd d (n / d)).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpd : p ∣ d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hpq : p ∣ n / d := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hpS : p ∈ S := by
    have : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
    rwa [primeFactors_ppart hn hS] at this
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hq0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩
  have h1 : n.factorization p = d.factorization p + (n / d).factorization p := by
    have := congrArg (fun x => x.factorization p) hmul.symm
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply] at this
    exact this
  rw [factorization_ppart hS, if_pos hpS] at h1
  have hpos := hp.factorization_pos_of_dvd hq0 hpq
  omega

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := fun h0 => hn (zero_dvd_iff.mp (h0 ▸ hd))
  have hsub := Nat.primeFactors_mono hd hn
  apply Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub)
  intro p
  rw [factorization_ppart hsub]
  by_cases hp : p ∈ d.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpnd : ¬ p ∣ n / d := fun h' => hpp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpd h')
    have hq0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    have h1 : n.factorization p = d.factorization p + (n / d).factorization p := by
      have := congrArg (fun x => x.factorization p) hmul.symm
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply] at this
      exact this
    rw [Nat.factorization_eq_zero_of_not_dvd hpnd] at h1
    simp [hp]; omega
  · rw [if_neg hp]
    by_cases hpp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hpd => hp (Nat.mem_primeFactors.mpr ⟨hpp, hpd, hd0⟩))
    · exact Nat.factorization_eq_zero_of_not_prime d hpp

private lemma sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart hn (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

end OMA.UnitaryEulerR3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.UnitaryEulerR3.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.UnitaryEulerR3.sum_udiv_eq_prod hpos.ne', hsum]
  refine ⟨hpos, ?_, hprod⟩
  by_contra h2ndvd
  have h2not : 2 ∉ n.primeFactors := fun h2 => h2ndvd (Nat.dvd_of_mem_primeFactors h2)
  have hne1 : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hcard_pos : 0 < n.primeFactors.card := by
    rw [Finset.card_pos]
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne1
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩⟩
  by_cases hcard1 : n.primeFactors.card = 1
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
    have hself : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
      (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
    rw [hp_eq, Finset.prod_singleton] at hprod hself
    omega
  · have hge2 : 2 ≤ n.primeFactors.card := by omega
    have hv2 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
        (2 * n).factorization 2 := congrArg (fun x => x.factorization 2) hprod
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd h2ndvd] at hv2
    have hsum_ge : n.primeFactors.card ≤
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := fun heq => h2not (heq ▸ hp)
      have hodd : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two hne2).pow
      have h2d : 2 ∣ 1 + p ^ n.factorization p := by
        obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
      exact Nat.prime_two.factorization_pos_of_dvd (by positivity) h2d
    omega

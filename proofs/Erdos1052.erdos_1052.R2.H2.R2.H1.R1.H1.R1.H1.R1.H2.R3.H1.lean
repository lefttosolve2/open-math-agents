import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3

/-! Proof of `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R3.H1`. -/

-- Credit: @Lexovian

private lemma unitary_perfect_of_prod_eq_two_mul {n : ℕ} (hpos : 0 < n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    Erdos1052.IsUnitaryPerfect n := by
  have hn0 : n ≠ 0 := hpos.ne'
  set U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  have hmem_n : n ∈ U := by
    simp [U, Nat.mem_divisors, hn0, Nat.div_self hpos]
  have hproper : Erdos1052.properUnitaryDivisors n = U.erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_Ico, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hdlt⟩, hdvd, hcop⟩
      exact ⟨hdlt.ne, ⟨hdvd, hn0⟩, hcop⟩
    · rintro ⟨hdne, ⟨hdvd, _⟩, hcop⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hpos, lt_of_le_of_ne (Nat.le_of_dvd hpos hdvd) hdne⟩,
        hdvd, hcop⟩
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hf_mem : ∀ S ∈ n.primeFactors.powerset, f S ∈ U := by
    intro S hS
    have hSsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hfac : f S * f (n.primeFactors \ S) = n := by
      dsimp only [f]
      rw [mul_comm, Finset.prod_sdiff hSsub]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hdvd : f S ∣ n := ⟨f (n.primeFactors \ S), hfac.symm⟩
    have hfpos : 0 < f S := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hSsub hp)).pos _
    have hdiv : n / f S = f (n.primeFactors \ S) := by
      conv_lhs => rw [← hfac]
      exact Nat.mul_div_cancel_left _ hfpos
    have hcop : (f S).Coprime (n / f S) := by
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp' := Nat.prime_of_mem_primeFactors (hSsub hp)
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((hp'.coprime_iff_not_dvd).mpr fun h => hne ((hq'.dvd_iff_eq hp'.ne_one).mp h).symm).pow _ _
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, hcop⟩
  have hf_pf : ∀ S, S ⊆ n.primeFactors → (f S).primeFactors = S := by
    intro S hS
    ext p
    have hf0 : f S ≠ 0 := (Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (hS hq)).pos _).ne'
    simp only [Nat.mem_primeFactors, ne_eq, hf0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      obtain ⟨q, hqS, hq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      have hqp : p ∣ q := hp.dvd_of_dvd_pow hq
      have hqprime := Nat.prime_of_mem_primeFactors (hS hqS)
      exact ((hqprime.dvd_iff_eq hp.ne_one).mp hqp) ▸ hqS
    · intro hpS
      have hp := Nat.prime_of_mem_primeFactors (hS hpS)
      have hpos_e : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn0
        (Nat.dvd_of_mem_primeFactors (hS hpS))
      exact ⟨hp, dvd_trans (dvd_pow_self p hpos_e.ne') (Finset.dvd_prod_of_mem _ hpS)⟩
  have hf_inj : ∀ S₁ ∈ n.primeFactors.powerset, ∀ S₂ ∈ n.primeFactors.powerset,
      f S₁ = f S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ h
    rw [← hf_pf S₁ (Finset.mem_powerset.mp hS₁), ← hf_pf S₂ (Finset.mem_powerset.mp hS₂), h]
  have hf_surj : ∀ d ∈ U, ∃ S ∈ n.primeFactors.powerset, f S = d := by
    intro d hd
    simp only [U, Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, hcop⟩
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hpos)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0), ?_⟩
    dsimp only [f]
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hq0 : n / d ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hn0 hmul.symm
    have hcongr : ∀ p ∈ d.primeFactors, p ^ n.factorization p = p ^ d.factorization p := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpnd : ¬ p ∣ n / d := fun h => hp'.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      have hfeq : n.factorization p = d.factorization p := by
        rw [← hmul, Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
      rw [hfeq]
    rw [Finset.prod_congr rfl hcongr]
    exact Nat.prod_factorization_pow_eq_self hd0
  have hbij : ∑ S ∈ n.primeFactors.powerset, f S = ∑ d ∈ U, d :=
    Finset.sum_nbij f hf_mem hf_inj hf_surj (fun _ _ => rfl)
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    rw [← hbij]
    have hpoa := Finset.prod_one_add (s := n.primeFactors) (f := fun p => p ^ n.factorization p)
    have hpoa' : ∑ S ∈ n.primeFactors.powerset, f S =
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      simpa [f, add_comm] using hpoa.symm
    rw [hpoa', hprod]
  refine ⟨?_, hpos⟩
  have h1 := Finset.add_sum_erase U (fun d => d) hmem_n
  rw [← hproper, hsumU] at h1
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro c a S hc ha hS hEq
  have hc0 : c ≠ 0 := by obtain ⟨k, hk⟩ := hc; omega
  have h2notc : ¬ 2 ∣ c := by
    intro h
    obtain ⟨k, hk⟩ := hc
    obtain ⟨m, hm⟩ := h
    omega
  set b : ℕ := 2 ^ a * c
  set P : ℕ := ∏ p ∈ S, p
  have hb0 : b ≠ 0 := mul_ne_zero (by positivity) hc0
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have hP0 : P ≠ 0 := hP_pos.ne'
  have hnpos : 0 < b * P := Nat.mul_pos (Nat.pos_of_ne_zero hb0) hP_pos
  have hP_pf : P.primeFactors = S := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, hP0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      obtain ⟨q, hqS, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      exact ((hS q hqS).1.dvd_iff_eq hp.ne_one).mp hpq ▸ hqS
    · intro hpS
      exact ⟨(hS p hpS).1, Finset.dvd_prod_of_mem _ hpS⟩
  have hP_fac : ∀ p ∈ S, P.factorization p = 1 := by
    intro p hpS
    have hsplit : p * ∏ q ∈ S.erase p, q = P := Finset.mul_prod_erase S (fun q => q) hpS
    have hne_rem : ∏ q ∈ S.erase p, q ≠ 0 :=
      (Finset.prod_pos fun q hq => (hS q (Finset.mem_of_mem_erase hq)).1.pos).ne'
    have hnot_dvd : ¬ p ∣ ∏ q ∈ S.erase p, q := by
      intro hdvd
      obtain ⟨q, hq, hpq⟩ := (hS p hpS).1.prime.exists_mem_finset_dvd hdvd
      have hpeq := ((hS q (Finset.mem_of_mem_erase hq)).1.dvd_iff_eq (hS p hpS).1.ne_one).mp hpq
      exact Finset.ne_of_mem_erase hq hpeq
    rw [← hsplit, Nat.factorization_mul (hS p hpS).1.ne_zero hne_rem, Finsupp.add_apply,
      (hS p hpS).1.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnot_dvd, add_zero]
  have hdisj : Disjoint b.primeFactors S := by
    rw [Finset.disjoint_left]
    intro p hpb hpS
    exact (hS p hpS).2 (Nat.dvd_of_mem_primeFactors hpb)
  have hnpf : (b * P).primeFactors = b.primeFactors ∪ S := by
    rw [Nat.primeFactors_mul hb0 hP0, hP_pf]
  have hfac_b : ∀ p ∈ b.primeFactors, (b * P).factorization p = b.factorization p := by
    intro p hpb
    have hpnotS : p ∉ S := Finset.disjoint_left.mp hdisj hpb
    have hpnotP : ¬ p ∣ P := by
      intro hdvd
      exact hpnotS (hP_pf ▸ Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpb, hdvd, hP0⟩)
    rw [Nat.factorization_mul hb0 hP0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpnotP, add_zero]
  have hfac_S : ∀ p ∈ S, (b * P).factorization p = 1 := by
    intro p hpS
    rw [Nat.factorization_mul hb0 hP0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hS p hpS).2, zero_add, hP_fac p hpS]
  have hfac2 : (b * P).factorization 2 = a := by
    have h2mem : 2 ∈ b.primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hb0⟩
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
    rw [hfac_b 2 h2mem, Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2notc, add_zero]
  have hprod_n : ∏ p ∈ (b * P).primeFactors, (1 + p ^ (b * P).factorization p) = 2 * (b * P) := by
    rw [hnpf, Finset.prod_union hdisj]
    have h1 : ∏ p ∈ b.primeFactors, (1 + p ^ (b * P).factorization p) =
        ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p) :=
      Finset.prod_congr rfl fun p hp => by rw [hfac_b p hp]
    have h2 : ∏ p ∈ S, (1 + p ^ (b * P).factorization p) = ∏ p ∈ S, (1 + p) :=
      Finset.prod_congr rfl fun p hp => by rw [hfac_S p hp, pow_one]
    rw [h1, h2, hEq, mul_assoc]
  exact ⟨unitary_perfect_of_prod_eq_two_mul hnpos hprod_n, hfac2, hfac_S⟩

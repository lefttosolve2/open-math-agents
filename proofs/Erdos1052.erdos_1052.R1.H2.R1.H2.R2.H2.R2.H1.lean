import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2

/-! Split unitary balance over {2}, S, and P = (n.primeFactors.erase 2) \ S with 4 <= v_2(n). -/

private lemma isUnitaryPerfect_basic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ 2 ∣ n ∧
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    1 ≤ padicValNat 2 n ∧
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne', hsum]
  have h2dvdn : 2 ∣ n := by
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
    · have hv2 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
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
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h1le : 1 ≤ padicValNat 2 n := by
    rw [← ha]
    exact Nat.prime_two.factorization_pos_of_dvd hpos.ne' h2dvdn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvdn, hpos.ne'⟩
  have hsplit : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
    exact hprod
  have hv2 := congrArg (fun x => x.factorization 2) hsplit
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity),
    Finsupp.add_apply,
    Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hv2
  have h2nd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    intro hd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd
    norm_num at h1
  rw [Nat.factorization_eq_zero_of_not_dvd h2nd, zero_add] at hv2
  have hge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hodd : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two hne2).pow
    have h2d : 2 ∣ 1 + p ^ n.factorization p := by
      obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
    exact Nat.prime_two.factorization_pos_of_dvd (by positivity) h2d
  refine ⟨hpos, h2dvdn, hprod, h1le, ?_, hge1⟩
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro n hn h4a S hS
  dsimp only
  obtain ⟨hpos, h2dvdn, hprod, h1le, hsum2, hge1⟩ := isUnitaryPerfect_basic hn
  have h4le : 4 ≤ padicValNat 2 n := Nat.le_of_dvd (by omega) h4a
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvdn, hpos.ne'⟩
  set P := (n.primeFactors.erase 2) \ S
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpr, hp2, hp2n⟩ := (hS p).mp hp
    have hpn : p ∣ n := (dvd_pow_self p (by decide)).trans hp2n
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpr, hpn, hpos.ne'⟩⟩
  have hdisj : Disjoint S P := disjoint_sdiff_self_right
  have hunion : S ∪ P = n.primeFactors.erase 2 := Finset.union_sdiff_of_subset hSsub
  have hPfac1 : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    have hmem := Finset.mem_sdiff.mp hp
    have her := Finset.mem_erase.mp hmem.1
    have hpr := Nat.prime_of_mem_primeFactors her.2
    have hpn := Nat.dvd_of_mem_primeFactors her.2
    have hpos_f := hpr.factorization_pos_of_dvd hpos.ne' hpn
    have hlt2 : n.factorization p < 2 := by
      by_contra hge
      have hp2n : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
      exact hmem.2 ((hS p).mpr ⟨hpr, her.1, hp2n⟩)
    omega
  have hP1 : ∏ p ∈ P, (1 + p) = ∏ p ∈ P, (1 + p ^ n.factorization p) :=
    Finset.prod_congr rfl fun p hp => by rw [hPfac1 p hp, pow_one]
  have hP2 : ∏ p ∈ P, p = ∏ p ∈ P, p ^ n.factorization p :=
    Finset.prod_congr rfl fun p hp => by rw [hPfac1 p hp, pow_one]
  have hlhs : (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ S, (1 + q ^ n.factorization q)) * (∏ p ∈ P, (1 + p)) = 2 * n := by
    rw [hP1, mul_assoc, ← Finset.prod_union hdisj, hunion, ← ha]
    rw [Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem]
    exact hprod
  have hrhs : 2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = 2 * n := by
    rw [hP2, mul_assoc, ← Finset.prod_union hdisj, hunion, pow_succ', mul_assoc, ← ha]
    rw [Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem]
    rw [← Nat.prod_primeFactors_pow_factorization hpos.ne']
  have hcard : S.card + P.card ≤ padicValNat 2 n + 1 := by
    calc S.card + P.card
        = (S ∪ P).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = (n.primeFactors.erase 2).card := by rw [hunion]
      _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum fun p hp => hge1 p hp
      _ = padicValNat 2 n + 1 := hsum2.symm
  exact ⟨h4le, hlhs.trans hrhs.symm, hcard⟩

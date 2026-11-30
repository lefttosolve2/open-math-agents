import OMAReductions.R_Erdos1052_erdos_1052_R36

namespace A8E1052R36

lemma odd_sq_add_one (x : ℕ) (hx : x % 2 = 1) : ∃ k, 1 + x ^ 2 = 2 * k ∧ k % 2 = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩
  exact ⟨2 * t ^ 2 + 2 * t + 1, by ring, by omega⟩

lemma fac2_eq_one (k : ℕ) (hk : k % 2 = 1) : (2 * k).factorization 2 = 1 := by
  rw [Nat.factorization_mul (show (2 : ℕ) ≠ 0 by norm_num) (show k ≠ 0 by omega),
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ k by omega)]

lemma mod4_of_dvd (r y : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (h : r ∣ 1 + y ^ 2) : r % 4 = 1 := by
  have := Fact.mk hr
  have h0 : ((1 + y ^ 2 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0
  have hy : (y : ZMod r) ^ 2 = -1 := by linear_combination h0
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hy
  rcases hr.eq_two_or_odd with h2 | h2
  · exact absurd h2 hr2
  · omega

lemma partA (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hev : Even e) :
    (p ≠ 2 → (1 + p ^ e).factorization 2 = 1) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + p ^ e → r % 4 = 1) := by
  obtain ⟨m, rfl⟩ := hev
  have hpe : p ^ (m + m) = (p ^ m) ^ 2 := by ring
  rw [hpe]
  refine ⟨fun hp2 => ?_, fun r hr hr2 hdvd => mod4_of_dvd r _ hr hr2 hdvd⟩
  have hodd : p ^ m % 2 = 1 := by
    have := hp.eq_two_or_odd.resolve_left hp2
    rw [Nat.pow_mod, this, one_pow]
    norm_num
  obtain ⟨k, hk, hk2⟩ := odd_sq_add_one _ hodd
  rw [hk]
  exact fac2_eq_one k hk2

lemma epos {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p := by
  have h := Nat.mem_primeFactors.mp hp
  exact Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1

lemma not_dvd_one_add_pow (q e : ℕ) (hq : q.Prime) (he : 1 ≤ e) : ¬ q ∣ 1 + q ^ e := by
  intro h
  obtain ⟨t, ht⟩ : q ∣ q ^ e := dvd_pow_self q (by omega)
  rw [ht] at h
  have h1 : q ∣ 1 := (Nat.dvd_add_iff_left (dvd_mul_right q t)).mpr h
  exact hq.one_lt.ne' (Nat.dvd_one.mp h1)

lemma partB1 (n : ℕ) (hn : 0 < n)
    (hsig : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (q : ℕ) (hq : q.Prime) (hq3 : q % 4 = 3) :
    n.factorization q = ∑ p ∈ n.primeFactors.filter (fun p => p ≠ q ∧ Odd (n.factorization p)),
          (1 + p ^ n.factorization p).factorization q := by
  have h2n : (2 * n).factorization q = n.factorization q := by
    have hq2 : ¬ q ∣ 2 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
      omega
    rw [Nat.factorization_mul (show (2 : ℕ) ≠ 0 by norm_num) hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq2, zero_add]
  have hpf : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization q =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q := by
    rw [Nat.factorization_prod (fun p _ => (show 1 + p ^ n.factorization p ≠ 0 by positivity)),
      Finsupp.finsetSum_apply]
  rw [← h2n, ← hsig, hpf, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs with hc
  · rfl
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have he := epos hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    by_cases hpq : p = q
    · rw [hpq] at hdvd he
      exact not_dvd_one_add_pow q _ hq he hdvd
    · have hev : Even (n.factorization p) := by
        by_contra hodd
        exact hc ⟨hpq, Nat.not_even_iff_odd.mp hodd⟩
      have := (partA p _ hpp he hev).2 q hq (by omega) hdvd
      omega

lemma partB3 (n : ℕ) (hn : 0 < n) (hv : 1 ≤ n.factorization 2)
    (hsig : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) : ¬ IsSquare n := by
  rintro ⟨m, hm⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    omega
  have hev : ∀ p, Even (n.factorization p) := by
    intro p
    rw [hm, Nat.factorization_mul hm0 hm0, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  have h3 : ¬ 3 ∣ n := by
    intro h3
    have hB1 := partB1 n hn hsig 3 Nat.prime_three (by norm_num)
    have hfilt : n.primeFactors.filter (fun p => p ≠ 3 ∧ Odd (n.factorization p)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p _ hc
      exact (Nat.not_odd_iff_even.mpr (hev p)) hc.2
    rw [hfilt, Finset.sum_empty] at hB1
    have := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn.ne' h3
    omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn.ne'⟩
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.ne').mpr hv
  have hval : (2 * n).factorization 2 = 1 + n.factorization 2 := by
    rw [Nat.factorization_mul (show (2 : ℕ) ≠ 0 by norm_num) hn.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
  have h2term : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_one_add_pow 2 _ Nat.prime_two hv)
  have hrest : ∀ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = 1 := by
    intro p hp
    have hp2 := Finset.ne_of_mem_erase hp
    have hpPF := Finset.mem_of_mem_erase hp
    exact (partA p _ (Nat.prime_of_mem_primeFactors hpPF) (epos hpPF) (hev p)).1 hp2
  have hsum2 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      n.primeFactors.card - 1 := by
    rw [Nat.factorization_prod (fun p _ => (show 1 + p ^ n.factorization p ≠ 0 by positivity)),
      Finsupp.finsetSum_apply, ← Finset.add_sum_erase _ _ h2mem, h2term, zero_add, Finset.sum_congr rfl hrest,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem h2mem]
  have hcard : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr ⟨2, h2mem⟩
  have hk : n.primeFactors.card = n.factorization 2 + 2 := by
    have := congrArg (fun x => x.factorization 2) hsig
    rw [hsum2, hval] at this
    omega
  have hterm : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) % 3 = 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact h3 (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨j, hj⟩ := hev p
    rw [hj, show p ^ (j + j) = (p ^ j) ^ 2 by ring]
    have hpj : p ^ j % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ p ^ j := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
        (Nat.prime_three.dvd_of_dvd_pow h3d)
      exact hp3 this.symm
    have hsq : (p ^ j) ^ 2 % 3 = 1 := by
      have hx : p ^ j % 3 = 1 ∨ p ^ j % 3 = 2 := by omega
      rw [Nat.pow_mod]
      rcases hx with h | h <;> rw [h]
    omega
  have hmod : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) % 3 =
      2 ^ n.primeFactors.card % 3 := by
    rw [Finset.prod_nat_mod, Finset.prod_congr rfl hterm, Finset.prod_const]
  have hev2 := hev 2
  obtain ⟨c, hc⟩ := hev2
  have hpow : 2 ^ n.primeFactors.card % 3 = 1 := by
    rw [hk, hc, show c + c + 2 = 2 * (c + 1) by ring, pow_mul, Nat.pow_mod]
    norm_num
  have hn3 : n % 3 = 1 := by
    have hm3 : m % 3 ≠ 0 := by
      intro h0
      apply h3
      rw [hm]
      exact Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h0) m
    have hx : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rw [hm, Nat.mul_mod]
    rcases hx with h | h <;> rw [h]
  rw [hsig, hpow] at hmod
  omega

lemma partB2 (n : ℕ) (hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n)
    (hns : ¬ IsSquare n) : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
  by_contra h
  push Not at h
  apply hns
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  conv_lhs => rw [← hprod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_add]
  congr 1
  have := Nat.not_odd_iff_even.mp (h p hp)
  rcases this with ⟨j, hj⟩
  omega

end A8E1052R36

open A8E1052R36

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R36.H1 := by
  refine ⟨fun p e hp he hev => partA p e hp he hev, fun n hn hv hprod hsig => ?_⟩
  have h3 := partB3 n hn hv hsig
  exact ⟨fun q hq hq3 => partB1 n hn hsig q hq hq3, partB2 n hprod h3, h3⟩

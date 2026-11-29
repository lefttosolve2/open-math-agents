import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R3.H2
-- Credit: @DPS0340

open OMA.R_Erdos1052_erdos_1052_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R3.H2 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ padicValNat 2 n := by
    have hn0 : n ≠ 0 := hn.2.ne'
    have h2dvd : 2 ∣ n := by
      by_contra h2nd
      have h2not : 2 ∉ n.primeFactors := fun hm => h2nd (Nat.dvd_of_mem_primeFactors hm)
      have hbal := prod_eq_two_mul hn
      have hfac := congrArg (fun x => x.factorization 2) hbal
      rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
        Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply, Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd h2nd, add_zero] at hfac
      have hcard_le : n.primeFactors.card ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
        have hev : 2 ∣ 1 + p ^ n.factorization p := by
          rw [add_comm, ← even_iff_two_dvd]; exact (hpp.odd_of_ne_two hp2).pow.add_one
        exact Nat.prime_two.factorization_pos_of_dvd (by positivity) hev
      have hle1 : n.primeFactors.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
        rw [hemp, Finset.prod_empty] at hbal; omega
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
        have hself := prod_primeFactors_pow_self hn0
        rw [hp_eq, Finset.prod_singleton] at hbal hself
        have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hpe_pos : 1 ≤ n.factorization p :=
          hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
        have hge2 : 2 ≤ p ^ n.factorization p :=
          le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
        omega
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd hn0 h2dvd
  have h2mem : 2 ∈ n.primeFactors := by
    have h2d : 2 ∣ n := (dvd_pow_self 2 (by omega)).trans (pow_padicValNat_dvd (p := 2) (n := n))
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn0⟩
  have hpowdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    have hbal := prod_eq_two_mul hn
    have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [← hbal, add_comm, ← hf2]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hne2 : ∀ q : ℕ, q ∣ 2 ^ padicValNat 2 n + 1 → q ≠ 2 := by
    intro q hd; rintro rfl
    have h2 : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hd; omega
  refine ⟨ha1, ?_, ?_⟩
  · have hgt1 : 1 < 2 ^ padicValNat 2 n + 1 := by
      have : 2 ≤ 2 ^ padicValNat 2 n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ha1)
      omega
    obtain ⟨q0, hq0p, hq0d⟩ := Nat.exists_prime_and_dvd (by omega : 2 ^ padicValNat 2 n + 1 ≠ 1)
    have hq0ne2 := hne2 q0 hq0d
    have hq0n : q0 ∣ n :=
      ((Nat.coprime_primes hq0p Nat.prime_two).mpr hq0ne2).dvd_of_dvd_mul_left (hq0d.trans hpowdvd)
    exact ⟨q0, Finset.mem_erase.mpr ⟨hq0ne2, Nat.mem_primeFactors.mpr ⟨hq0p, hq0n, hn0⟩⟩, hq0d⟩
  · intro q hq hqd
    have : Fact q.Prime := ⟨hq⟩
    have hq2 := hne2 q hqd
    set a := padicValNat 2 n
    set t := padicValNat 2 a
    set m := a / 2 ^ t
    have ha_eq : a = m * 2 ^ t :=
      (Nat.div_mul_cancel (pow_padicValNat_dvd (p := 2) (n := a))).symm
    have h20 : (2 : ZMod q) ≠ 0 := by
      intro h0
      have := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
    have hm0 : (2 : ZMod q) ^ m ≠ 0 := pow_ne_zero m h20
    let u : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ m) hm0
    have hpow_neg : ((2 : ZMod q) ^ m) ^ (2 ^ t) = -1 := by
      have h0 : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqd
      rw [ha_eq, pow_mul] at h0
      push_cast at h0
      linear_combination h0
    have hu_sq : u ^ (2 ^ (t + 1)) = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
      rw [pow_succ, pow_mul, hpow_neg]; norm_num
    have hu_half : u ^ (2 ^ t) ≠ 1 := by
      intro h1
      have hval : ((2 : ZMod q) ^ m) ^ (2 ^ t) = 1 := by
        have := congrArg Units.val h1; simpa [u] using this
      rw [hpow_neg] at hval
      have h2z : (2 : ZMod q) = 0 := by linear_combination -hval
      exact h20 h2z
    have hord : orderOf u = 2 ^ (t + 1) := by
      have hdvd : orderOf u ∣ 2 ^ (t + 1) := orderOf_dvd_of_pow_eq_one hu_sq
      obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
      by_cases hlt : j ≤ t
      · exfalso
        have hjd : orderOf u ∣ 2 ^ t := by rw [hj]; exact pow_dvd_pow 2 hlt
        exact hu_half (orderOf_dvd_iff_pow_eq_one.mp hjd)
      · have : j = t + 1 := by omega
        rw [hj, this]
    have hq_pow : u ^ (q - 1) = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
      exact ZMod.pow_card_sub_one_eq_one hm0
    have hcard : 2 ^ (t + 1) ∣ q - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hq_pow
    have hq1 : 0 < q - 1 := by have := hq.two_le; omega
    have hle : 2 ^ (t + 1) ≤ q - 1 := Nat.le_of_dvd hq1 hcard
    exact ⟨hcard, by omega⟩

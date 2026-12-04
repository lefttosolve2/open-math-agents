import OMAReductions.R_oeis_a247938_R1_H2_R1

-- Step oeis-a247938.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a247938.R1.H2.R1
-- Credit: @walterreade

open scoped BigOperators

namespace OMA.P_oeis_a247938_R1_H2_R1_H2

open OMA.S_oeis_a247938

private theorem two_mul_prime_dvd_sub_one {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime)
    (hd : q ∣ 2 ^ p - 1) : 2 * p ∣ q - 1 := by
  have h2p : 1 ≤ (2 : ℕ) ^ p := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    obtain ⟨k, hk⟩ := hd
    have heven : 2 ∣ (2 : ℕ) ^ p := dvd_pow_self 2 hp.ne_zero
    obtain ⟨l, hl⟩ := heven
    omega
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  let : Fact q.Prime := ⟨hq⟩
  have hz : (2 : ZMod q) ^ p = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).2 hd
    rw [Nat.cast_sub h2p, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h
    exact h
  have hk : orderOf (2 : ZMod q) = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hz) with he | he
    · have htwo : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp he
      have h1 : (1 : ZMod q) = 0 := by linear_combination htwo
      exact (one_ne_zero h1).elim
    · exact he
  have hne : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hz
    exact zero_ne_one hz
  have hpdvd : p ∣ q - 1 := by
    have hx := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
    rwa [hk] at hx
  have h2dvd : 2 ∣ q - 1 := by omega
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_two_left]
    exact hp.odd_of_ne_two (by omega)
  exact hcop.mul_dvd_of_dvd_of_dvd h2dvd hpdvd

private theorem geometric (q : ℚ) (hq : 1 < q) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), q ^ j) ≤ q ^ e * (1 + 1 / (q - 1)) := by
  have hpos : 0 < q - 1 := by linarith
  have heq : (∑ j ∈ Finset.range (e + 1), q ^ j) * (q - 1) = q ^ (e + 1) - 1 :=
    geom_sum_mul q (e + 1)
  calc
    _ ≤ q ^ (e + 1) / (q - 1) := by
      apply (le_div_iff₀ hpos).2
      linarith
    _ = q ^ e * (1 + 1 / (q - 1)) := by
      rw [pow_succ]
      field_simp
      ring

private theorem prod_one_add_mul_one_sub_sum_le_one {ι : Type*} (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hxs
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, (1 + x i) :=
      Finset.prod_nonneg (fun i hi => by linarith [hxs i hi])
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hstep : (1 + x a) * (1 - (x a + ∑ i ∈ s, x i)) ≤ 1 - ∑ i ∈ s, x i := by
      nlinarith
    calc
      (1 + x a) * (∏ i ∈ s, (1 + x i)) * (1 - (x a + ∑ i ∈ s, x i))
          = (∏ i ∈ s, (1 + x i)) * ((1 + x a) * (1 - (x a + ∑ i ∈ s, x i))) := by ring
      _ ≤ (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) :=
          mul_le_mul_of_nonneg_left hstep hprod_nonneg
      _ ≤ 1 := ih hxs

private theorem harmonic_pow_two_sub_one (d : ℕ) :
    ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ d - 1), (1 / (i : ℚ)) ≤ (d : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : 1 ≤ (2 : ℕ) ^ d := Nat.one_le_pow d 2 (by decide)
    have hsplit : Finset.Icc 1 (2 ^ (d + 1) - 1) =
        Finset.Icc 1 (2 ^ d - 1) ∪ Finset.Icc (2 ^ d) (2 ^ (d + 1) - 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union]
      have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ d - 1)) (Finset.Icc (2 ^ d) (2 ^ (d + 1) - 1)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj, Nat.cast_succ]
    have hblock : ∑ i ∈ Finset.Icc ((2 : ℕ) ^ d) (2 ^ (d + 1) - 1), (1 / (i : ℚ)) ≤ 1 := by
      have hle : ∑ i ∈ Finset.Icc ((2 : ℕ) ^ d) (2 ^ (d + 1) - 1), (1 / (i : ℚ)) ≤
          ∑ _i ∈ Finset.Icc ((2 : ℕ) ^ d) (2 ^ (d + 1) - 1), (1 / ((2 ^ d : ℕ) : ℚ)) := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Finset.mem_Icc] at hi
        apply one_div_le_one_div_of_le
        · exact_mod_cast (by omega : 0 < 2 ^ d)
        · exact_mod_cast hi.1
      have hcard : (Finset.Icc (2 ^ d) (2 ^ (d + 1) - 1)).card = 2 ^ d := by
        rw [Nat.card_Icc]
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
      have hpos : ((2 ^ d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ d ≠ 0)
      have hone : ((2 ^ d : ℕ) : ℚ) * (1 / ((2 ^ d : ℕ) : ℚ)) = 1 := by field_simp
      linarith
    linarith

private theorem sum_inv_le_harmonic (S : Finset ℕ) (hS : ∀ t ∈ S, 1 ≤ t) :
    ∑ t ∈ S, (1 / (t : ℚ)) ≤ ∑ i ∈ Finset.Icc 1 S.card, (1 / (i : ℚ)) := by
  classical
  set k := S.card
  set I := Finset.Icc 1 k
  have hIcard : I.card = k := by simp [I]
  have hSu : S ∩ I ∪ S \ I = S := by ext x; simp; tauto
  have hIu : I ∩ S ∪ I \ S = I := by ext x; simp; tauto
  have hSsplit : ∑ t ∈ S, (1 / (t : ℚ)) =
      ∑ t ∈ S ∩ I, (1 / (t : ℚ)) + ∑ t ∈ S \ I, (1 / (t : ℚ)) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2), hSu]
  have hIsplit : ∑ i ∈ I, (1 / (i : ℚ)) =
      ∑ i ∈ S ∩ I, (1 / (i : ℚ)) + ∑ i ∈ I \ S, (1 / (i : ℚ)) := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2), hIu]
  rw [hSsplit, hIsplit]
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hk0
    have hIe : I = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hSe, hIe]
  have hcards : (S \ I).card = (I \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff S I
    have h2 := Finset.card_inter_add_card_sdiff I S
    rw [Finset.inter_comm] at h2
    omega
  have hlow : ∑ t ∈ S \ I, (1 / (t : ℚ)) ≤ ((S \ I).card : ℚ) * (1 / (k : ℚ)) := by
    calc
      ∑ t ∈ S \ I, (1 / (t : ℚ)) ≤ ∑ _t ∈ S \ I, (1 / (k : ℚ)) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_sdiff] at ht
        have ht1 := hS t ht.1
        have htk : k < t := by
          by_contra hle
          exact ht.2 (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)
        apply one_div_le_one_div_of_le (by exact_mod_cast hkpos) (by exact_mod_cast (by omega : k ≤ t))
      _ = ((S \ I).card : ℚ) * (1 / (k : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hhigh : ((I \ S).card : ℚ) * (1 / (k : ℚ)) ≤ ∑ i ∈ I \ S, (1 / (i : ℚ)) := by
    calc
      ((I \ S).card : ℚ) * (1 / (k : ℚ)) = ∑ _i ∈ I \ S, (1 / (k : ℚ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I \ S, (1 / (i : ℚ)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_sdiff] at hi
        have hiI := Finset.mem_Icc.mp hi.1
        apply one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < i))
          (by exact_mod_cast hiI.2)
  rw [hcards] at hlow
  linarith [hlow, hhigh]

theorem h2 : OMA.R_oeis_a247938_R1_H2_R1.H2 := by
  intro n _ hp32 hp512
  have hp : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  set p := prime n
  set m : ℕ := 2 ^ p - 1
  have hpow : 1 < (2 : ℕ) ^ p := one_lt_pow₀ (by norm_num) (by omega)
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hdiv : ∀ q ∈ m.primeFactors, 2 * p ∣ q - 1 := fun q hq =>
    two_mul_prime_dvd_sub_one hp (by omega) (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq)
  have hf : ∀ q ∈ m.primeFactors, 2 * p + 1 ≤ q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    obtain ⟨t, ht⟩ := hdiv q hq
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · have := hqp.two_le; omega
      · exact hpos
    have hmul : 2 * p * 1 ≤ 2 * p * t := Nat.mul_le_mul_left (2 * p) ht1
    omega
  have hcard : 6 * m.primeFactors.card ≤ p := by
    have hprod : (64 : ℕ) ^ m.primeFactors.card ≤ ∏ q ∈ m.primeFactors, q := by
      simpa using (Finset.prod_le_prod' (s := m.primeFactors)
        (f := fun _ => (64 : ℕ)) (g := id) fun q hq => by have := hf q hq; dsimp; omega)
    have hle := hprod.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m))
    have hlt : (2 : ℕ) ^ (6 * m.primeFactors.card) < (2 : ℕ) ^ p := by
      rw [pow_mul]
      change (64 : ℕ) ^ m.primeFactors.card < 2 ^ p
      have h := Nat.sub_lt (by positivity : 0 < (2 : ℕ) ^ p) (by decide : 0 < (1 : ℕ))
      exact hle.trans_lt h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hlt |>.le
  let a : ℕ → ℕ := fun q => (q - 1) / (2 * p)
  have ha_eq : ∀ q ∈ m.primeFactors, 2 * p * a q = q - 1 := fun q hq =>
    Nat.mul_div_cancel' (hdiv q hq)
  have ha_pos : ∀ q ∈ m.primeFactors, 1 ≤ a q := by
    intro q hq
    have h1 := hf q hq
    have h2 := ha_eq q hq
    by_contra hlt
    have hz : a q = 0 := by omega
    rw [hz, mul_zero] at h2
    omega
  have ha_inj : Set.InjOn a (m.primeFactors : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    have h1 := ha_eq q1 hq1
    have h2 := ha_eq q2 hq2
    have h1p := (Nat.prime_of_mem_primeFactors hq1).two_le
    have h2p := (Nat.prime_of_mem_primeFactors hq2).two_le
    rw [heq] at h1
    omega
  let S : Finset ℕ := m.primeFactors.image a
  have hScard : S.card = m.primeFactors.card := Finset.card_image_of_injOn ha_inj
  have hSpos : ∀ t ∈ S, 1 ≤ t := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact ha_pos q hq
  let x : ℕ → ℚ := fun q => 1 / ((q : ℚ) - 1)
  have hx_nonneg : ∀ q ∈ m.primeFactors, 0 ≤ x q := by
    intro q hq
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
    have hq1 : 0 < (q : ℚ) - 1 := by linarith
    dsimp [x]
    positivity
  have hsum_eq : ∑ q ∈ m.primeFactors, x q = (1 / (2 * (p : ℚ))) * ∑ t ∈ S, (1 / (t : ℚ)) := by
    rw [Finset.mul_sum, Finset.sum_image ha_inj]
    apply Finset.sum_congr rfl
    intro q hq
    have hqp := (Nat.prime_of_mem_primeFactors hq).two_le
    have hsub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := Nat.cast_sub (by omega)
    have hmul : (q : ℚ) - 1 = 2 * (p : ℚ) * (a q : ℚ) := by
      rw [← hsub, ← ha_eq q hq]
      push_cast
      ring
    dsimp [x]
    rw [hmul]
    ring
  have hsum_le : ∑ q ∈ m.primeFactors, x q ≤ 1 / 20 := by
    rw [hsum_eq]
    have hH := sum_inv_le_harmonic S hSpos
    rw [hScard] at hH
    have hmono : ∀ (k N : ℕ), k ≤ N →
        ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℚ)) ≤ ∑ i ∈ Finset.Icc 1 N, (1 / (i : ℚ)) := by
      intro k N hkN
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Icc_subset_Icc_right hkN
      · intro i _ _; positivity
    have hdiv_bound : (1 / (2 * (p : ℚ))) * ∑ i ∈ Finset.Icc 1 m.primeFactors.card, (1 / (i : ℚ)) ≤ 1 / 20 := by
      by_cases hp42 : p < 42
      · have hk7 : m.primeFactors.card ≤ 2 ^ 3 - 1 := by omega
        have h3 : ∑ i ∈ Finset.Icc 1 m.primeFactors.card, (1 / (i : ℚ)) ≤ 3 :=
          (hmono _ _ hk7).trans (by simpa using harmonic_pow_two_sub_one 3)
        have hpq : (32 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp32
        have h1 : (1 / (2 * (p : ℚ))) * ∑ i ∈ Finset.Icc 1 m.primeFactors.card, (1 / (i : ℚ)) ≤
            (1 / (2 * (p : ℚ))) * 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
        have h2 : (1 / (2 * (p : ℚ))) * 3 ≤ 1 / 20 := by
          rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          linarith
        exact h1.trans h2
      · by_cases hp72 : p < 72
        · have hk15 : m.primeFactors.card ≤ 2 ^ 4 - 1 := by omega
          have h4 : ∑ i ∈ Finset.Icc 1 m.primeFactors.card, (1 / (i : ℚ)) ≤ 4 :=
            (hmono _ _ hk15).trans (by simpa using harmonic_pow_two_sub_one 4)
          have hpq : (42 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 42 ≤ p by omega)
          have h1 : (1 / (2 * (p : ℚ))) * ∑ i ∈ Finset.Icc 1 m.primeFactors.card, (1 / (i : ℚ)) ≤
              (1 / (2 * (p : ℚ))) * 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
          have h2 : (1 / (2 * (p : ℚ))) * 4 ≤ 1 / 20 := by
            rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
            linarith
          exact h1.trans h2
        · have hk127 : m.primeFactors.card ≤ 2 ^ 7 - 1 := by omega
          have h7 : ∑ i ∈ Finset.Icc 1 m.primeFactors.card, (1 / (i : ℚ)) ≤ 7 :=
            (hmono _ _ hk127).trans (by simpa using harmonic_pow_two_sub_one 7)
          have hpq : (72 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 72 ≤ p by omega)
          have h1 : (1 / (2 * (p : ℚ))) * ∑ i ∈ Finset.Icc 1 m.primeFactors.card, (1 / (i : ℚ)) ≤
              (1 / (2 * (p : ℚ))) * 7 := mul_le_mul_of_nonneg_left h7 (by positivity)
          have h2 : (1 / (2 * (p : ℚ))) * 7 ≤ 1 / 20 := by
            rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
            linarith
          exact h1.trans h2
    exact (mul_le_mul_of_nonneg_left hH (by positivity)).trans hdiv_bound
  have hprod_bound : (∏ q ∈ m.primeFactors, (1 + x q)) ≤ 20 / 19 := by
    have h1 := prod_one_add_mul_one_sub_sum_le_one m.primeFactors x hx_nonneg
    have hprod_nonneg : 0 ≤ ∏ q ∈ m.primeFactors, (1 + x q) :=
      Finset.prod_nonneg (fun q hq => by linarith [hx_nonneg q hq])
    have hmul := mul_le_mul_of_nonneg_left
      (show (19 / 20 : ℚ) ≤ 1 - ∑ q ∈ m.primeFactors, x q by linarith) hprod_nonneg
    linarith
  have hsig : (ArithmeticFunction.sigma 1 m : ℚ) ≤ (m : ℚ) * ∏ q ∈ m.primeFactors, (1 + x q) := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    push_cast
    simp only [mul_one]
    calc
      _ ≤ ∏ q ∈ m.primeFactors, (q : ℚ) ^ (m.factorization q) * (1 + x q) := by
        apply Finset.prod_le_prod
        · intro q _; positivity
        intro q hq
        have hq2 : 1 < (q : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt
        exact geometric (q : ℚ) hq2 (m.factorization q)
      _ = (m : ℚ) * ∏ q ∈ m.primeFactors, (1 + x q) := by
        have hprod : (∏ q ∈ m.primeFactors, (q : ℚ) ^ (m.factorization q)) = (m : ℚ) := by
          exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm).symm
        rw [Finset.prod_mul_distrib, hprod]
  have hle : (m : ℚ) ≤ (2 : ℚ) ^ p := by exact_mod_cast (Nat.sub_le (2 ^ p) 1)
  have hs := hsig.trans (mul_le_mul_of_nonneg_left hprod_bound (by positivity : 0 ≤ (m : ℚ)))
  unfold ratio
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℚ) ^ p)).2
  change (ArithmeticFunction.sigma 1 m : ℚ) ≤ _
  have h := mul_le_mul_of_nonneg_right hle (by norm_num : 0 ≤ (20 / 19 : ℚ))
  rw [mul_comm (135 / 128 : ℚ)]
  exact (hs.trans h).trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

end OMA.P_oeis_a247938_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a247938_R1_H2_R1.H2 :=
  OMA.P_oeis_a247938_R1_H2_R1_H2.h2

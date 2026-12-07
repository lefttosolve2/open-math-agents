import OMAReductions.R_oeis_a297844_R1_H1_R1_H1_R1

-- Step oeis-a297844.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a297844.R1.H1.R1.H1.R1
-- Credit: @marsrat
-- H2 := ∀ exponent root : ℕ, 2 ≤ exponent →   31 * root ^ 5 + 1 ≠ 32 ^ (exponent + 1)

namespace OMA.S_oeis_a297844_H2_proof

private def phi5 (x : ℕ) : ℕ := x ^ 4 + x ^ 3 + x ^ 2 + x + 1

private lemma pow5_sub_one_eq_mul {x : ℕ} (hx : 1 ≤ x) :
    (x - 1) * phi5 x = x ^ 5 - 1 := by
  dsimp [phi5]
  zify [hx, Nat.one_le_pow 5 x hx]
  ring

private lemma exists_pow5_of_mul_eq_mul_pow5 {A B M C : ℕ}
    (h : A * B = M * C ^ 5) (hM : A.Coprime M) (hB : A.Coprime B) :
    ∃ a : ℕ, A = a ^ 5 := by
  by_cases hA0 : A = 0
  · exact ⟨0, by simp [hA0]⟩
  by_cases hB0 : B = 0
  · rw [hB0, Nat.coprime_zero_right] at hB
    exact ⟨1, by simp [hB]⟩
  have hM0 : M ≠ 0 := by
    rintro rfl
    simp at h
    rcases h with hA | hB'
    · exact hA0 hA
    · exact hB0 hB'
  have hC0 : C ≠ 0 := by
    rintro rfl
    simp at h
    rcases h with hA | hB'
    · exact hA0 hA
    · exact hB0 hB'
  have hdvd : ∀ p : ℕ, p ∈ A.primeFactors → 5 ∣ A.factorization p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpA : p ∣ A := Nat.dvd_of_mem_primeFactors hp
    have hpB : ¬ p ∣ B := fun hpb => by
      have hp1 : p ∣ A.gcd B := Nat.dvd_gcd hpA hpb
      rw [hB] at hp1
      exact hp_prime.not_dvd_one hp1
    have hpM : ¬ p ∣ M := fun hpm => by
      have hp1 : p ∣ A.gcd M := Nat.dvd_gcd hpA hpm
      rw [hM] at hp1
      exact hp_prime.not_dvd_one hp1
    have hfac := congrArg (fun n => n.factorization p) h
    rw [Nat.factorization_mul hA0 hB0, Nat.factorization_mul hM0 (pow_ne_zero 5 hC0),
      Nat.factorization_pow] at hfac
    have hBp0 : B.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpB
    have hMp0 : M.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpM
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      hBp0, hMp0, add_zero, zero_add] at hfac
    exact ⟨C.factorization p, hfac⟩
  refine ⟨∏ p ∈ A.primeFactors, p ^ (A.factorization p / 5), ?_⟩
  rw [← Finset.prod_pow]
  calc
    A = ∏ p ∈ A.primeFactors, p ^ A.factorization p := (Nat.prod_factorization_pow_eq_self hA0).symm
    _ = ∏ p ∈ A.primeFactors, (p ^ (A.factorization p / 5)) ^ 5 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_mul, Nat.div_mul_cancel (hdvd p hp)]

private lemma pow2_ne_pow5_add_one {w d : ℕ} (hw : 2 ≤ w) :
    2 ^ w - 1 ≠ d ^ 5 := by
  intro heq
  have hd2 : 2 ≤ d := by
    by_contra! hd
    have hw4 : 4 ≤ 2 ^ w := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    have hd1 : d ≤ 1 := by omega
    have hpow : d ^ 5 ≤ 1 := by
      calc d ^ 5 ≤ 1 ^ 5 := Nat.pow_le_pow_left hd1 5
      _ = 1 := by norm_num
    omega
  have h1 : 1 ≤ d := by omega
  let q := d ^ 3 * (d - 1) + d * (d - 1) + 1
  have hfac : (d + 1) * q = 2 ^ w := by
    have hpow : (d + 1) * q = d ^ 5 + 1 := by
      dsimp [q]
      zify [h1]
      ring
    have hw1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    omega
  have hq_odd : Odd q := by
    dsimp [q]
    have heven : Even (d * (d - 1)) := by
      rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (d - 1), by rw [hr]; ring⟩
      · have hsub : d - 1 = 2 * r := by omega
        exact ⟨d * r, by rw [hsub]; ring⟩
    rcases heven with ⟨t, ht⟩
    refine ⟨d ^ 2 * t + t, ?_⟩
    calc d ^ 3 * (d - 1) + d * (d - 1) + 1
        = d ^ 2 * (d * (d - 1)) + d * (d - 1) + 1 := by ring
      _ = d ^ 2 * (t + t) + (t + t) + 1 := by rw [ht]
      _ = 2 * (d ^ 2 * t + t) + 1 := by ring
  have hq_gt : 1 < q := by
    dsimp [q]
    have hge : 1 ≤ d ^ 3 * (d - 1) := Nat.mul_pos (pow_pos (by omega) 3) (by omega)
    omega
  have hq_dvd : q ∣ 2 ^ w := ⟨d + 1, by rw [← hfac]; ring⟩
  have hcop : q.Coprime (2 ^ w) :=
    Nat.Coprime.pow_right w (Nat.coprime_two_right.mpr hq_odd)
  have hq_dvd_one : q ∣ 1 := by
    have hgcd : q ∣ q.gcd (2 ^ w) := Nat.dvd_gcd (dvd_refl q) hq_dvd
    rwa [hcop.gcd_eq_one] at hgcd
  exact absurd (Nat.le_of_dvd (by decide) hq_dvd_one) (by omega)

private lemma pow2_ne_pow5_sub_one {w d : ℕ} (hw : 1 ≤ w) :
    2 ^ w + 1 ≠ d ^ 5 := by
  intro heq
  have hd2 : 2 ≤ d := by
    by_contra! hd
    have hw2 : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    have hd1 : d ≤ 1 := by omega
    have hpow : d ^ 5 ≤ 1 := by
      calc d ^ 5 ≤ 1 ^ 5 := Nat.pow_le_pow_left hd1 5
      _ = 1 := by norm_num
    omega
  have h1 : 1 ≤ d := by omega
  have hfac : (d - 1) * phi5 d = 2 ^ w := by
    rw [pow5_sub_one_eq_mul h1, ← heq, Nat.add_sub_cancel]
  have hd_odd : Odd d := by
    rcases Nat.even_or_odd d with ⟨r, hr⟩ | h_odd
    · have hd_even : 2 ∣ d ^ 5 := by
        rw [hr]
        exact ⟨16 * r ^ 5, by ring⟩
      have h2w_even : 2 ∣ 2 ^ w := dvd_pow_self 2 (by omega)
      omega
    · exact h_odd
  have hphi_odd : Odd (phi5 d) := by
    rcases hd_odd with ⟨r, hr⟩
    dsimp [phi5]
    refine ⟨8 * r ^ 4 + 20 * r ^ 3 + 20 * r ^ 2 + 10 * r + 2, ?_⟩
    rw [hr]
    ring
  have hphi_gt : 1 < phi5 d := by
    dsimp [phi5]
    have hge : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d (by omega)
    omega
  have hphi_dvd : phi5 d ∣ 2 ^ w := ⟨d - 1, by rw [← hfac]; ring⟩
  have hcop : (phi5 d).Coprime (2 ^ w) :=
    Nat.Coprime.pow_right w (Nat.coprime_two_right.mpr hphi_odd)
  have hphi_dvd_one : phi5 d ∣ 1 := by
    have hgcd : phi5 d ∣ (phi5 d).gcd (2 ^ w) := Nat.dvd_gcd (dvd_refl _) hphi_dvd
    rwa [hcop.gcd_eq_one] at hgcd
  exact absurd (Nat.le_of_dvd (by decide) hphi_dvd_one) (by omega)

private lemma dvd_mod_pow2_aux {k m d : ℕ} (hm : 0 < m) (hord : 2 ^ m % d = 1)
    (hsmall : ∀ r : ℕ, r < m → 2 ^ r % d = 1 → r = 0) (hdvd : d ∣ 2 ^ k - 1) (hd1 : 1 < d) :
    m ∣ k := by
  have hk_mod : 2 ^ k % d = 1 := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rcases hdvd with ⟨q, hq⟩
    have h2 : 2 ^ k = d * q + 1 := by omega
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hd1]
  have hrem : 2 ^ (k % m) % d = 1 := by
    have hdecomp : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    calc 2 ^ (k % m) % d
        = (1 ^ (k / m) * 2 ^ (k % m)) % d := by simp
      _ = ((2 ^ m % d) ^ (k / m) * 2 ^ (k % m)) % d := by rw [hord]
      _ = ((2 ^ m % d) ^ (k / m) % d * (2 ^ (k % m) % d)) % d := Nat.mul_mod _ _ d
      _ = ((2 ^ m) ^ (k / m) % d * (2 ^ (k % m) % d)) % d := by rw [← Nat.pow_mod]
      _ = ((2 ^ m) ^ (k / m) * 2 ^ (k % m)) % d := (Nat.mul_mod _ _ d).symm
      _ = (2 ^ (m * (k / m) + k % m)) % d := by rw [pow_add, pow_mul]
      _ = 2 ^ k % d := by rw [← hdecomp]
      _ = 1 := hk_mod
  exact Nat.dvd_of_mod_eq_zero (hsmall (k % m) (Nat.mod_lt k hm) hrem)

private lemma dvd5_of_31_dvd {k : ℕ} (h : 31 ∣ 2 ^ k - 1) : 5 ∣ k :=
  dvd_mod_pow2_aux (by decide) (by decide) (by decide) h (by decide)

private lemma dvd4_of_5_dvd {k : ℕ} (h : 5 ∣ 2 ^ k - 1) : 4 ∣ k :=
  dvd_mod_pow2_aux (by decide) (by decide) (by decide) h (by decide)

private lemma dvd20_of_25_dvd {k : ℕ} (h : 25 ∣ 2 ^ k - 1) : 20 ∣ k :=
  dvd_mod_pow2_aux (by decide) (by decide) (by decide) h (by decide)

private lemma dvd31_of_5_dvd_exp {k : ℕ} (h : 5 ∣ k) : 31 ∣ 2 ^ k - 1 := by
  rcases h with ⟨m, rfl⟩
  rw [pow_mul]
  have : 2 ^ 5 = 32 := by norm_num
  rw [this]
  have h1 : 32 - 1 ∣ 32 ^ m - 1 ^ m := Nat.sub_dvd_pow_sub_pow 32 1 m
  simpa using h1

private lemma dvd5_of_4_dvd_exp {k : ℕ} (h : 4 ∣ k) : 5 ∣ 2 ^ k - 1 := by
  rcases h with ⟨m, rfl⟩
  rw [pow_mul]
  have : 2 ^ 4 = 16 := by norm_num
  rw [this]
  have h1 : 16 - 1 ∣ 16 ^ m - 1 ^ m := Nat.sub_dvd_pow_sub_pow 16 1 m
  exact dvd_trans (by decide : 5 ∣ 15) (by simpa using h1)

private lemma phi5_coprime_sub_one_of_not_dvd5 {x : ℕ} (hx : 1 ≤ x) (h5 : ¬ 5 ∣ x - 1) :
    (x - 1).Coprime (phi5 x) := by
  refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
  have hxmod : (x : ZMod p) = 1 := by
    have : (p : ℤ) ∣ (x : ℤ) - 1 := by exact_mod_cast (by
      rcases hp1 with ⟨q, hq⟩
      exact ⟨q, by omega⟩)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    push_cast at this
    exact sub_eq_zero.mp this
  have hphimod : ((phi5 x : ℕ) : ZMod p) = 5 := by
    dsimp [phi5]
    push_cast
    rw [hxmod]
    norm_num
  have hphi0 : ((phi5 x : ℕ) : ZMod p) = 0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (phi5 x : ℤ) p).mpr (Int.natCast_dvd_natCast.mpr hp2)
  rw [hphi0] at hphimod
  have hp5 : p ∣ 5 := Int.natCast_dvd_natCast.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (5 : ℤ) p).mp (by simpa using hphimod.symm))
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp5 with rfl | rfl
  · exact hp.ne_one rfl
  · exact h5 hp1

private lemma phi5_mod25_of_dvd5 {x : ℕ} (hx : 1 ≤ x) (h5 : 5 ∣ x - 1) :
    ∃ Q : ℕ, phi5 x = 5 * (5 * Q + 1) := by
  rcases h5 with ⟨t, ht⟩
  have hxt : x = 5 * t + 1 := by omega
  refine ⟨25 * t ^ 4 + 25 * t ^ 3 + 10 * t ^ 2 + 2 * t, ?_⟩
  dsimp [phi5]
  rw [hxt]
  ring

private lemma exists_pow_five_mul_not_dvd :
    ∀ k : ℕ, 0 < k → ∃ r u : ℕ, 0 < u ∧ ¬ 5 ∣ u ∧ k = 5 ^ r * u := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h5 : 5 ∣ k
    · rcases h5 with ⟨k', rfl⟩
      have hk' : 0 < k' := by omega
      have hklt : k' < 5 * k' := by omega
      obtain ⟨r, u, hu, hnu, heq⟩ := ih k' hklt hk'
      refine ⟨r + 1, u, hu, hnu, ?_⟩
      rw [heq, pow_succ']
      ring
    · exact ⟨0, k, hk, h5, by simp⟩

private lemma main_by_strong_ind :
    ∀ k : ℕ, 3 ≤ k → ∀ root : ℕ, 31 * root ^ 5 + 1 ≠ 32 ^ k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk root heq
    have hx_ge : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hx1 : 1 ≤ 2 ^ k := by omega
    have hpow32 : (2 ^ k) ^ 5 = 32 ^ k := by
      rw [← pow_mul, Nat.mul_comm k 5, pow_mul]
      norm_num
    have hmain : (2 ^ k - 1) * phi5 (2 ^ k) = 31 * root ^ 5 := by
      rw [pow5_sub_one_eq_mul hx1, hpow32]
      omega
    by_cases h31 : 31 ∣ 2 ^ k - 1
    · have hk5 : 5 ∣ k := dvd5_of_31_dvd h31
      by_cases h5 : 5 ∣ 2 ^ k - 1
      · -- Case 2b: 31 | 2^k - 1 and 5 | 2^k - 1
        have hk4 : 4 ∣ k := dvd4_of_5_dvd h5
        obtain ⟨r, u, hu_pos, hu_not5, hk_eq⟩ := exists_pow_five_mul_not_dvd k (by omega)
        have hu4 : 4 ∣ u := by
          have hcop45 : Nat.Coprime 4 (5 ^ r) := Nat.Coprime.pow_right r (by decide)
          rw [hk_eq] at hk4
          exact hcop45.dvd_of_dvd_mul_left hk4
        have hu_ge4 : 4 ≤ u := Nat.le_of_dvd hu_pos hu4
        have hxu5 : 5 ∣ 2 ^ u - 1 := dvd5_of_4_dvd_exp hu4
        have hxu25 : ¬ 25 ∣ 2 ^ u - 1 := fun h25 => hu_not5 (dvd_trans (by decide : 5 ∣ 20) (dvd20_of_25_dvd h25))
        have hxu31 : ¬ 31 ∣ 2 ^ u - 1 := fun h31u => hu_not5 (dvd5_of_31_dvd h31u)
        rcases hxu5 with ⟨y, hy⟩
        have hy_not5 : ¬ 5 ∣ y := fun hy5 => hxu25 (by
          rcases hy5 with ⟨q, rfl⟩
          exact ⟨q, by omega⟩)
        have hy_not31 : ¬ 31 ∣ y := fun hy31 => hxu31 (dvd_trans hy31 ⟨5, by omega⟩)
        let N := 5 ^ (r + 1)
        let x := 2 ^ u
        have hxN_eq : x ^ N = 32 ^ k := by
          dsimp [x, N]
          have hexp : u * 5 ^ (r + 1) = 5 * k := by
            rw [hk_eq, pow_succ']
            ring
          calc (2 ^ u) ^ 5 ^ (r + 1)
              = 2 ^ (u * 5 ^ (r + 1)) := by rw [← pow_mul]
            _ = 2 ^ (5 * k) := by rw [hexp]
            _ = (2 ^ 5) ^ k := by rw [pow_mul]
            _ = 32 ^ k := by norm_num
        have hx1_ge : 1 ≤ x := Nat.one_le_pow u 2 (by decide)
        have hgeom : (x - 1) * (∑ i ∈ Finset.range N, x ^ i) = x ^ N - 1 := by
          rw [Nat.mul_comm]
          exact geom_sum_mul_of_one_le hx1_ge N
        have hy_prod : y * (5 * ∑ i ∈ Finset.range N, x ^ i) = 31 * root ^ 5 := by
          calc y * (5 * ∑ i ∈ Finset.range N, x ^ i)
              = (5 * y) * ∑ i ∈ Finset.range N, x ^ i := by ring
            _ = (x - 1) * ∑ i ∈ Finset.range N, x ^ i := by rw [← hy]
            _ = x ^ N - 1 := hgeom
            _ = 32 ^ k - 1 := by rw [hxN_eq]
            _ = 31 * root ^ 5 := by omega
        have hy_cop31 : y.Coprime 31 :=
          Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hy_not31)
        have hy_copS : y.Coprime (5 * ∑ i ∈ Finset.range N, x ^ i) := by
          refine Nat.coprime_of_dvd fun p hp hpy hpS => ?_
          have hp_ne5 : p ≠ 5 := fun hpeq => hy_not5 (hpeq ▸ hpy)
          have hp_not5 : ¬ p ∣ 5 := fun h => by
            rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h with rfl | rfl
            · exact hp.ne_one rfl
            · exact hp_ne5 rfl
          have hp_sum : p ∣ ∑ i ∈ Finset.range N, x ^ i :=
            (hp.dvd_mul.mp hpS).resolve_left hp_not5
          have hxmod : (x : ZMod p) = 1 := by
            have hpx : p ∣ x - 1 := dvd_trans hpy ⟨5, by rw [hy]; ring⟩
            have : (p : ℤ) ∣ (x : ℤ) - 1 := by exact_mod_cast (by
              rcases hpx with ⟨q, hq⟩
              exact ⟨q, by omega⟩)
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
            push_cast at this
            exact sub_eq_zero.mp this
          have hsum_mod : ((∑ i ∈ Finset.range N, x ^ i : ℕ) : ZMod p) = (N : ZMod p) := by
            push_cast
            simp [hxmod]
          have hsum0 : ((∑ i ∈ Finset.range N, x ^ i : ℕ) : ZMod p) = 0 := by
            simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd
              ((∑ i ∈ Finset.range N, x ^ i : ℕ) : ℤ) p).mpr (Int.natCast_dvd_natCast.mpr hp_sum)
          rw [hsum0] at hsum_mod
          have hpN : p ∣ N := Int.natCast_dvd_natCast.mp
            ((ZMod.intCast_zmod_eq_zero_iff_dvd (N : ℤ) p).mp (by simpa using hsum_mod.symm))
          have hp5 : p ∣ 5 := hp.dvd_of_dvd_pow hpN
          rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp5 with rfl | rfl
          · exact hp.ne_one rfl
          · exact hp_ne5 rfl
        obtain ⟨c, hc⟩ := exists_pow5_of_mul_eq_mul_pow5 hy_prod hy_cop31 hy_copS
        rcases hu4 with ⟨w, hw⟩
        have hw1 : 1 ≤ w := by omega
        have h2w_split : (2 ^ (2 * w) - 1) * (2 ^ (2 * w) + 1) = 5 * c ^ 5 := by
          have h1 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow (2 * w) 2 (by decide)
          have hsq : 2 ^ u = (2 ^ (2 * w)) ^ 2 := by
            rw [hw, show 4 * w = 2 * w * 2 by ring, pow_mul]
          have hmul : (2 ^ (2 * w) - 1) * (2 ^ (2 * w) + 1) = x - 1 := by
            dsimp [x]
            rw [hsq]
            have h1sq : 1 ≤ (2 ^ (2 * w)) ^ 2 := Nat.one_le_pow 2 _ (by omega)
            zify [h1, h1sq]
            ring
          rw [hmul, hy, hc]
        have h2w_cop : (2 ^ (2 * w) - 1).Coprime (2 ^ (2 * w) + 1) := by
          refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
          have h1 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow (2 * w) 2 (by decide)
          have hp_dvd2 : p ∣ 2 := by
            have : (2 ^ (2 * w) + 1) - (2 ^ (2 * w) - 1) = 2 := by omega
            rw [← this]
            exact Nat.dvd_sub hp2 hp1
          rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd2 with rfl | rfl
          · exact hp.ne_one rfl
          · have h2w_even : 2 ∣ 2 ^ (2 * w) := dvd_pow_self 2 (by omega)
            rcases hp1 with ⟨q, hq⟩
            omega
        by_cases h5a : 5 ∣ 2 ^ (2 * w) - 1
        · have h5b : ¬ 5 ∣ 2 ^ (2 * w) + 1 := fun h5b => by
            have h1 : 5 ∣ (2 ^ (2 * w) - 1).gcd (2 ^ (2 * w) + 1) := Nat.dvd_gcd h5a h5b
            rw [h2w_cop] at h1
            omega
          have hcop5 : (2 ^ (2 * w) + 1).Coprime 5 :=
            Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5b)
          have hmul' : (2 ^ (2 * w) + 1) * (2 ^ (2 * w) - 1) = 5 * c ^ 5 := by
            rw [mul_comm]; exact h2w_split
          obtain ⟨d, hd⟩ := exists_pow5_of_mul_eq_mul_pow5 hmul' hcop5 h2w_cop.symm
          exact pow2_ne_pow5_sub_one (w := 2 * w) (by omega) hd
        · have hcop5 : (2 ^ (2 * w) - 1).Coprime 5 :=
            Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5a)
          obtain ⟨d, hd⟩ := exists_pow5_of_mul_eq_mul_pow5 h2w_split hcop5 h2w_cop
          exact pow2_ne_pow5_add_one (w := 2 * w) (by omega) hd
      · -- Case 2a: 31 | 2^k - 1 and ¬ 5 | 2^k - 1
        rcases h31 with ⟨b, hb⟩
        have hb_mul : b * phi5 (2 ^ k) = 1 * root ^ 5 := by
          have : 31 * (b * phi5 (2 ^ k)) = 31 * root ^ 5 := by
            calc 31 * (b * phi5 (2 ^ k)) = (31 * b) * phi5 (2 ^ k) := by ring
              _ = (2 ^ k - 1) * phi5 (2 ^ k) := by rw [← hb]
              _ = 31 * root ^ 5 := hmain
          omega
        have hcop_b : b.Coprime (phi5 (2 ^ k)) := by
          have hcop_all := phi5_coprime_sub_one_of_not_dvd5 hx1 h5
          rw [hb] at hcop_all
          exact (Nat.coprime_mul_iff_left.mp hcop_all).2
        obtain ⟨c, hc⟩ := exists_pow5_of_mul_eq_mul_pow5 hb_mul (Nat.coprime_one_right b) hcop_b
        rcases hk5 with ⟨m, hm_eq⟩
        have hm1 : 1 ≤ m := by omega
        have h32m : 31 * c ^ 5 + 1 = 32 ^ m := by
          have hpow : 2 ^ k = 32 ^ m := by
            rw [hm_eq, pow_mul]
            norm_num
          have : 2 ^ k - 1 = 31 * c ^ 5 := by rw [hb, hc]
          omega
        rcases lt_trichotomy m 2 with hm_lt2 | rfl | hm_gt2
        · have hm_eq1 : m = 1 := by omega
          have hk_eq5 : k = 5 := by omega
          subst hk_eq5
          have hbound : root ^ 5 = 1082401 := by omega
          have h16 : 16 ^ 5 < root ^ 5 := by rw [hbound]; norm_num
          have h17 : root ^ 5 < 17 ^ 5 := by rw [hbound]; norm_num
          have : 16 < root := by
            by_contra! hle
            have : root ^ 5 ≤ 16 ^ 5 := Nat.pow_le_pow_left hle 5
            omega
          have : root < 17 := by
            by_contra! hge
            have : 17 ^ 5 ≤ root ^ 5 := Nat.pow_le_pow_left hge 5
            omega
          omega
        · have hbound : c ^ 5 = 33 := by norm_num at h32m; omega
          have h2 : 2 ^ 5 < c ^ 5 := by rw [hbound]; norm_num
          have h3 : c ^ 5 < 3 ^ 5 := by rw [hbound]; norm_num
          have : 2 < c := by
            by_contra! hle
            have : c ^ 5 ≤ 2 ^ 5 := Nat.pow_le_pow_left hle 5
            omega
          have : c < 3 := by
            by_contra! hge
            have : 3 ^ 5 ≤ c ^ 5 := Nat.pow_le_pow_left hge 5
            omega
          omega
        · have hm_lt_k : m < k := by omega
          exact ih m hm_lt_k hm_gt2 c h32m
    · -- Case 1: ¬ 31 | 2^k - 1
      by_cases h5 : 5 ∣ 2 ^ k - 1
      · -- Case 1b: ¬ 31 | 2^k - 1 and 5 | 2^k - 1
        obtain ⟨Q, hQ⟩ := phi5_mod25_of_dvd5 hx1 h5
        have h5_root : 5 ∣ root := by
          have hd5 : 5 ∣ 31 * root ^ 5 := by
            rw [← hmain]
            exact dvd_mul_of_dvd_left h5 _
          have hcop5_31 : Nat.Coprime 5 31 := by decide
          have hd5' : 5 ∣ root ^ 5 := hcop5_31.dvd_of_dvd_mul_left hd5
          exact (by decide : Nat.Prime 5).dvd_of_dvd_pow hd5'
        have h3125 : 3125 ∣ 31 * root ^ 5 := by
          rcases h5_root with ⟨s, rfl⟩
          refine ⟨31 * s ^ 5, ?_⟩
          ring
        rw [← hmain, hQ] at h3125
        have h625 : 625 ∣ (2 ^ k - 1) * (5 * Q + 1) := by
          rcases h3125 with ⟨q, hq⟩
          have hmul5 : 5 * ((2 ^ k - 1) * (5 * Q + 1)) = 5 * (625 * q) := by
            calc 5 * ((2 ^ k - 1) * (5 * Q + 1))
                = (2 ^ k - 1) * (5 * (5 * Q + 1)) := by ring
              _ = 3125 * q := hq
              _ = 5 * (625 * q) := by ring
          exact ⟨q, Nat.eq_of_mul_eq_mul_left (by decide) hmul5⟩
        have h25 : 25 ∣ (2 ^ k - 1) * (5 * Q + 1) := dvd_trans (by decide : 25 ∣ 625) h625
        have hcop25 : Nat.Coprime 25 (5 * Q + 1) := by
          refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
          have hp5 : p ∣ 5 := hp.dvd_of_dvd_pow (dvd_trans hp1 (by decide : 25 ∣ 5 ^ 2))
          rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hp5 with rfl | rfl
          · exact hp.ne_one rfl
          · rcases hp2 with ⟨q, hq⟩
            omega
        have hk25 : 25 ∣ 2 ^ k - 1 := hcop25.dvd_of_dvd_mul_right h25
        have hk20 : 20 ∣ k := dvd20_of_25_dvd hk25
        have hk5 : 5 ∣ k := dvd_trans (by decide : 5 ∣ 20) hk20
        exact h31 (dvd31_of_5_dvd_exp hk5)
      · -- Case 1a: ¬ 31 | 2^k - 1 and ¬ 5 | 2^k - 1
        have hcop31 : (2 ^ k - 1).Coprime 31 :=
          Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h31)
        have hcop_phi : (2 ^ k - 1).Coprime (phi5 (2 ^ k)) :=
          phi5_coprime_sub_one_of_not_dvd5 hx1 h5
        obtain ⟨a, ha⟩ := exists_pow5_of_mul_eq_mul_pow5 hmain hcop31 hcop_phi
        exact pow2_ne_pow5_add_one (w := k) (by omega) ha

end OMA.S_oeis_a297844_H2_proof

theorem OMA.solution : OMA.R_oeis_a297844_R1_H1_R1_H1_R1.H2 := by
  intro exponent root hexp
  exact OMA.S_oeis_a297844_H2_proof.main_by_strong_ind (exponent + 1) (by omega) root

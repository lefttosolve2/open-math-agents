import OMAStatements.S_oeis_a122270

/-!
Adams' theorem (1878) in the case needed here: for a prime p ≥ 5 and k ≥ 1, p^k divides the
numerator of B_(2 p^k). Proof: with m = p^(k+1) and n = 2 p^k, Faulhaber's formula gives
B_n m = S - (terms of p-adic norm at most p^-(2k+1)), where S is the sum of j^n for j < m; the
p-adic bound on the terms uses the von Staudt-Clausen theorem. Multiplication by 2 permutes the
residues mod m and x = y mod p^(k+1) implies x^n = y^n mod p^(2k+1), so (2^n - 1) S is divisible
by p^(2k+1); as 2^n = 4 mod p, p does not divide 2^n - 1, so p^(2k+1) divides S. Hence the
p-adic norm of B_n is at most p^-k.
-/

namespace OMA.A122270Proof

open Finset

theorem lift_step {p m : ℕ} (_hp : p.Prime) {a b : ℤ} (hm : 1 ≤ m) (h : (p : ℤ) ^ m ∣ a - b) :
    (p : ℤ) ^ (m + 1) ∣ a ^ p - b ^ p := by
  have h1 : (p : ℤ) ∣ a - b := (dvd_pow_self (p : ℤ) (by omega)).trans h
  rw [← geom_sum₂_mul, pow_succ']
  refine mul_dvd_mul ?_ h
  have hab : ((a : ZMod p)) = (b : ZMod p) := by
    rw [← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hab, geom_sum₂_self]
  simp

theorem lift {p : ℕ} (hp : p.Prime) {a b : ℤ} {r : ℕ} (hr : 1 ≤ r) (h : (p : ℤ) ^ r ∣ a - b) :
    ∀ k : ℕ, (p : ℤ) ^ (r + k) ∣ a ^ (p ^ k) - b ^ (p ^ k) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := lift_step hp (m := r + k) (a := a ^ (p ^ k)) (b := b ^ (p ^ k)) (by omega) ih
    rw [← pow_mul, ← pow_mul, ← pow_succ] at this
    rwa [show r + (k + 1) = r + k + 1 by omega]

theorem sum_dvd {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ℤ) ^ (2 * k + 1) ∣ ∑ j ∈ range (p ^ (k + 1)), (j : ℤ) ^ (2 * p ^ k) := by
  set m := p ^ (k + 1) with hm
  set n := 2 * p ^ k with hn
  have hmpos : 0 < m := pow_pos hp.pos _
  have hcop : Nat.gcd m 2 = 1 := by
    have : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
    exact Nat.Coprime.pow_left _ this
  have hinj : Set.InjOn (fun j => (2 * j) % m) (range m : Set ℕ) := by
    intro j hj j' hj' hjj
    simp only [coe_range, Set.mem_Iio] at hj hj'
    have h1 : 2 * j ≡ 2 * j' [MOD m] := hjj
    have h2 := Nat.ModEq.cancel_left_of_coprime hcop h1
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2
  have hmaps : Set.MapsTo (fun j => (2 * j) % m) (range m : Set ℕ) (range m : Set ℕ) := by
    intro j _
    simp [Nat.mod_lt _ hmpos]
  have hbij : ∑ j ∈ range m, (((2 * j) % m : ℕ) : ℤ) ^ n = ∑ j ∈ range m, (j : ℤ) ^ n := by
    apply Finset.sum_nbij (fun j => (2 * j) % m)
    · intro j hj
      exact hmaps hj
    · exact hinj
    · exact Finset.surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl
    · intro j _
      rfl
  have hcong : ∀ j : ℕ, (p : ℤ) ^ (2 * k + 1) ∣
      ((2 * j : ℕ) : ℤ) ^ n - (((2 * j) % m : ℕ) : ℤ) ^ n := by
    intro j
    have h1 : (p : ℤ) ^ (k + 1) ∣ ((2 * j : ℕ) : ℤ) - (((2 * j) % m : ℕ) : ℤ) := by
      have := Nat.modEq_iff_dvd.mp (Nat.mod_modEq (2 * j) m)
      rw [hm] at this
      push_cast at this ⊢
      exact this
    have h2 := lift hp (by omega : 1 ≤ k + 1) h1 k
    rw [show k + 1 + k = 2 * k + 1 by ring] at h2
    have h3 : ((2 * j : ℕ) : ℤ) ^ (p ^ k) - (((2 * j) % m : ℕ) : ℤ) ^ (p ^ k) ∣
        ((2 * j : ℕ) : ℤ) ^ n - (((2 * j) % m : ℕ) : ℤ) ^ n := by
      rw [hn, show 2 * p ^ k = p ^ k * 2 by ring, pow_mul, pow_mul]
      exact sub_dvd_pow_sub_pow _ _ 2
    exact h2.trans h3
  have hsum : (p : ℤ) ^ (2 * k + 1) ∣
      ∑ j ∈ range m, (((2 * j : ℕ) : ℤ) ^ n - (((2 * j) % m : ℕ) : ℤ) ^ n) :=
    Finset.dvd_sum (fun j _ => hcong j)
  rw [Finset.sum_sub_distrib, hbij] at hsum
  have h2s : ∑ j ∈ range m, ((2 * j : ℕ) : ℤ) ^ n = 2 ^ n * ∑ j ∈ range m, (j : ℤ) ^ n := by
    rw [Finset.mul_sum]
    push_cast
    simp [mul_pow]
  rw [h2s, ← sub_one_mul] at hsum
  have hnd : ¬ (p : ℤ) ∣ 2 ^ n - 1 := by
    intro hd
    have h0 : ((2 ^ n - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    haveI := Fact.mk hp
    push_cast at h0
    rw [hn, pow_mul, ZMod.pow_card_pow] at h0
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h0
    have h4 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have := Nat.le_of_dvd (by norm_num) h4
    omega
  exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ hnd hsum

theorem norm_bern_le {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (i : ℕ) :
    padicNorm p (bernoulli i) ≤ p := by
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen j
    have h2 : bernoulli (j + j) = (z : ℚ) - ∑ q ∈ range (2 * j + 2) with q.Prime ∧ (q - 1) ∣ 2 * j,
        (1 : ℚ) / q := by
      rw [show j + j = 2 * j by ring]
      linarith [hz]
    rw [h2]
    refine le_trans padicNorm.sub (max_le ((padicNorm.of_int z).trans hp1) ?_)
    refine padicNorm.sum_le' (fun q hq => ?_) (by positivity)
    simp only [Finset.mem_filter] at hq
    have hq' := hq.2.1
    rw [padicNorm.div, padicNorm.one]
    by_cases hqp : q = p
    · subst hqp
      rw [padicNorm.padicNorm_p_of_prime]
      simp
    · have : padicNorm p q = 1 := (padicNorm.nat_eq_one_iff q).mpr
        (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq').mp h).symm)
      rw [this]
      simpa using hp1
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h2 : padicNorm p ((2 : ℕ) : ℚ) = 1 := (padicNorm.nat_eq_one_iff 2).mpr (by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h
        exact hp2 this)
      simp only [Nat.cast_ofNat] at h2
      simp only [mul_zero, zero_add, bernoulli_one]
      rw [padicNorm.div, padicNorm.neg, padicNorm.one, h2]
      simpa using hp1
    · rw [bernoulli_eq_zero_of_odd ⟨j, rfl⟩ (by omega), padicNorm.zero]
      positivity

theorem main_bound {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    padicNorm p (bernoulli (2 * p ^ k)) ≤ ((p : ℚ)⁻¹) ^ k := by
  haveI := Fact.mk hp
  set n := 2 * p ^ k with hn
  set m := p ^ (k + 1) with hm
  set x : ℚ := (p : ℚ)⁻¹ with hx
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hx0 : 0 ≤ x := by positivity
  have hx0' : 0 < x := by positivity
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  have hF := sum_range_pow m n
  rw [Finset.sum_range_succ] at hF
  have hlast : bernoulli n * ((n + 1).choose n : ℕ) * (m : ℚ) ^ (n + 1 - n) / (n + 1) =
      bernoulli n * m := by
    rw [Nat.choose_succ_self_right, show n + 1 - n = 1 by omega, pow_one]
    push_cast
    field_simp
  rw [hlast] at hF
  have hBm : bernoulli n * m = (∑ j ∈ range m, (j : ℚ) ^ n) -
      ∑ i ∈ range n, bernoulli i * ((n + 1).choose i) * (m : ℚ) ^ (n + 1 - i) / (n + 1) := by
    linarith
  have hS : padicNorm p (∑ j ∈ range m, (j : ℚ) ^ n) ≤ x ^ (2 * k + 1) := by
    have hd := sum_dvd (k := k) hp hp5
    have h1 : ((p ^ (2 * k + 1) : ℕ) : ℤ) ∣ ∑ j ∈ range m, (j : ℤ) ^ n := by
      push_cast
      exact hd
    have h2 := padicNorm.dvd_iff_norm_le.mp h1
    push_cast at h2
    rw [hx, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact h2
  have hpn : padicNorm p ((n : ℚ) + 1) = 1 := by
    have h1 : ¬ p ∣ n + 1 := by
      intro h
      have hpn : p ∣ n := Dvd.dvd.mul_left (dvd_pow_self p hk.ne') 2
      have := (Nat.dvd_add_right hpn).mp h
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    have := (padicNorm.nat_eq_one_iff (n + 1)).mpr h1
    push_cast at this
    exact this
  have hT : ∀ i ∈ range n, padicNorm p (bernoulli i * ((n + 1).choose i) *
      (m : ℚ) ^ (n + 1 - i) / (n + 1)) ≤ x ^ (2 * k + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [padicNorm.div, padicNorm.mul, padicNorm.mul, hpn, div_one]
    have hB := norm_bern_le (p := p) (by omega) i
    have hC : padicNorm p (((n + 1).choose i : ℕ) : ℚ) ≤ 1 := padicNorm.of_nat _
    have hM : padicNorm p ((m : ℚ) ^ (n + 1 - i)) = x ^ ((k + 1) * (n + 1 - i)) := by
      rw [IsAbsoluteValue.abv_pow (padicNorm p), hm]
      push_cast
      rw [IsAbsoluteValue.abv_pow (padicNorm p), padicNorm.padicNorm_p_of_prime, ← pow_mul]
    rw [hM]
    have hE : 2 * k + 2 ≤ (k + 1) * (n + 1 - i) := by
      have : 2 ≤ n + 1 - i := by omega
      nlinarith
    calc padicNorm p (bernoulli i) * padicNorm p (((n + 1).choose i : ℕ) : ℚ) *
          x ^ ((k + 1) * (n + 1 - i))
        ≤ p * 1 * x ^ (2 * k + 2) := by
          apply mul_le_mul (mul_le_mul hB hC (padicNorm.nonneg _) (by positivity))
            (pow_le_pow_of_le_one hx0 hx1 hE) (by positivity) (by positivity)
      _ = x ^ (2 * k + 1) := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, pow_succ, hx]
          field_simp
  have hmn : padicNorm p ((m : ℚ)) = x ^ (k + 1) := by
    rw [hm]
    push_cast
    rw [IsAbsoluteValue.abv_pow (padicNorm p), padicNorm.padicNorm_p_of_prime]
  have hfin : padicNorm p (bernoulli n * m) ≤ x ^ (2 * k + 1) := by
    rw [hBm]
    exact le_trans padicNorm.sub (max_le hS (padicNorm.sum_le' hT (by positivity)))
  rw [padicNorm.mul, hmn] at hfin
  have hxk : x ^ (2 * k + 1) = x ^ k * x ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    ring
  rw [hxk] at hfin
  exact le_of_mul_le_mul_right hfin (by positivity)

end OMA.A122270Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a122270.main := by
  intro p k hreg hp3 hk
  have hp : p.Prime := hreg.1
  haveI := Fact.mk hp
  have hp4 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have hb := OMA.A122270Proof.main_bound hp (by omega) hk
  rw [inv_pow, ← zpow_natCast, ← zpow_neg] at hb
  set q := bernoulli (2 * p ^ k) with hq
  have hqd : padicNorm p q = padicNorm p q.num / padicNorm p q.den := by
    rw [← padicNorm.div]
    congr 1
    exact (Rat.num_div_den q).symm
  have hden : ¬ p ∣ q.den := by
    intro hd
    have hnum : ¬ (p : ℤ) ∣ q.num := by
      intro hn
      have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.mp hn
      have hc : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
      have := Nat.dvd_gcd h1 hd
      rw [hc] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    rw [(padicNorm.int_eq_one_iff _).mpr hnum] at hqd
    have hlt : padicNorm p q.den < 1 := (padicNorm.nat_lt_one_iff _).mpr hd
    have hpos : 0 < padicNorm p q.den := by
      have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      exact lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero this).symm
    have hgt : 1 < padicNorm p q := by
      rw [hqd]
      rw [lt_div_iff₀ hpos]
      simpa using hlt
    have hle1 : (p : ℚ) ^ (-(k : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.one_lt.le) (by omega)
    linarith
  rw [(padicNorm.nat_eq_one_iff _).mpr hden, div_one] at hqd
  rw [hqd] at hb
  have := padicNorm.dvd_iff_norm_le.mpr hb
  push_cast at this
  exact this

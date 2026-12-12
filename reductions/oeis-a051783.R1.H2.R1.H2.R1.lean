import OMAReductions.R_oeis_a051783_R1_H2_R1

/-
A composite candidate has a prime divisor q ≡ 5 (mod 24) with
complement 24a+1, and every prime power p^r dividing the candidate
must divide 2^(p-1)-1. The order modulo q divides 4a, so q is at most
2^(2a)+1 and the complement exceeds 12k+1. Only five of the ten
initial classes of k modulo 60 survive. The remaining tests in H1 and H2
are imposed on the cofactor 24a+1.
-/

namespace OMA.R_oeis_a051783_R1_H2_R1_H2_R1

open OMA.S_oeis_a051783


lemma n_residue {k : ℕ} (hk : k % 6 = 3) : n k % 24 = 5 := by
  unfold n
  have h : 3 ^ (2 * (k / 2)) % 8 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have h8 : 3 ^ k % 8 = 3 := by
    rw [show k = 2 * (k / 2) + 1 by omega, pow_succ, Nat.mul_mod, h]
  have h3 : 3 ^ k % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  omega

lemma neg_one {k d : ℕ} (hd : d ∣ n k)
    (he : 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k]) :
    (2 : ZMod d) ^ ((n k - 1) / 2) = -1 := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd hd)
  have hpos : 1 ≤ n k := by unfold n; exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
  rw [Nat.cast_sub hpos, (ZMod.natCast_eq_zero_iff _ _).mpr hd] at h
  push_cast at h
  simpa using h

/-- Every prime factor is 1 or 5 modulo 24. The Euler condition makes
-1 a square. Since k is odd, -2 and 3 have the same square class. -/
lemma prime_residue {k p : ℕ} (hk : k % 6 = 3)
    (he : 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k])
    (hp : p.Prime) (hd : p ∣ n k) : p % 24 = 1 ∨ p % 24 = 5 := by
  have hn := n_residue hk
  have hp2 : p ≠ 2 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd hd; omega
  have hp3 : p ≠ 3 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd hd; omega
  have hpodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    rw [← neg_one hd he]
    exact (show Even ((n k - 1) / 2) from Nat.even_iff.mpr (by omega)).isSquare_pow _
  have h4 : p % 4 = 1 := by
    have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega
  have hz : (3 : ZMod p) ^ k = -2 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    unfold n at h
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have h30 : (3 : ZMod p) ≠ 0 := by
    simpa using ZMod.prime_ne_zero p 3 hp3
  have hiff : IsSquare (-2 : ZMod p) ↔ IsSquare (3 : ZMod p) := by
    rw [← hz]
    refine ⟨fun h => ?_, fun h => h.pow k⟩
    have hsq' := h.div ((show Even (k - 1) from Nat.even_iff.mpr (by omega)).isSquare_pow 3)
    have hc : (3 : ZMod p) ^ k / 3 ^ (k-1) = 3 := by
      apply (div_eq_iff (pow_ne_zero _ h30)).mpr
      rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ k by omega)]
    rwa [hc] at hsq'
  have hqr := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (q := 3) (by decide)
  norm_num only [Nat.cast_ofNat] at hqr
  have hm : p % 3 ≠ 0 := by
    intro h
    exact hp3 (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) |>.resolve_left
      (by decide) |>.symm)
  have h3 : IsSquare (p : ZMod 3) ↔ p % 3 = 1 := by
    rw [← ZMod.natCast_mod p 3]
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h
    · simp [h]
    · rw [h]
      norm_num [ZMod.exists_sq_eq_two_iff (p := 3) (by decide)]
  rw [ZMod.exists_sq_eq_neg_two_iff hp2, hqr, h3] at hiff
  rcases (show p % 8 = 1 ∨ p % 8 = 5 by omega) with h8 | h8
  · have := hiff.mp (.inl h8)
    omega
  · have : p % 3 ≠ 1 := fun h => by have := hiff.mpr h; omega
    omega

/-- The residue restriction is multiplicatively closed and so holds for
every divisor, including those having repeated prime factors. -/
lemma divisor_residue {k : ℕ} (hk : k % 6 = 3)
    (he : 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k]) :
    ∀ d : ℕ, d ∣ n k → d % 24 = 1 ∨ d % 24 = 5 := by
  apply induction_on_primes
  · intro hd
    have hz := zero_dvd_iff.mp hd
    have := n_residue hk
    omega
  · intro _
    exact .inl rfl
  intro p a hp ih hd
  have ha := ih (dvd_trans (dvd_mul_left a p) hd)
  have hr := prime_residue hk he hp (dvd_trans (dvd_mul_right p a) hd)
  rw [Nat.mul_mod]
  rcases hr with hr | hr <;> rcases ha with ha | ha <;> rw [hr, ha] <;> decide

lemma prime_two_mod_three : ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  apply induction_on_primes
  · omega
  · omega
  intro p a hp ih hm
  by_cases hr : p % 3 = 2
  · exact ⟨p, hp, dvd_mul_right p a, hr⟩
  rw [Nat.mul_mod] at hm
  have h1 : p % 3 = 1 := by
    by_contra h
    rw [show p % 3 = 0 by omega, zero_mul] at hm
    omega
  rw [h1, one_mul, Nat.mod_mod] at hm
  obtain ⟨q,hq,hd,h3⟩ := ih hm
  exact ⟨q,hq,hd.trans (dvd_mul_left a p),h3⟩

/-- For a prime q = 5 (mod 24) and complementary factor 24a+1, the
base-2 order divides 4a. This is six times smaller than the naive 24a. -/
lemma short_power {k q a : ℕ} (hk : k % 6 = 3)
    (he : 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k])
    (hq : q.Prime) (hr : q % 24 = 5) (hf : n k = (24*a+1)*q) :
    (2 : ZMod q) ^ (4*a) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hn := n_residue hk
  have hq1 : 1 ≤ q := by omega
  have h₂ : (2 : ZMod q) ≠ 0 := by
    simpa using ZMod.prime_ne_zero q 2 (by omega)
  have hp := ZMod.pow_card_sub_one_eq_one h₂
  have hd : q ∣ n k := by rw [hf]; exact dvd_mul_left q (24*a+1)
  have hpow : (2 : ZMod q) ^ (n k - 1) = 1 := by
    have h := neg_one hd he
    calc
      _ = ((2 : ZMod q) ^ ((n k - 1) / 2)) ^ 2 := by rw [← pow_mul]; congr 1; omega
      _ = 1 := by rw [h]; norm_num
  have h24 : (2 : ZMod q) ^ (24*a) = 1 := by
    have hq' : n k - 1 = 24*a + (q-1)*(24*a+1) := by
      rw [Nat.sub_mul, one_mul]
      have h : 24*a+1 ≤ q*(24*a+1) := Nat.le_mul_of_pos_left _ hq1
      rw [mul_comm q] at h ⊢
      omega
    rw [hq', pow_add, pow_mul (2 : ZMod q) (q-1), hp, one_pow, mul_one] at hpow
    exact hpow
  have hd' : (q-1)*a = 4*a + 24*a*(q/24) := by
    rw [show q-1 = 4 + 24*(q/24) by omega]
    ring
  have h := congrArg (fun z : ZMod q => z ^ a) hp
  change ((2 : ZMod q) ^ (q-1)) ^ a = 1 ^ a at h
  rw [← pow_mul, hd', pow_add, pow_mul (2 : ZMod q) (24*a), h24, one_pow, mul_one, one_pow] at h
  exact h

lemma short_bound {q a : ℕ} (hq : q.Prime) (ha : 0 < a)
    (h : (2 : ZMod q) ^ (4*a) = 1) : q ≤ 2 ^ (2*a) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hsq : (((2 ^ (2*a) : ℕ) : ZMod q)) ^ 2 = 1 := by
    push_cast
    rwa [← pow_mul, show 2*a*2 = 4*a by omega]
  rcases sq_eq_one_iff.mp hsq with he | he
  · have hp : 1 < (2 : ℕ) ^ (2*a) := one_lt_pow₀ (by decide) (by omega)
    by_contra! hq'
    have hm := (ZMod.natCast_eq_natCast_iff (2^(2*a)) 1 q).mp (by simpa using he)
    change 2 ^ (2*a) % q = 1 % q at hm
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
    omega
  · have hd : q ∣ 2 ^ (2*a) + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add, he, Nat.cast_one, neg_add_cancel]
    exact Nat.le_of_dvd (Nat.succ_pos _) hd

/-- A repeated factor requires a Wieferich prime. In fact the same
congruence holds to the full multiplicity with which p divides n. -/
lemma prime_power {k p r : ℕ} (hk : k % 6 = 3)
    (he : 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k])
    (hp : p.Prime) (hd : p ^ (r+1) ∣ n k) :
    (2 : ZMod (p ^ (r+1))) ^ (p-1) = 1 := by
  have hn := n_residue hk
  have hpd := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero r)) hd
  have hp2 : p ≠ 2 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd hpd; omega
  have hc : Nat.Coprime 2 (p ^ (r+1)) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_right _
  have hpow : (2 : ZMod (p ^ (r+1))) ^ (n k - 1) = 1 := by
    calc
      _ = ((2 : ZMod (p ^ (r+1))) ^ ((n k - 1) / 2)) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      _ = 1 := by rw [neg_one hd he]; norm_num
  have hφ := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
  rw [Nat.totient_prime_pow_succ hp] at hφ
  push_cast at hφ
  have hdiv : p ^ r * (p-1) ∣ n k * (p-1) :=
    mul_dvd_mul ((pow_dvd_pow p (Nat.le_succ r)).trans hd) (dvd_refl _)
  have hfull : (2 : ZMod (p ^ (r+1))) ^ (n k * (p-1)) = 1 := by
    obtain ⟨b,hb⟩ := hdiv
    rw [hb, pow_mul, hφ, one_pow]
  have hsplit : n k * (p-1) = (n k - 1) * (p-1) + (p-1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rw [hsplit, pow_add (2 : ZMod (p ^ (r+1))) ((n k - 1) * (p-1)),
    pow_mul (2 : ZMod (p ^ (r+1))) (n k - 1), hpow, one_pow, one_mul] at hfull
  exact hfull

lemma fixed_factor {k m r d : ℕ} (h : k % m = r)
    (hd : 1 < d) (h₁ : 3 ^ m % d = 1) (h₂ : (3 ^ r + 2) % d = 0) : d ∣ n k := by
  have hpow : (3 ^ m) ^ (k / m) % d = 1 := by
    rw [Nat.pow_mod, h₁, one_pow, Nat.mod_eq_of_lt hd]
  apply Nat.dvd_of_mod_eq_zero
  unfold n
  rw [← Nat.div_add_mod k m, h, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, hpow, one_mul,
    ← Nat.add_mod, Nat.mod_add_mod, h₂]

/-- The forbidden factors 31 and 11 remove two classes modulo 30.
The prime-power obstruction at 25 removes one more class modulo 60. -/
lemma sieve {k : ℕ} (hk : k % 6 = 3)
    (he : 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k]) :
    k % 60 = 3 ∨ k % 60 = 15 ∨ k % 60 = 21 ∨ k % 60 = 45 ∨ k % 60 = 51 := by
  have h₁ : k % 30 ≠ 9 := by
    intro h
    have := divisor_residue hk he 31 (fixed_factor h (by decide) (by decide) (by decide))
    omega
  have h₂ : k % 30 ≠ 27 := by
    intro h
    have := divisor_residue hk he 11 (fixed_factor h (by decide) (by decide) (by decide))
    omega
  have h₃ : k % 60 ≠ 33 := by
    intro h
    have hd : 5^(1+1) ∣ n k := fixed_factor h (by decide) (by decide) (by decide)
    have hp := prime_power hk he (p := 5) (r := 1) (by decide) hd
    exact absurd hp (by decide)
  omega

lemma exponential_bound {k : ℕ} (hk : 15 ≤ k) : (12*k+1)*(2^k+1) < 3^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    calc
      _ ≤ (12*(k+1)+1)*(2*(2^k+1)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = (2*(12*(k+1)+1))*(2^k+1) := by ring
      _ ≤ (3*(12*k+1))*(2^k+1) := Nat.mul_le_mul_right _ (by omega)
      _ = ((12*k+1)*(2^k+1))*3 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

lemma five_iff (k : ℕ) : 5 ∣ n k ↔ k % 4 = 1 := by
  have hpow : (3 ^ 4) ^ (k / 4) % 5 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold n
  have hm : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod _ _).symm
  rw [show 3 ^ k = 3 ^ (4 * (k / 4) + k % 4) by rw [← hm]]
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, hpow, one_mul]
  have hlt := Nat.mod_lt k (show 0 < 4 by decide)
  interval_cases (k % 4) <;> decide

/-- With q=5 a prime cofactor A would give 2^4=1 modulo A,
by comparing the two exponents 5A-1 and 5(A-1). -/
lemma five_composite {a : ℕ} (ha : 0 < a)
    (ht : (2 : ZMod (24*a+1)) ^ (12*a*5 + (5-1)/2) = -1) :
    ¬ (24*a+1).Prime := by
  intro hp
  have : Fact (24*a+1).Prime := ⟨hp⟩
  have h₂ : (2 : ZMod (24*a+1)) ≠ 0 := by
    simpa using ZMod.prime_ne_zero (24*a+1) 2 (by omega)
  have hf := ZMod.pow_card_sub_one_eq_one h₂
  have h4 : (2 : ZMod (24*a+1)) ^ 4 = 1 := by
    have h : ((2 : ZMod (24*a+1)) ^ (12*a*5 + (5-1)/2)) ^ 2 = 1 := by
      rw [ht]; norm_num
    rw [← pow_mul, show (12*a*5 + (5-1)/2)*2 = (24*a+1-1)*5+4 by omega,
      pow_add, pow_mul, hf, one_pow, one_mul] at h
    exact h
  have hm := (ZMod.natCast_eq_natCast_iff (2^4) 1 (24*a+1)).mp (by
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; exact h4)
  change 16 % (24*a+1) = 1 % (24*a+1) at hm
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
  omega

/-- The two classes with 5 dividing n. The complementary factor is
composite, is coprime to 5, and must itself pass the indicated test. -/
def H1 : Prop :=
  ∀ k a : ℕ, 15 ≤ k → (k % 60 = 21 ∨ k % 60 = 45) →
    n k = (24*a+1)*5 → k < 2*a → ¬ (24*a+1).Prime → ¬ 5 ∣ 24*a+1 →
    (∀ d : ℕ, d ∣ n k → d % 24 = 1 ∨ d % 24 = 5) →
    (∀ p r : ℕ, p.Prime → p ^ (r+1) ∣ n k → (2 : ZMod (p ^ (r+1))) ^ (p-1) = 1) →
    (2 : ZMod (24*a+1)) ^ (60*a + 2) ≠ -1

/-- In the other three classes a prime q ≥ 29 is removed.
Its complementary factor must exceed 12k+1. -/
def H2 : Prop :=
  ∀ k a q : ℕ, 15 ≤ k → (k % 60 = 3 ∨ k % 60 = 15 ∨ k % 60 = 51) →
    n k = (24*a + 1)*q → q.Prime → q % 24 = 5 → 29 ≤ q → k < 2*a → q ≤ 2^(2*a) + 1 →
    (2 : ZMod q) ^ (4*a) = 1 →
    (∀ d : ℕ, d ∣ n k → d % 24 = 1 ∨ d % 24 = 5) →
    (∀ p r : ℕ, p.Prime → p ^ (r+1) ∣ n k → (2 : ZMod (p ^ (r+1))) ^ (p-1) = 1) →
    (2 : ZMod (24*a + 1)) ^ (12*a*q + (q-1)/2) ≠ -1

theorem main : H1 → H2 → OMA.R_oeis_a051783_R1_H2_R1.H2 := by
  intro h₁ h₂ k hk he
  have hs := sieve hk he
  by_cases h3 : k = 3
  · subst k
    norm_num [n]
  have hk15 : 15 ≤ k := by omega
  have hn := n_residue hk
  obtain ⟨q,hq,hd,hq3,hpick⟩ :
      ∃ q : ℕ, q.Prime ∧ q ∣ n k ∧ q % 3 = 2 ∧ (5 ∣ n k → q = 5) := by
    by_cases h5 : 5 ∣ n k
    · exact ⟨5, by decide, h5, rfl, fun _ => rfl⟩
    obtain ⟨q,hq,hd,hq3⟩ := prime_two_mod_three (n k) (by omega)
    exact ⟨q,hq,hd,hq3,fun h => (h5 h).elim⟩
  have hr : q % 24 = 5 := by
    have := prime_residue hk he hq hd
    omega
  obtain ⟨A,hA⟩ := hd
  rw [mul_comm] at hA
  by_cases ha : A = 1
  · rw [ha, one_mul] at hA
    rwa [hA]
  have hA1 : A % 24 = 1 := by
    have := divisor_residue hk he A (by rw [hA]; exact dvd_mul_right _ _)
    rw [hA, Nat.mul_mod, hr] at hn
    rcases this with h' | h'
    · exact h'
    · rw [h'] at hn
      omega
  let a := A / 24
  have hA' : A = 24*a + 1 := by unfold a; omega
  have ha' : 0 < a := by omega
  rw [hA'] at hA
  have hp := short_power hk he hq hr hA
  have hb := short_bound hq ha' hp
  have hka : k < 2*a := by
    by_contra! hle
    have h₁ : n k ≤ (12*k+1)*(2^k+1) := by
      rw [hA]
      exact Nat.mul_le_mul (by omega) (hb.trans
        (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hle) _))
    have h₂ := h₁.trans_lt (exponential_bound hk15)
    unfold n at h₂
    exact (Nat.le_add_right _ 2).not_gt h₂
  have heq : (n k - 1)/2 = 12*a*q + (q-1)/2 := by
    rw [hA, add_mul, one_mul, mul_assoc]
    rw [mul_assoc 12]
    omega
  have ht : (2 : ZMod (24*a+1)) ^ (12*a*q + (q-1)/2) = -1 := by
    rw [← heq]
    exact neg_one (by rw [hA]; exact dvd_mul_right _ _) he
  exfalso
  by_cases h5 : 5 ∣ n k
  · have hpick' := hpick h5
    subst q
    have hc := five_composite ha' ht
    have hnd : ¬ 5 ∣ 24*a+1 := by
      intro hd'
      have hd25 : 5 ^ (1+1) ∣ n k := by
        rw [hA]
        exact mul_dvd_mul hd' (dvd_refl _)
      exact absurd (prime_power hk he (p := 5) (r := 1) (by decide) hd25) (by decide)
    have h4 := (five_iff k).mp h5
    apply h₁ k a hk15 (by omega) hA hka hc hnd (divisor_residue hk he)
      (fun _ _ => prime_power hk he)
    rwa [show 60*a+2 = 12*a*5+(5-1)/2 by omega]
  · have h4 : k % 4 ≠ 1 := fun h => h5 ((five_iff k).mpr h)
    have hq5 : q ≠ 5 := by
      rintro rfl
      apply h5
      rw [hA]
      exact dvd_mul_left _ _
    exact h₂ k a q hk15 (by omega) hA hq hr (by omega) hka hb hp (divisor_residue hk he)
      (fun _ _ => prime_power hk he) ht

end OMA.R_oeis_a051783_R1_H2_R1_H2_R1


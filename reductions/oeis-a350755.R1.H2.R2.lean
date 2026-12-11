import OMAReductions.R_oeis_a350755_R1

/-!
Gupta's Kaprekar prime conjecture, OEIS A350755, composite split widths.
https://oeis.org/A350755

If M = 10^m - 1 = p*s and p = 1 + s*k with k positive, then s^2 < M < p^2.
Every positive divisor A of M with A^2 ≤ M divides s. In particular
M = s + k*s^2 is congruent to s modulo A^2, so M mod A^2 is at most s.

For m = 5*q*t, q in {7,11,13}, take x = 10^t and
A = (x^q - 1)(1 + x + x^2 + x^3 + x^4).
Polynomial division gives M = A^2 Q + A B, with 0 < B < A and
A B > x^((5*q+1)/2) for x ≥ 10. This contradicts the remainder bound.
All polynomial certificates below are identities over the integers.
For each strict positivity check write the difference as U + (x - 10)V.
Both polynomials have nonnegative coefficients, and U is nonzero.
One can generate these identities from the constant term upwards by
borrowing one unit of x^(i+1) for every ten units missing at degree i.
-/

namespace OMA.R_oeis_a350755_R1_H2_R2

theorem remainder_bound {p s k A M : ℤ} (hp : Prime p) (hs : 0 < s)
    (hk : 0 < k) (hM : M = p*s) (he : p = 1+s*k)
    (ha : 0 < A) (hd : A ∣ M) (hle : A^2 ≤ M) :
    (M % A^2)^2 < M := by
  have hsp : s < p := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hs.le]
  have pp : 0 < p := by omega
  have hsM : s^2 < M := by nlinarith [mul_lt_mul_of_pos_right hsp hs]
  have hMp : M < p^2 := by nlinarith [mul_lt_mul_of_pos_left hsp pp]
  have hap := (sq_lt_sq₀ ha.le pp.le).mp (hle.trans_lt hMp)
  obtain ⟨b,hb⟩ := hd
  have hd' : p ∣ A*b := ⟨s,hb.symm.trans hM⟩
  have hpb := (hp.dvd_or_dvd hd').resolve_left (fun h => hap.not_ge (Int.le_of_dvd ha h))
  obtain ⟨c,hc⟩ := hpb
  have hsc : s = A*c := by
    apply mul_left_cancel₀ pp.ne'
    rw [← hM,hb,hc]
    ring
  have hmod : M % A^2 = s % A^2 := by
    have id : M = s + A^2 * (c^2*k) := by rw [hM,he,hsc]; ring
    rw [id,Int.add_mul_emod_self_left]
  have lo := Int.emod_nonneg M (pow_ne_zero 2 ha.ne')
  have hi : M % A^2 ≤ s := by
    rw [hmod,Int.emod_def]
    exact sub_le_self _ (mul_nonneg (sq_nonneg A) (Int.ediv_nonneg hs.le (sq_nonneg A)))
  exact lt_of_le_of_lt ((sq_le_sq₀ lo hs.le).mpr hi) hsM

private theorem obstruction {x p s k : ℤ} {d e : ℕ} (hx : 10 ≤ x)
    (hp : Prime p) (hs : 0 < s) (hk : 0 < k) (hM : x^d - 1 = p*s)
    (he : p = 1+s*k) (hd : d ≤ e+e)
    (A Q B : ℤ) (ha : 0 < A) (hq : 0 < Q) (hb : B < A)
    (hr : x^e < A*B) (hid : x^d - 1 = A^2 * Q + A*B) : False := by
  have hx' : 1 ≤ x := by omega
  have hpos : 0 ≤ x^e := pow_nonneg (by omega) _
  have hr0 := hpos.trans hr.le
  have hdv : A ∣ x^d - 1 := ⟨A*Q+B,by rw [hid]; ring⟩
  have hle : A^2 ≤ x^d - 1 := by
    rw [hid]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (sq_nonneg A) (by omega)) hr0
  have small := remainder_bound hp hs hk hM he ha hdv hle
  have mod : (x^d - 1) % A^2 = A*B := by
    rw [hid,add_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hr0]
    simpa only [pow_two] using mul_lt_mul_of_pos_left hb ha
  rw [mod] at small
  have big : x^d ≤ (A*B)^2 := calc
    x^d ≤ x^(e+e) := pow_le_pow_right₀ hx' hd
    _ = (x^e)^2 := by rw [pow_add,pow_two]
    _ ≤ (A*B)^2 := (sq_le_sq₀ hpos hr0).mpr hr.le
  omega

set_option maxHeartbeats 4000000 in
theorem block35 {p s k : ℤ} (x : ℤ) (hx : 10 ≤ x) (hp : Prime p)
    (hs : 0 < s) (hk : 0 < k) (hM : x^35 - 1 = p*s) (he : p = 1+s*k) : False := by
  have h0 : 0 < x := by omega
  have h10 : 0 ≤ x - 10 := by omega
  let A := x^11 + x^10 + x^9 + x^8 + x^7 - x^4 - x^3 - x^2 - x - 1
  let Q := x^13 - 2*x^12 + x^11 + 2*x^8 - 4*x^7 + 4*x^6 - 4*x^5 + 2*x^4 + 3*x^3 - 6*x^2 + 7*x - 8
  let B := 7*x^10 + 5*x^9 + 10*x^7 - 2*x^6 + 3*x^5 - 2*x^4 - 4*x^3 - 7*x^2 - 2*x - 7
  apply obstruction hx hp hs hk hM he (e := 18) (by decide) A Q B
  · rw [show A = (x^11 + x^10 + x^9 + x^8 + 9*x^6 + 9*x^5 + 8*x^4 + 8*x^3 + 8*x^2 + 8*x + 9) + (x -
        10) * (x^6 + x^5 + x^4 + x^3 + x^2 + x + 1) by
      dsimp [A]
      ring]
    positivity
  · rw [show Q = (8*x^12 + x^11 + x^8 + 6*x^7 + 3*x^6 + 6*x^5 + 2*x^4 + 2*x^3 + 4*x^2 + 6*x + 2) +
        (x - 10) * (x^12 + x^7 + x^5 + x^2 + 1) by
      dsimp [Q]
      ring]
    positivity
  · rw [← sub_pos]
    rw [show A - B = (3*x^10 + 6*x^9 + x^7 + x^6 + 7*x^5 + x^4 + 3*x^3 + 6*x^2 + x + 6) + (x -
        10) * (x^10 + x^9 + x^7 + x^5) by
      dsimp [A, B]
      ring]
    positivity
  · rw [← sub_pos]
    rw [show A*B - x^18 = (7*x^21 + 12*x^20 + 12*x^19 + 21*x^18 + 20*x^17 + 16*x^16 + 8*x^15 +
        5*x^14 + 3*x^13 + x^12 + x^11 + 6*x^10 + 6*x^9 + 8*x^7 + 12*x^6 + 12*x^5 + 22*x^4 + 20*x^3 +
        16*x^2 + 9*x + 7) + (x - 10) * (x^14 + 3*x^13 + 3*x^12 + 5*x^11 + 5*x^10 + 4*x^9 + 2*x^8 +
        2*x^7) by
      dsimp [A, B]
      ring]
    positivity
  · dsimp [A, Q, B]
    ring

set_option maxHeartbeats 4000000 in
theorem block55 {p s k : ℤ} (x : ℤ) (hx : 10 ≤ x) (hp : Prime p)
    (hs : 0 < s) (hk : 0 < k) (hM : x^55 - 1 = p*s) (he : p = 1+s*k) : False := by
  have h0 : 0 < x := by omega
  have h10 : 0 ≤ x - 10 := by omega
  let A := x^15 + x^14 + x^13 + x^12 + x^11 - x^4 - x^3 - x^2 - x - 1
  let Q := x^25 - 2*x^24 + x^23 + 2*x^20 - 4*x^19 + 2*x^18 + 3*x^15 - 4*x^14 - x^13 + 2*x^12 +
        4*x^10 - 4*x^9 - 4*x^8 + 4*x^7 + 5*x^5 - 4*x^4 - 4*x^3 + 3*x + 5
  let B := x^15 - 3*x^14 - 7*x^13 - 11*x^12 - 5*x^11 + x^10 + x^9 + x^8 + x^7 - 4*x^6 + x^5 + 4*x^3 +
        8*x^2 + 7*x + 6
  apply obstruction hx hp hs hk hM he (e := 28) (by decide) A Q B
  · rw [show A = (x^15 + x^14 + x^13 + x^12 + 9*x^10 + 9*x^9 + 9*x^8 + 9*x^7 + 9*x^6 + 9*x^5 +
        8*x^4 + 8*x^3 + 8*x^2 + 8*x + 9) + (x - 10) * (x^10 + x^9 + x^8 + x^7 + x^6 + x^5 + x^4 +
        x^3 + x^2 + x + 1) by
      dsimp [A]
      ring]
    positivity
  · rw [show Q = (8*x^24 + x^23 + x^20 + 6*x^19 + 2*x^18 + 2*x^15 + 5*x^14 + 9*x^13 + 2*x^12 +
        3*x^10 + 5*x^9 + 6*x^8 + 4*x^7 + 4*x^5 + 5*x^4 + 6*x^3 + 3*x + 5) + (x - 10) * (x^24 + x^19 +
        x^14 + x^13 + x^9 + x^8 + x^4 + x^3) by
      dsimp [Q]
      ring]
    positivity
  · rw [← sub_pos]
    rw [show A - B = (4*x^14 + 8*x^13 + 12*x^12 + 5*x^11 + 8*x^10 + 8*x^9 + 8*x^8 + 9*x^7 + 3*x^6 +
        8*x^5 + 8*x^4 + 4*x^3 + x + 3) + (x - 10) * (x^10 + x^9 + x^8 + x^7 + x^5 + x^4 + x^3 + x^2 +
        x + 1) by
      dsimp [A, B]
      ring]
    positivity
  · rw [← sub_pos]
    rw [show A*B - x^28 = (6*x^29 + 7*x^28 + 7*x^27 + 2*x^26 + 2*x^25 + 7*x^24 + 6*x^23 + 8*x^22 +
        9*x^21 + 9*x^20 + 8*x^19 + 4*x^18 + 18*x^17 + 40*x^16 + 50*x^15 + 50*x^14 + 42*x^13 +
        26*x^12 + 7*x^11 + 6*x^7 + 8*x^6 + 7*x^5 + 2*x^4 + 2*x^3 + 7*x^2 + 6*x + 4) + (x -
        10) * (x^29 + 2*x^28 + 3*x^27 + 3*x^26 + 3*x^25 + 3*x^24 + 2*x^23 + x^22 + x^21 + x^20 +
        x^19 + x^7 + 2*x^6 + 3*x^5 + 3*x^4 + 3*x^3 + 3*x^2 + 2*x + 1) by
      dsimp [A, B]
      ring]
    positivity
  · dsimp [A, Q, B]
    ring

set_option maxHeartbeats 4000000 in
theorem block65 {p s k : ℤ} (x : ℤ) (hx : 10 ≤ x) (hp : Prime p)
    (hs : 0 < s) (hk : 0 < k) (hM : x^65 - 1 = p*s) (he : p = 1+s*k) : False := by
  have h0 : 0 < x := by omega
  have h10 : 0 ≤ x - 10 := by omega
  let A := x^17 + x^16 + x^15 + x^14 + x^13 - x^4 - x^3 - x^2 - x - 1
  let Q := x^31 - 2*x^30 + x^29 + 2*x^26 - 4*x^25 + 2*x^24 + 3*x^21 - 6*x^20 + 3*x^19 + 2*x^18 -
        4*x^17 + 6*x^16 - 8*x^15 + 4*x^14 + 4*x^13 - 8*x^12 + 9*x^11 - 10*x^10 + 5*x^9 + 6*x^8 -
        12*x^7 + 12*x^6 - 9*x^5 + 11*x^3 - 16*x^2 + 15*x - 9
  let B := x^17 - 4*x^16 + 12*x^15 - 8*x^14 + 10*x^13 + 2*x^12 - 3*x^11 + 2*x^10 + 2*x^9 - 3*x^8 +
        2*x^7 - 3*x^6 + 2*x^5 + x^4 + x^3 - 10*x^2 + 5*x - 8
  apply obstruction hx hp hs hk hM he (e := 33) (by decide) A Q B
  · rw [show A = (x^17 + x^16 + x^15 + x^14 + 9*x^12 + 9*x^11 + 9*x^10 + 9*x^9 + 9*x^8 + 9*x^7 +
        9*x^6 + 9*x^5 + 8*x^4 + 8*x^3 + 8*x^2 + 8*x + 9) + (x - 10) * (x^12 + x^11 + x^10 + x^9 +
        x^8 + x^7 + x^6 + x^5 + x^4 + x^3 + x^2 + x + 1) by
      dsimp [A]
      ring]
    positivity
  · rw [show Q = (8*x^30 + x^29 + x^26 + 6*x^25 + 2*x^24 + 2*x^21 + 4*x^20 + 3*x^19 + x^18 + 6*x^17 +
        5*x^16 + 2*x^15 + 4*x^14 + 3*x^13 + 2*x^12 + 8*x^11 + 5*x^9 + 4*x^8 + 8*x^7 + 11*x^6 + x^5 +
        9*x^3 + 4*x^2 + 14*x + 1) + (x - 10) * (x^30 + x^25 + x^20 + x^17 + x^15 + x^12 + x^10 +
        2*x^7 + x^5 + 2*x^2 + 1) by
      dsimp [Q]
      ring]
    positivity
  · rw [← sub_pos]
    rw [show A - B = (3*x^16 + 9*x^15 + 8*x^14 + 8*x^12 + 2*x^11 + 7*x^10 + 8*x^9 + 2*x^8 + 8*x^7 +
        2*x^6 + 7*x^5 + 7*x^4 + 8*x^3 + 8*x^2 + 4*x + 7) + (x - 10) * (2*x^15 + x^13 + x^12 + x^10 +
        x^9 + x^7 + x^5 + x^4 + x^3 + x) by
      dsimp [A, B]
      ring]
    positivity
  · rw [← sub_pos]
    rw [show A*B - x^33 = (6*x^33 + 9*x^32 + x^31 + 11*x^30 + 12*x^29 + 13*x^28 + 3*x^27 + 12*x^26 +
        9*x^25 + 9*x^24 + 9*x^23 + 9*x^22 + 8*x^21 + 4*x^20 + x^19 + 5*x^18 + 5*x^17 + 3*x^16 +
        3*x^15 + x^14 + 9*x^13 + 7*x^7 + 9*x^6 + x^5 + 11*x^4 + 12*x^3 + 13*x^2 + 3*x + 8) + (x -
        10) * (x^33 + x^25 + x^24 + x^23 + x^22 + x^21 + 2*x^19 + x^18 + 3*x^17 + 3*x^16 + 3*x^15 +
        x^14 + 3*x^13 + x^7) by
      dsimp [A, B]
      ring]
    positivity
  · dsimp [A, Q, B]
    ring

/-- Remaining widths with no factor 5. -/
def H1 : Prop := ∀ m p s k : ℕ, 1 < m → ¬m.Prime → ¬2∣m → ¬3∣m → ¬5∣m →
    p.Prime → 9∣s → 9<s → 0<k → 10^m=1+p*s → p=1+s*k →
    (∀ A : ℤ, 0 < A → A ∣ (10 : ℤ)^m - 1 → A^2 ≤ (10 : ℤ)^m - 1 →
      (((10 : ℤ)^m - 1) % A^2)^2 < (10 : ℤ)^m - 1) → False

/-- Remaining multiples of 5, with factors 7, 11 and 13 excluded. -/
def H2 : Prop := ∀ m p s k : ℕ, 1 < m → ¬m.Prime → ¬2∣m → ¬3∣m → 5∣m →
    ¬7∣m → ¬11∣m → ¬13∣m → p.Prime → 9∣s → 9<s → 0<k →
    10^m=1+p*s → p=1+s*k →
    (∀ A : ℤ, 0 < A → A ∣ (10 : ℤ)^m - 1 → A^2 ≤ (10 : ℤ)^m - 1 →
      (((10 : ℤ)^m - 1) % A^2)^2 < (10 : ℤ)^m - 1) → False

theorem main : H1 → H2 → OMA.R_oeis_a350755_R1.H2 := by
  intro h1 h2 m p s k hm hc hn2 hn3 hp hn9 hs hk hM he
  have test : ∀ A : ℤ, 0 < A → A ∣ (10 : ℤ)^m - 1 → A^2 ≤ (10 : ℤ)^m - 1 →
      (((10 : ℤ)^m - 1) % A^2)^2 < (10 : ℤ)^m - 1 := by
    intro A ha hd hle
    have eq : (10 : ℤ)^m = 1+(p : ℤ)*s := by exact_mod_cast hM
    exact remainder_bound (s := s) (k := k) (Nat.prime_iff_prime_int.mp hp)
      (by omega) (by omega) (by omega) (by exact_mod_cast he) ha hd hle
  by_cases h5 : 5 ∣ m
  · have exclude (d : ℕ) (hd : d ∣ m)
        (bad : ∀ x : ℤ, 10 ≤ x → Prime (p : ℤ) → 0 < (s : ℤ) → 0 < (k : ℤ) →
          x^d - 1 = (p : ℤ)*s → (p : ℤ) = 1+(s : ℤ)*k → False) : False := by
      obtain ⟨t,rfl⟩ := hd
      have ht : 1 ≤ t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
      apply bad (10^t) (by simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 10) ht)
        (Nat.prime_iff_prime_int.mp hp) (by omega) (by omega)
      · have eq : (10 : ℤ)^(d*t) = 1+(p : ℤ)*s := by exact_mod_cast hM
        rw [mul_comm d t,pow_mul] at eq
        omega
      · exact_mod_cast he
    apply h2 m p s k hm hc hn2 hn3 h5 _ _ _ hp hn9 hs hk hM he test
    · intro h7
      exact exclude 35 ((show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd h5 h7) block35
    · intro h11
      exact exclude 55 ((show Nat.Coprime 5 11 by decide).mul_dvd_of_dvd_of_dvd h5 h11) block55
    · intro h13
      exact exclude 65 ((show Nat.Coprime 5 13 by decide).mul_dvd_of_dvd_of_dvd h5 h13) block65
  · exact h1 m p s k hm hc hn2 hn3 h5 hp hn9 hs hk hM he test

end OMA.R_oeis_a350755_R1_H2_R2

import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1

-- Credit: @Cylonyx

/-!
The first-order cofactor term gives a congruence modulo the full linear
factor. Since the cofactor base is a unit, it also gives a square root
of the product of that base and the repeated prime in the residue ring.
When the output exponent divides the repeated prime minus one, the
repeated prime itself is a power of that exponent in the same ring.
The reverse prime order also makes each summand base smaller than the
output base, yielding a bound on the square of the product of the bases.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H3_R1

private theorem first_order (x d : ℤ) (n : ℕ) :
    ∃ R : ℤ, (x + d) ^ (n + 1) = x ^ (n + 1) + (n + 1 : ℕ) * x ^ n * d + d ^ 2 * R := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨(n + 1 : ℕ) * x ^ n + (x + d) * R, ?_⟩
      rw [pow_succ (x + d) (n + 1), hR, pow_succ x (n + 1), pow_succ x n]
      push_cast
      ring

private theorem sum_dvd_pow_add_pow {u v p : ℕ} (hp : Odd p) :
    u + v ∣ u ^ p + v ^ p := by
  have hz : ((u + v : ℕ) : ℤ) ∣ (u : ℤ) ^ p - (-(v : ℤ)) ^ p := by
    simpa [Int.natCast_add, sub_neg_eq_add] using
      sub_dvd_pow_sub_pow (u : ℤ) (-(v : ℤ)) p
  rw [hp.neg_pow, sub_neg_eq_add] at hz
  exact_mod_cast hz

private theorem base_product_bound {u v C p r : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hC : 0 < C) (hr : 6 ≤ r) (hrp : r ≤ p)
    (he : u ^ p + v ^ p = C ^ r) : (u * v * C) ^ 2 < C ^ r := by
  have hle : C ^ r ≤ C ^ p := Nat.pow_le_pow_right hC hrp
  have huPow : u ^ p < C ^ r := by
    have := pow_pos hv p
    omega
  have hvPow : v ^ p < C ^ r := by
    have := pow_pos hu p
    omega
  have hp0 : p ≠ 0 := by omega
  have huC := (Nat.pow_lt_pow_iff_left hp0).mp (huPow.trans_le hle)
  have hvC := (Nat.pow_lt_pow_iff_left hp0).mp (hvPow.trans_le hle)
  have hprod : u * v * C < C ^ 3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt huC hvC) hC
  calc
    (u * v * C) ^ 2 < (C ^ 3) ^ 2 := Nat.pow_lt_pow_left hprod (by decide)
    _ = C ^ 6 := by rw [← pow_mul]
    _ ≤ C ^ r := Nat.pow_le_pow_right hC hr

private theorem cofactor_mod_sum {u v p Q : ℕ} (hp : Odd p) (hd : 0 < u + v)
    (he : (u ^ p + v ^ p) / (u + v) = Q) : Q ≡ p * v ^ (p - 1) [MOD u + v] := by
  have hdvd := sum_dvd_pow_add_pow (u := u) (v := v) hp
  have hm : (u + v) * Q = u ^ p + v ^ p := by
    simpa only [he] using (Nat.mul_div_cancel' hdvd)
  let d : ℤ := (u : ℤ) + v
  have hd0 : d ≠ 0 := by dsimp [d]; exact_mod_cast hd.ne'
  have hprod : d * (Q : ℤ) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
    dsimp [d]
    exact_mod_cast hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.pos.ne'
  have hnEven : Even n := by
    obtain ⟨k, hk⟩ := hp
    exact ⟨k, by omega⟩
  obtain ⟨R, hR⟩ := first_order (-(v : ℤ)) d n
  have hu : -(v : ℤ) + d = u := by dsimp [d]; ring
  rw [hu, hp.neg_pow, hnEven.neg_pow] at hR
  change (u : ℤ) ^ (n + 1) = -(v : ℤ) ^ (n + 1) +
    (n + 1 : ℕ) * (v : ℤ) ^ n * d + d ^ 2 * R at hR
  change d * (Q : ℤ) = (u : ℤ) ^ (n + 1) + (v : ℤ) ^ (n + 1) at hprod
  have hcoef : (Q : ℤ) = (n + 1 : ℕ) * (v : ℤ) ^ n + d * R := by
    apply mul_left_cancel₀ hd0
    linear_combination hprod + hR
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨-R, ?_⟩
  push_cast
  change (n + 1 : ℕ) * (v : ℤ) ^ n - (Q : ℤ) = d * -R
  linear_combination -hcoef

private theorem square_from_cofactor {m v p r t : ℕ} (hp : Odd p) (hr : Odd r)
    (ht : t.Coprime m) (hmod : t ^ r ≡ p * v ^ (p - 1) [MOD m]) :
    ∃ z : ZMod m, z ^ 2 = (p : ZMod m) * (t : ZMod m) := by
  let V : ZMod m := v
  let P : ZMod m := p
  let T : ZMod m := t
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hr
  have hi' : p - 1 = i * 2 := by omega
  have hj' : r = j * 2 + 1 := by omega
  have hcast : T ^ r = P * V ^ (p - 1) := by
    simpa only [V, P, T, Nat.cast_mul, Nat.cast_pow] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  let D := T ^ j
  have hD : IsUnit D := ((ZMod.isUnit_iff_coprime t m).mpr ht).pow _
  have hrel : P * (V ^ i) ^ 2 = T * D ^ 2 := by
    rw [← pow_mul V i 2, ← hi', ← hcast, hj', pow_succ, pow_mul T j 2, mul_comm]
  refine ⟨P * V ^ i * D⁻¹, ?_⟩
  calc
    (P * V ^ i * D⁻¹) ^ 2 = P * (P * (V ^ i) ^ 2) * (D⁻¹) ^ 2 := by ring
    _ = P * T * (D * D⁻¹) ^ 2 := by rw [hrel, mul_pow]; ring
    _ = P * T := by rw [ZMod.mul_inv_of_unit D hD, one_pow, mul_one]

private theorem prime_power_residue {m b k r t : ℕ} (hb : b.Coprime m)
    (hc : t ^ r ≡ k * b ^ (k - 1) [MOD m]) (hd : r ∣ k - 1) :
    ∃ z : ZMod m, z ^ r = (k : ZMod m) := by
  obtain ⟨j, hj⟩ := hd
  let B : ZMod m := (b : ZMod m) ^ j
  have hB : IsUnit B := ((ZMod.isUnit_iff_coprime b m).mpr hb).pow j
  have hcast : (t : ZMod m) ^ r = (k : ZMod m) * B ^ r := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
    simpa only [Nat.cast_mul, Nat.cast_pow, hj, Nat.mul_comm r j, pow_mul, B] using h
  refine ⟨(t : ZMod m) * B⁻¹, ?_⟩
  calc
    ((t : ZMod m) * B⁻¹) ^ r = (k : ZMod m) * (B * B⁻¹) ^ r := by
      rw [mul_pow (t : ZMod m), hcast, mul_pow, mul_assoc]
    _ = (k : ZMod m) := by rw [ZMod.mul_inv_of_unit B hB, one_pow, mul_one]

private theorem odd_square_mod_eight :
    ∀ z : ZMod 8, z.val % 2 = 1 → z ^ 2 = 1 := by decide

private theorem cofactor_mod_eight {p r v t : ℕ} (hp : Odd p) (hr : Odd r)
    (hv : v % 2 = 1) (ht : t % 2 = 1) (hc : t ^ r ≡ p * v ^ (p - 1) [MOD 8]) :
    t % 8 = p % 8 := by
  have odd_cast {a : ℕ} (ha : a % 2 = 1) : (a : ZMod 8).val % 2 = 1 := by
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using ha
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hr
  have hcast : (t : ZMod 8) ^ r = (p : ZMod 8) * (v : ZMod 8) ^ (p - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  have hvPow : (v : ZMod 8) ^ (p - 1) = 1 := by
    rw [show p - 1 = 2 * i by omega, pow_mul, odd_square_mod_eight _ (odd_cast hv), one_pow]
  have htPow : (t : ZMod 8) ^ r = (t : ZMod 8) := by
    rw [show r = 2 * j + 1 by omega, pow_succ, pow_mul, odd_square_mod_eight _ (odd_cast ht),
      one_pow, one_mul]
  rw [hvPow, htPow, mul_one] at hcast
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast

/-- Both summands are odd, so the cofactor base agrees with the repeated prime modulo eight. -/
def H1 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → r.Prime →
    7 ≤ r → r < p →
    ¬ p ∣ u + v → ¬ p ∣ s → ¬ p ∣ t → u + v = s ^ r →
    2 ≤ s → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * t ^ r →
    (u * v * (s * t)) ^ 2 < (s * t) ^ r →
    t ^ r ≡ p * v ^ (p - 1) [MOD s ^ r] →
    (∃ z : ZMod (s ^ r), z ^ 2 = (p : ZMod (s ^ r)) * (t : ZMod (s ^ r))) →
    (r ∣ p - 1 → ∃ z : ZMod (s ^ r), z ^ r = (p : ZMod (s ^ r))) →
    u % 2 = 1 → v % 2 = 1 → 2 ∣ s → 2 ^ r ∣ u + v → 32 ∣ u + v → t % 8 = p % 8 →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ r

/-- The bases have opposite parity and the same full-modulus constraints. -/
def H2 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → r.Prime →
    7 ≤ r → r < p →
    ¬ p ∣ u + v → ¬ p ∣ s → ¬ p ∣ t → u + v = s ^ r →
    2 ≤ s → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * t ^ r →
    (u * v * (s * t)) ^ 2 < (s * t) ^ r →
    t ^ r ≡ p * v ^ (p - 1) [MOD s ^ r] →
    (∃ z : ZMod (s ^ r), z ^ 2 = (p : ZMod (s ^ r)) * (t : ZMod (s ^ r))) →
    (r ∣ p - 1 → ∃ z : ZMod (s ^ r), z ^ r = (p : ZMod (s ^ r))) →
    u % 2 ≠ v % 2 → s % 2 = 1 →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1.H3 := by
  intro h1 h2 u v p r s t hu hv huv hp hr hr7 hrp hpL hps hpt heq hs ht htmod htOdd
    hus hvs hst hts hlt hle hpar hQ
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hrOdd := hr.odd_of_ne_two (by omega)
  have hc := cofactor_mod_sum hpOdd (by omega) hQ
  have hc' : t ^ r ≡ p * v ^ (p - 1) [MOD s ^ r] := heq ▸ hc
  have hroot := prime_power_residue (hvs.pow_right _) hc'
  have hsquare := square_from_cofactor hpOdd hrOdd (hst.symm.pow_right _) hc'
  have hsum : u ^ p + v ^ p = (s * t) ^ r := by
    calc
      u ^ p + v ^ p = (u + v) * t ^ r := by
        rw [← hQ]
        exact (Nat.mul_div_cancel' (sum_dvd_pow_add_pow hpOdd)).symm
      _ = (s * t) ^ r := by rw [heq, mul_pow]
  have hbound := base_product_bound hu hv (Nat.mul_pos (by omega) (by omega))
    (by omega) hrp.le hsum
  rcases hpar with ⟨huOdd, hvOdd, hs2, h2r, h32⟩ | ⟨huv2, hsOdd⟩
  · have h8 : 8 ∣ u + v := (by decide : 8 ∣ 32).trans h32
    have hmod8 := cofactor_mod_eight hpOdd hrOdd hvOdd htOdd (hc.of_dvd h8)
    exact h1 u v p r s t hu hv huv hp hr hr7 hrp hpL hps hpt heq hs ht htmod htOdd
      hus hvs hst hts hlt hle hbound hc' hsquare hroot huOdd hvOdd hs2 h2r h32 hmod8 hQ
  · exact h2 u v p r s t hu hv huv hp hr hr7 hrp hpL hps hpt heq hs ht htmod htOdd
      hus hvs hst hts hlt hle hbound hc' hsquare hroot huv2 hsOdd hQ

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H3_R1

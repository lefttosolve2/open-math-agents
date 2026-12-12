import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1

-- Credit: @Cylonyx

/-!
The first-order cofactor term gives a congruence modulo the full linear
factor. Since the cofactor base is a unit, it also gives a square root
of the product of that base and the repeated prime in the residue ring.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1

private theorem base_product_bound {u v C p r : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hC : 0 < C) (hp : 7 ≤ p) (hr : 7 ≤ r)
    (he : u ^ p + v ^ p = C ^ r) : (u * v * C) ^ 2 < C ^ r := by
  have huPow : u ^ p < C ^ r := by
    have := pow_pos hv p
    omega
  have hvPow : v ^ p < C ^ r := by
    have := pow_pos hu p
    omega
  have hprod : (u * v * C) ^ p < C ^ (r + r + p) := by
    rw [mul_pow (u * v), mul_pow u, pow_add C (r + r) p, pow_add C r r]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt huPow hvPow) (pow_pos hC p)
  have hExp : (r + r + p) * 2 ≤ r * p := by
    have hA : 7 * (p - 4) ≤ r * (p - 4) := Nat.mul_le_mul_right _ hr
    have hFactor : r * p = r * (p - 4) + r * 4 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 4 ≤ p)]
    omega
  apply (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp
  calc
    ((u * v * C) ^ 2) ^ p = ((u * v * C) ^ p) ^ 2 := pow_right_comm _ _ _
    _ < (C ^ (r + r + p)) ^ 2 := Nat.pow_lt_pow_left hprod (by decide)
    _ = C ^ ((r + r + p) * 2) := (pow_mul _ _ _).symm
    _ ≤ C ^ (r * p) := Nat.pow_le_pow_right hC hExp
    _ = (C ^ r) ^ p := pow_mul _ _ _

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
  have hdiv : ((u + v : ℕ) : ℤ) ∣ (u : ℤ) ^ p - (-(v : ℤ)) ^ p := by
    simpa [Int.natCast_add, sub_neg_eq_add] using
      sub_dvd_pow_sub_pow (u : ℤ) (-(v : ℤ)) p
  rw [hp.neg_pow, sub_neg_eq_add] at hdiv
  exact_mod_cast hdiv

private theorem cofactor_mod_sum {u v p Q : ℕ} (hp : Odd p) (hd : 0 < u + v)
    (hm : (u + v) * Q = u ^ p + v ^ p) : Q ≡ p * v ^ (p - 1) [MOD u + v] := by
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
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 7 ≤ p →
    r.Prime → p < r →
    ¬ p ∣ u + v → ¬ p ∣ s → ¬ p ∣ t → u + v = s ^ r →
    2 ≤ s → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * t ^ r →
    (u * v * (s * t)) ^ 2 < (s * t) ^ r →
    t ^ r ≡ p * v ^ (p - 1) [MOD s ^ r] →
    (∃ z : ZMod (s ^ r), z ^ 2 = (p : ZMod (s ^ r)) * (t : ZMod (s ^ r))) →
    u % 2 = 1 → v % 2 = 1 → 2 ∣ s → 2 ^ r ∣ u + v → 32 ∣ u + v → t % 8 = p % 8 →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ r

/-- The bases have opposite parity and the same full-modulus constraints. -/
def H2 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 7 ≤ p →
    r.Prime → p < r →
    ¬ p ∣ u + v → ¬ p ∣ s → ¬ p ∣ t → u + v = s ^ r →
    2 ≤ s → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * t ^ r →
    (u * v * (s * t)) ^ 2 < (s * t) ^ r →
    t ^ r ≡ p * v ^ (p - 1) [MOD s ^ r] →
    (∃ z : ZMod (s ^ r), z ^ 2 = (p : ZMod (s ^ r)) * (t : ZMod (s ^ r))) →
    u % 2 ≠ v % 2 → s % 2 = 1 →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1.H2 := by
  intro h1 h2 u v p r s t hu hv huv hp hp7 hr hpr hpL hps hpt heq hs ht htmod htOdd
    hus hvs hst hts hlt hle hpar hQ
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hrOdd := hr.odd_of_ne_two (by omega)
  have hm : (u + v) * t ^ r = u ^ p + v ^ p := by
    rw [← hQ]
    exact Nat.mul_div_cancel' (sum_dvd_pow_add_pow hpOdd)
  have hsum : u ^ p + v ^ p = (s * t) ^ r := by
    rw [← hm, heq, mul_pow]
  have hbound := base_product_bound hu hv (Nat.mul_pos (by omega) (by omega))
    hp7 (by omega) hsum
  have hc := cofactor_mod_sum hpOdd (by omega) hm
  have hc' : t ^ r ≡ p * v ^ (p - 1) [MOD s ^ r] := heq ▸ hc
  have hsquare := square_from_cofactor hpOdd hrOdd (hst.symm.pow_right _) hc'
  rcases hpar with ⟨huOdd, hvOdd, hs2, h2r, h32⟩ | ⟨huv2, hsOdd⟩
  · have h8 : 8 ∣ u + v := (by decide : 8 ∣ 32).trans h32
    have hmod8 := cofactor_mod_eight hpOdd hrOdd hvOdd htOdd (hc.of_dvd h8)
    exact h1 u v p r s t hu hv huv hp hp7 hr hpr hpL hps hpt heq hs ht htmod htOdd
      hus hvs hst hts hlt hle hbound hc' hsquare huOdd hvOdd hs2 h2r h32 hmod8 hQ
  · exact h2 u v p r s t hu hv huv hp hp7 hr hpr hpL hps hpt heq hs ht htmod htOdd
      hus hvs hst hts hlt hle hbound hc' hsquare huv2 hsOdd hQ

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1

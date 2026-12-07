import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1

-- Credit: @Cylonyx

/-!
The unramified exponent-five branch splits into the repeated-five case,
which has an explicit quintic cofactor, and the output-five case, which
has a strict bound on the product of the summand bases. Both cases carry
the square witness in the residue ring of the linear factor, and the
modulo-eight condition when both summands are odd.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1

private theorem sum_dvd_pow_add_pow {u v p : ℕ} (hp : Odd p) :
    u + v ∣ u ^ p + v ^ p := by
  have hz : ((u + v : ℕ) : ℤ) ∣ (u : ℤ) ^ p - (-(v : ℤ)) ^ p := by
    simpa [Int.natCast_add, sub_neg_eq_add] using
      sub_dvd_pow_sub_pow (u : ℤ) (-(v : ℤ)) p
  rw [hp.neg_pow, sub_neg_eq_add] at hz
  exact_mod_cast hz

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

private theorem quintic_cofactor {a b Q : ℕ} (hd : 0 < a + b)
    (h : (a + b) * Q = a ^ 5 + b ^ 5) :
    Q + 5 * (a * b) * (a + b) ^ 2 = (a + b) ^ 4 + 5 * (a * b) ^ 2 := by
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [Nat.mul_add, h]
  ring

private theorem quintic_cofactor_mod {a b Q : ℕ}
    (h : Q + 5 * (a * b) * (a + b) ^ 2 = (a + b) ^ 4 + 5 * (a * b) ^ 2) :
    Q ≡ 5 * (a * b) ^ 2 [MOD (a + b) ^ 2] := by
  let d := a + b
  have hL : 5 * (a * b) * d ^ 2 ≡ 0 [MOD d ^ 2] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hR : d ^ 4 ≡ 0 [MOD d ^ 2] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by decide))
  calc
    Q ≡ Q + 5 * (a * b) * d ^ 2 [MOD d ^ 2] := by
      simpa only [add_zero] using (Nat.ModEq.refl Q).add hL.symm
    _ ≡ d ^ 4 + 5 * (a * b) ^ 2 [MOD d ^ 2] := by rw [h]
    _ ≡ 5 * (a * b) ^ 2 [MOD d ^ 2] := by
      simpa only [zero_add] using hR.add (Nat.ModEq.refl (5 * (a * b) ^ 2))

private theorem bound_with_fifth_power {u v C p : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hC : 0 < C) (hp : 7 ≤ p)
    (he : u ^ p + v ^ p = C ^ 5) : (u * v) ^ 2 < C ^ 3 := by
  have hu' : u ^ p < C ^ 5 := by have := pow_pos hv p; omega
  have hv' : v ^ p < C ^ 5 := by have := pow_pos hu p; omega
  have hprod : (u * v) ^ p < C ^ 10 := by
    rw [mul_pow, show (10 : ℕ) = 5 + 5 by decide, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hu' hv'
  apply (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp
  calc
    ((u * v) ^ 2) ^ p = ((u * v) ^ p) ^ 2 := pow_right_comm _ _ _
    _ < (C ^ 10) ^ 2 := Nat.pow_lt_pow_left hprod (by decide)
    _ = C ^ 20 := (pow_mul _ _ _).symm
    _ ≤ C ^ (3 * p) := Nat.pow_le_pow_right hC (by omega)
    _ = (C ^ 3) ^ p := pow_mul _ _ _

/-- Repeated exponent five with the explicit quintic identity and cofactor congruence. -/
def H1 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → p = 5 →
    r.Prime → 5 ≤ r → r ≠ p →
    ¬ p ∣ u + v → ¬ p ∣ s → ¬ p ∣ t → u + v = s ^ r →
    2 ≤ s → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * t ^ r →
    ((u % 2 = 1 ∧ v % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ u + v ∧ 32 ∣ u + v) ∨
      (u % 2 ≠ v % 2 ∧ s % 2 = 1)) →
    (∃ z : ZMod (u + v), z ^ 2 = (p : ZMod (u + v)) * (t : ZMod (u + v))) →
    (v % 2 = 1 → 32 ∣ u + v → t % 8 = p % 8) →
    t ^ r + 5 * (u * v) * (u + v) ^ 2 = (u + v) ^ 4 + 5 * (u * v) ^ 2 →
    t ^ r ≡ 5 * (u * v) ^ 2 [MOD (u + v) ^ 2] →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ r

/-- Output exponent five with the existing strict product bound. -/
def H2 : Prop :=
  ∀ u v p r s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 5 ≤ p →
    r.Prime → r = 5 → r ≠ p →
    ¬ p ∣ u + v → ¬ p ∣ s → ¬ p ∣ t → u + v = s ^ r →
    2 ≤ s → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    t < s ^ (p - 1) → (s ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * t ^ r →
    ((u % 2 = 1 ∧ v % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ u + v ∧ 32 ∣ u + v) ∨
      (u % 2 ≠ v % 2 ∧ s % 2 = 1)) →
    (∃ z : ZMod (u + v), z ^ 2 = (p : ZMod (u + v)) * (t : ZMod (u + v))) →
    (5 ∣ p - 1 → ∃ z : ZMod (u + v), z ^ 5 = (p : ZMod (u + v))) →
    (v % 2 = 1 → 32 ∣ u + v → t % 8 = p % 8) →
    (u * v) ^ 2 < (s * t) ^ 3 →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1.H1 := by
  intro h1 h2 u v p r s t hu hv huv hp hp5 hr hr5 hne hfive hpd hps hpt
    hd hs ht hclass htodd hus hvs hst hsupport hlo hhi hpar he
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hprod : (u + v) * t ^ r = u ^ p + v ^ p := by
    simpa only [he] using Nat.mul_div_cancel' (sum_dvd_pow_add_pow hpodd (u := u) (v := v))
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  have hc := cofactor_mod_sum hpodd (by omega) hprod
  have hcop : t.Coprime (u + v) := hd ▸ hst.symm.pow_right r
  have hsq := square_from_cofactor hpodd hrodd hcop hc
  have h8 (hvOdd : v % 2 = 1) (h32 : 32 ∣ u + v) : t % 8 = p % 8 :=
    cofactor_mod_eight hpodd hrodd hvOdd htodd (hc.of_dvd ((by decide : 8 ∣ 32).trans h32))
  rcases hfive with hpEq | hrEq
  · have hquintic := quintic_cofactor (by omega : 0 < u + v) (by simpa only [hpEq] using hprod)
    exact h1 u v p r s t hu hv huv hp hpEq hr hr5 hne hpd hps hpt hd hs ht hclass htodd
      hus hvs hst hsupport hlo hhi hpar hsq h8 hquintic (quintic_cofactor_mod hquintic) he
  · have hcopV : v.Coprime (u + v) := hd ▸ hvs.pow_right r
    have hroot : 5 ∣ p - 1 → ∃ z : ZMod (u + v), z ^ 5 = (p : ZMod (u + v)) := by
      simpa only [hrEq] using prime_power_residue hcopV hc
    have hp7 : 7 ≤ p := by
      have hp6 : p ≠ 6 := fun heq => (by decide : ¬ Nat.Prime 6) (heq ▸ hp)
      omega
    have hEq : u ^ p + v ^ p = (s * t) ^ 5 := by
      rw [← hprod, hd, ← mul_pow, hrEq]
    have hb := bound_with_fifth_power hu hv (Nat.mul_pos (by omega) (by omega)) hp7 hEq
    exact h2 u v p r s t hu hv huv hp hp5 hr hrEq hne hpd hps hpt hd hs ht hclass htodd
      hus hvs hst hsupport hlo hhi hpar hsq hroot h8 hb he

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1

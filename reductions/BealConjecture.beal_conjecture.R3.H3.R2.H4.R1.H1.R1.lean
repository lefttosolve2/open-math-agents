import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1

-- Credit: @Cylonyx

/-!
The unramified exponent-five branch splits into the repeated-five case,
which has an explicit quintic cofactor, and the output-five case, which
has a strict bound on the product of the summand bases.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1

private theorem sum_dvd_pow_add_pow {u v p : ℕ} (hp : Odd p) :
    u + v ∣ u ^ p + v ^ p := by
  have hz : ((u + v : ℕ) : ℤ) ∣ (u : ℤ) ^ p - (-(v : ℤ)) ^ p := by
    simpa [Int.natCast_add, sub_neg_eq_add] using
      sub_dvd_pow_sub_pow (u : ℤ) (-(v : ℤ)) p
  rw [hp.neg_pow, sub_neg_eq_add] at hz
  exact_mod_cast hz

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
    (u * v) ^ 2 < (s * t) ^ 3 →
    (u ^ p + v ^ p) / (u + v) ≠ t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1.H1 := by
  intro h1 h2 u v p r s t hu hv huv hp hp5 hr hr5 hne hfive hpd hps hpt
    hd hs ht hclass htodd hus hvs hst hsupport hlo hhi hpar he
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hprod : (u + v) * t ^ r = u ^ p + v ^ p := by
    simpa only [he] using Nat.mul_div_cancel' (sum_dvd_pow_add_pow hpodd (u := u) (v := v))
  rcases hfive with hpEq | hrEq
  · have hquintic := quintic_cofactor (by omega : 0 < u + v) (by simpa only [hpEq] using hprod)
    exact h1 u v p r s t hu hv huv hp hpEq hr hr5 hne hpd hps hpt hd hs ht hclass htodd
      hus hvs hst hsupport hlo hhi hpar hquintic (quintic_cofactor_mod hquintic) he
  · have hp7 : 7 ≤ p := by
      have hp6 : p ≠ 6 := fun heq => (by decide : ¬ Nat.Prime 6) (heq ▸ hp)
      omega
    have hEq : u ^ p + v ^ p = (s * t) ^ 5 := by
      rw [← hprod, hd, ← mul_pow, hrEq]
    have hb := bound_with_fifth_power hu hv (Nat.mul_pos (by omega) (by omega)) hp7 hEq
    exact h2 u v p r s t hu hv huv hp hp5 hr hrEq hne hpd hps hpt hd hs ht hclass htodd
      hus hvs hst hsupport hlo hhi hpar hb he

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1

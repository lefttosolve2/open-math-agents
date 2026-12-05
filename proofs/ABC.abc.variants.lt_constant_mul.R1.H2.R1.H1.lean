import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1
import Mathlib

namespace OMA.Misc3

lemma aux1 (a b : ℤ) (ha : 0 < a) (hb : 0 < b) (X z : ℕ)
    (hX : (X : ℤ) = a ^ 2 + a * b + b ^ 2) (hz : (z : ℤ) = a * b * (a + b)) (hc : X.Coprime z) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ X = a ^ 2 + a * b + b ^ 2 ∧ z = a * b * (a + b) := by
  lift a to ℕ using ha.le
  lift b to ℕ using hb.le
  have hX' : X = a ^ 2 + a * b + b ^ 2 := by exact_mod_cast hX
  have hz' : z = a * b * (a + b) := by exact_mod_cast hz
  refine ⟨a, b, by exact_mod_cast ha, by exact_mod_cast hb, ?_, hX', hz'⟩
  have h1 : a.gcd b ∣ X := by
    rw [hX']
    exact dvd_add (dvd_add (Dvd.dvd.pow (Nat.gcd_dvd_left a b) two_ne_zero)
      (Dvd.dvd.mul_right (Nat.gcd_dvd_left a b) _))
      (Dvd.dvd.pow (Nat.gcd_dvd_right a b) two_ne_zero)
  have h2 : a.gcd b ∣ z := by
    rw [hz']
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Nat.gcd_dvd_left a b) _) _
  exact Nat.eq_one_of_dvd_coprimes hc h1 h2

lemma h1body :
  ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ X = a ^ 2 + a * b + b ^ 2 ∧ z = a * b * (a + b) := by
  intro X z Y hz hXz heq ⟨r, s, t, h0, h2, h3⟩
  have ht : t = -r - s := by linarith
  subst ht
  have e1 : r ^ 2 + r * s + s ^ 2 = 3 * (X : ℤ) := by linear_combination (-1 : ℤ) * h2
  have hd : (3 : ℤ) ∣ (r - s) ^ 2 := ⟨X - r * s, by linear_combination e1⟩
  obtain ⟨p, hp⟩ := Prime.dvd_of_dvd_pow Int.prime_three hd
  obtain ⟨q, hq⟩ : ∃ q, s = q - p := ⟨s + p, by ring⟩
  have hr : r = q + 2 * p := by linarith
  subst hq
  subst hr
  subst h3
  have hX3 : 3 * (X : ℤ) = 3 * (p ^ 2 + p * q + q ^ 2) := by linear_combination (-1 : ℤ) * e1
  have hX : (X : ℤ) = p ^ 2 + p * q + q ^ 2 := mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hX3
  have hz27 : 27 * (z : ℤ) ^ 2 = 27 * (p * q * (p + q)) ^ 2 := by
    rw [hX] at heq
    linear_combination heq
  have hz2 : (z : ℤ) ^ 2 = (p * q * (p + q)) ^ 2 := mul_left_cancel₀ (by norm_num : (27 : ℤ) ≠ 0) hz27
  have hzpos : (0 : ℤ) < z := by exact_mod_cast hz
  have hw : p * q * (p + q) ≠ 0 := by
    intro h
    rw [h] at hz2
    simp at hz2
    omega
  have hp0 : p ≠ 0 := fun h => hw (by simp [h])
  have hq0 : q ≠ 0 := fun h => hw (by simp [h])
  have hpq0 : p + q ≠ 0 := fun h => hw (by simp [h])
  have hzeq : ∀ a b : ℤ, 0 < a → 0 < b → (a * b * (a + b)) ^ 2 = (p * q * (p + q)) ^ 2 →
      (z : ℤ) = a * b * (a + b) := fun a b ha hb h =>
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (hz2.trans h.symm)
  rcases lt_or_gt_of_ne hp0 with hp1 | hp1 <;> rcases lt_or_gt_of_ne hq0 with hq1 | hq1
  · exact aux1 (-p) (-q) (by omega) (by omega) X z (by rw [hX]; ring)
      (hzeq _ _ (by omega) (by omega) (by ring)) hXz
  · rcases lt_or_gt_of_ne hpq0 with h | h
    · exact aux1 (-(p + q)) q (by omega) (by omega) X z (by rw [hX]; ring)
        (hzeq _ _ (by omega) (by omega) (by ring)) hXz
    · exact aux1 (-p) (p + q) (by omega) (by omega) X z (by rw [hX]; ring)
        (hzeq _ _ (by omega) (by omega) (by ring)) hXz
  · rcases lt_or_gt_of_ne hpq0 with h | h
    · exact aux1 p (-(p + q)) (by omega) (by omega) X z (by rw [hX]; ring)
        (hzeq _ _ (by omega) (by omega) (by ring)) hXz
    · exact aux1 (p + q) (-q) (by omega) (by omega) X z (by rw [hX]; ring)
        (hzeq _ _ (by omega) (by omega) (by ring)) hXz
  · exact aux1 p q (by omega) (by omega) X z (by rw [hX])
      (hzeq _ _ (by omega) (by omega) (by ring)) hXz

end OMA.Misc3

theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1.H1 := by
  exact OMA.Misc3.h1body

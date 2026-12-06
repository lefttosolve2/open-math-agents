import OMAReductions.R_ABC_abc_R1_H2_R2
import Mathlib

/-- Package two positive integers as the natural-number witnesses. -/
lemma abcPack (X z : ℕ) (hc : X.Coprime z) (A B : ℤ) (hA : 0 < A) (hB : 0 < B)
    (hX : (X : ℤ) = A ^ 2 + A * B + B ^ 2) (hz : (z : ℤ) = A * B * (A + B)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ X = a ^ 2 + a * b + b ^ 2 ∧ z = a * b * (a + b) := by
  lift A to ℕ using hA.le
  lift B to ℕ using hB.le
  have hX' : X = A ^ 2 + A * B + B ^ 2 := by exact_mod_cast hX
  have hz' : z = A * B * (A + B) := by exact_mod_cast hz
  refine ⟨A, B, by exact_mod_cast hA, by exact_mod_cast hB, ?_, hX', hz'⟩
  have hgX : Nat.gcd A B ∣ X := by
    rw [hX']
    exact dvd_add (dvd_add (dvd_pow (Nat.gcd_dvd_left A B) two_ne_zero)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) _)) (dvd_pow (Nat.gcd_dvd_right A B) two_ne_zero)
  have hgz : Nat.gcd A B ∣ z := by
    rw [hz']
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) _) _
  have := Nat.dvd_gcd hgX hgz
  rw [hc] at this
  exact Nat.dvd_one.mp this

theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R2.H1 := by
  rintro X z Y hz hc heq ⟨r, s, t, h1, h2, h3⟩
  have ht : t = -r - s := by linarith
  subst ht
  have hrs : r ^ 2 + r * s + s ^ 2 = 3 * X := by linarith
  have h3d : (3 : ℤ) ∣ (r - s) ^ 2 := ⟨X - r * s, by linarith⟩
  obtain ⟨p, hp⟩ := Int.prime_three.dvd_of_dvd_pow h3d
  have hr : r = s + 3 * p := by linarith
  subst hr
  set q := p + s with hq
  have hs : s = q - p := by rw [hq]; ring
  have hX : (X : ℤ) = p ^ 2 + p * q + q ^ 2 := by
    rw [hs] at hrs; nlinarith [hrs]
  have hz2 : (z : ℤ) ^ 2 = (p * q * (p + q)) ^ 2 := by
    rw [← h3, hs] at heq
    rw [hX] at heq
    nlinarith [heq]
  have hzabs : (z : ℤ) = |p * q * (p + q)| := by
    have := (sq_eq_sq_iff_abs_eq_abs _ _).mp hz2
    rwa [abs_of_nonneg (by positivity : (0 : ℤ) ≤ z)] at this
  have hw : p * q * (p + q) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hzabs; omega
  have hp0 : p ≠ 0 := by intro h; apply hw; simp [h]
  have hq0 : q ≠ 0 := by intro h; apply hw; simp [h]
  have hpq0 : p + q ≠ 0 := by intro h; apply hw; simp [h]
  rcases lt_or_gt_of_ne hp0 with hpn | hpp <;> rcases lt_or_gt_of_ne hq0 with hqn | hqp
  · -- p < 0, q < 0
    have hwpos : 0 > p * q * (p + q) := by
      have : 0 < p * q := mul_pos_of_neg_of_neg hpn hqn
      nlinarith
    rw [abs_of_neg hwpos] at hzabs
    exact abcPack X z hc (-p) (-q) (by linarith) (by linarith) (by rw [hX]; ring)
      (by rw [hzabs]; ring)
  · -- p < 0, q > 0
    rcases lt_or_gt_of_ne hpq0 with hs0 | hs0
    · have hwpos : 0 < p * q * (p + q) := by
        have : p * q < 0 := mul_neg_of_neg_of_pos hpn hqp
        nlinarith
      rw [abs_of_pos hwpos] at hzabs
      exact abcPack X z hc q (-(p + q)) hqp (by linarith) (by rw [hX]; ring)
        (by rw [hzabs]; ring)
    · have hwneg : p * q * (p + q) < 0 := by
        have : p * q < 0 := mul_neg_of_neg_of_pos hpn hqp
        nlinarith
      rw [abs_of_neg hwneg] at hzabs
      exact abcPack X z hc (-p) (p + q) (by linarith) hs0 (by rw [hX]; ring)
        (by rw [hzabs]; ring)
  · -- p > 0, q < 0
    rcases lt_or_gt_of_ne hpq0 with hs0 | hs0
    · have hwpos : 0 < p * q * (p + q) := by
        have : p * q < 0 := mul_neg_of_pos_of_neg hpp hqn
        nlinarith
      rw [abs_of_pos hwpos] at hzabs
      exact abcPack X z hc p (-(p + q)) hpp (by linarith) (by rw [hX]; ring)
        (by rw [hzabs]; ring)
    · have hwneg : p * q * (p + q) < 0 := by
        have : p * q < 0 := mul_neg_of_pos_of_neg hpp hqn
        nlinarith
      rw [abs_of_neg hwneg] at hzabs
      exact abcPack X z hc (-q) (p + q) (by linarith) hs0 (by rw [hX]; ring)
        (by rw [hzabs]; ring)
  · -- p > 0, q > 0
    have hwpos : 0 < p * q * (p + q) := by positivity
    rw [abs_of_pos hwpos] at hzabs
    exact abcPack X z hc p q hpp hqp (by rw [hX]) (by rw [hzabs])

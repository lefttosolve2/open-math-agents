import OMAStatements.S_mse_1945212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1945212.main := by
  intro m n hm hn hd
  obtain ⟨a, b, hab, hma, hnb⟩ := Nat.exists_coprime m n
  generalize Nat.gcd m n = g at hma hnb
  subst hma hnb
  have hgpos : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hd' : a * b ∣ a ^ 2 + b ^ 2 := by
    have e1 : a * g * (b * g) = g ^ 2 * (a * b) := by ring
    have e2 : (a * g) ^ 2 + (b * g) ^ 2 = g ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [e1, e2] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hgpos 2) hd
  have ha1 : a = 1 := by
    have h1 : a ∣ b ^ 2 := (Nat.dvd_add_right (dvd_pow_self a two_ne_zero)).mp ((dvd_mul_right a b).trans hd')
    exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 hab) h1
  have hb1 : b = 1 := by
    have h1 : b ∣ a ^ 2 := (Nat.dvd_add_left (dvd_pow_self b two_ne_zero)).mp ((dvd_mul_left b a).trans hd')
    exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 hab.symm) h1
  subst ha1 hb1
  exact Nat.modEq_zero_iff_dvd.mpr ⟨g, by ring⟩

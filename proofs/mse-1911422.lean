import OMAStatements.S_mse_1911422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1911422.main := by
  intro a b ha hb h
  obtain ⟨g, u, v, hg, huv, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have h2 : u * v ∣ u ^ 2 + v ^ 2 := by
    have e1 : u * g * (v * g) = (u * v) * (g * g) := by ring
    have e2 : (u * g) ^ 2 + (v * g) ^ 2 = (u ^ 2 + v ^ 2) * (g * g) := by ring
    rw [e1, e2] at h
    exact Nat.dvd_of_mul_dvd_mul_right (by positivity) h
  have hu : u ∣ v ^ 2 := (Nat.dvd_add_right (dvd_pow_self u two_ne_zero)).mp ((dvd_mul_right u v).trans h2)
  have hv : v ∣ u ^ 2 := (Nat.dvd_add_left (dvd_pow_self v two_ne_zero)).mp ((dvd_mul_left v u).trans h2)
  have hu1 : u = 1 := (Nat.Coprime.pow_right 2 huv).eq_one_of_dvd hu
  have hv1 : v = 1 := (Nat.Coprime.pow_right 2 huv.symm).eq_one_of_dvd hv
  rw [hu1, hv1]

import OMAStatements.S_mse_3471684
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3471684.main := by
  intro a b ha hb h
  obtain ⟨g, u, v, hg, huv, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  rw [Nat.lcm_mul_right, Nat.gcd_mul_right, huv.lcm_eq_mul, Nat.Coprime.gcd_eq_one huv, one_mul] at h
  have h16 : u * v = 16 := Nat.eq_of_mul_eq_mul_right hg h
  have hu : u ≤ 16 := Nat.le_of_dvd (by norm_num) ⟨v, h16.symm⟩
  have hv : v ≤ 16 := Nat.le_of_dvd (by norm_num) ⟨u, by rw [← h16]; ring⟩
  interval_cases u <;> interval_cases v <;>
    first
    | omega
    | exact Or.inl (mul_dvd_mul_right (one_dvd _) g)
    | exact Or.inr (mul_dvd_mul_right (one_dvd _) g)
    | (exfalso; norm_num at huv)

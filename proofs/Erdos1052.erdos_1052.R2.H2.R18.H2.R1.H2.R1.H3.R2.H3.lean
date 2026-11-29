import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H3_R2

/-! The even-index cyclotomic factor divides the corresponding binary power plus one. -/

open Polynomial

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H3_R2.H3 := by
  intro a ha
  have hm : a ∈ (2*a).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left a 2, by omega⟩
  have hd := map_dvd (evalRingHom (2 : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hm)
  simp only [coe_evalRingHom, eval_mul, eval_sub, eval_pow, eval_X, eval_one] at hd
  rw [two_mul, pow_add] at hd
  have he : (2 : ℤ)^a * 2^a - 1 = (2^a - 1) * (2^a + 1) := by ring
  rw [he] at hd
  have hn : (2 : ℤ)^a - 1 ≠ 0 := by
    have := one_lt_pow₀ (by decide : (1 : ℤ) < 2) ha.ne'
    omega
  have hf := (mul_dvd_mul_iff_left hn).mp hd
  rw [← Int.natAbs_natCast (2^a + 1), Int.natAbs_dvd_natAbs]
  rw [two_mul]
  exact_mod_cast hf

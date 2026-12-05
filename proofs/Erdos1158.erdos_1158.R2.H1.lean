import OMAReductions.R_Erdos1158_erdos_1158_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R2.H1 := by
  intro hcore t r ht hr ε hε
  set R := r ^ (t - 1) with hRdef
  have hR1 : 1 ≤ R := Nat.one_le_pow _ _ (by omega)
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hjpos : 0 < j := by
    have : (0 : ℝ) < j := lt_trans (by positivity) hj
    exact_mod_cast this
  have hjε : 1 / (j : ℝ) ≤ ε := by
    have hjr : (0 : ℝ) < j := by exact_mod_cast hjpos
    rw [div_le_iff₀ hjr]
    rw [div_lt_iff₀ hε] at hj
    linarith
  filter_upwards [hcore t r ht hr j hjpos, eventually_ge_atTop 1] with n hn hn1
  set E := Hypergraph.partiteExtremalNumber n t r with hE
  have hjR : 0 < j * R := Nat.mul_pos hjpos (by omega)
  have hge : j + R ≤ t * j * R := by nlinarith
  set m := t * j * R - (j + R) with hm
  have hnat : n ^ m ≤ E ^ (j * R) := by
    have hsplit : n ^ (t * j * R) = n ^ m * n ^ (j + R) := by
      rw [← pow_add, hm, Nat.sub_add_cancel hge]
    rw [hsplit] at hn
    exact Nat.le_of_mul_le_mul_right hn (pow_pos (by omega) _)
  have hreal : ((n : ℝ) ^ m) ≤ (E : ℝ) ^ (j * R) := by exact_mod_cast hnat
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hroot := Real.rpow_le_rpow (by positivity) hreal (by positivity : (0 : ℝ) ≤ ((j * R : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg E) hjR.ne'] at hroot
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0] at hroot
  have hmR : (m : ℝ) * ((j * R : ℕ) : ℝ)⁻¹ = (t : ℝ) - 1 / (R : ℝ) - 1 / (j : ℝ) := by
    have hmc : (m : ℝ) = (t : ℝ) * j * R - (j + R) := by
      rw [hm, Nat.cast_sub hge]; push_cast; ring
    rw [hmc]
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hjpos.ne'
    have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
    push_cast
    field_simp
    ring
  rw [hmR] at hroot
  have hrR : (r : ℝ) ^ (1 - (t : ℝ)) = 1 / (R : ℝ) := by
    have ht1 : (1 : ℝ) - t = -((t - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ t)]; push_cast; ring
    rw [ht1, Real.rpow_neg (by positivity), Real.rpow_natCast, hRdef]
    push_cast
    rw [one_div]
  rw [hrR]
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hn1' ?_) hroot
  linarith

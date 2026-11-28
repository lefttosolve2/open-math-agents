import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-!
# Pre-verified proof of PR #41983 H1 (`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H1`)
If `u.Coprime v`, `q` is prime with `q % 3 = 2`, and `q ∣ 1 + 2^u` and `q ∣ 1 + 2^v`, contradiction.
Credit: @DPS0340
-/

namespace Scratch41983H1

theorem h1 :
    ∀ u v q : ℕ, u.Coprime v → q.Prime → q % 3 = 2 →
      q ∣ 1 + 2 ^ u → q ∣ 1 + 2 ^ v → False := by
  intro u v q hcop hq hq3 hu hv
  have : Fact q.Prime := ⟨hq⟩
  have hq_ne2 : q ≠ 2 := by
    intro h2
    subst h2
    have hu0 : u = 0 := by
      by_contra h
      have heven : 2 ∣ 2 ^ u := dvd_pow_self 2 h
      have h1 : 2 ∣ 1 := (Nat.dvd_add_left heven).mp hu
      omega
    have hv0 : v = 0 := by
      by_contra h
      have heven : 2 ∣ 2 ^ v := dvd_pow_self 2 h
      have h1 : 2 ∣ 1 := (Nat.dvd_add_left heven).mp hv
      omega
    subst hu0; subst hv0
    norm_num at hcop
  have h2u_z : (1 + (2 : ZMod q) ^ u) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (1 + 2 ^ u) q).mpr hu
    simpa using this
  have h2v_z : (1 + (2 : ZMod q) ^ v) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (1 + 2 ^ v) q).mpr hv
    simpa using this
  have hpow_2u : (2 : ZMod q) ^ (2 * u) = 1 := by
    have hneg : (2 : ZMod q) ^ u = -1 := eq_neg_of_add_eq_zero_right h2u_z
    rw [mul_comm, pow_mul, hneg]
    norm_num
  have hpow_2v : (2 : ZMod q) ^ (2 * v) = 1 := by
    have hneg : (2 : ZMod q) ^ v = -1 := eq_neg_of_add_eq_zero_right h2v_z
    rw [mul_comm, pow_mul, hneg]
    norm_num
  have hd_u : orderOf (2 : ZMod q) ∣ 2 * u := orderOf_dvd_of_pow_eq_one hpow_2u
  have hd_v : orderOf (2 : ZMod q) ∣ 2 * v := orderOf_dvd_of_pow_eq_one hpow_2v
  have hd_gcd : orderOf (2 : ZMod q) ∣ Nat.gcd (2 * u) (2 * v) := Nat.dvd_gcd hd_u hd_v
  have hgcd_eq : Nat.gcd (2 * u) (2 * v) = 2 := by
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  rw [hgcd_eq] at hd_gcd
  have hpow2 : (2 : ZMod q) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd_gcd
  have h3zero : ((3 : ℕ) : ZMod q) = 0 := by
    have h3eq : ((3 : ℕ) : ZMod q) = (2 : ZMod q) ^ 2 - 1 := by norm_num
    rw [h3eq, hpow2, sub_self]
  have hq_dvd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3zero
  have hq_le3 : q ≤ 3 := Nat.le_of_dvd (by norm_num) hq_dvd3
  have hq_ge2 : 2 ≤ q := hq.two_le
  omega

end Scratch41983H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := Scratch41983H1.h1

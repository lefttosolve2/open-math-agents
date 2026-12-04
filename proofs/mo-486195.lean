import OMAStatements.S_mo_486195
import Mathlib

namespace OMA.P_mo_486195

open OMA.S_mo_486195

theorem solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h3
  have h6 : ∀ a : R, 6 • a = 0 := by
    intro a
    have h2 : (a + a) ^ 3 = a + a := h3 (a + a)
    have h2' : (a + a) ^ 3 = 8 • a ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add]
      abel
    rw [h3 a] at h2'
    have h8 : 8 • a = a + a := h2'.symm.trans h2
    calc 6 • a = 8 • a - (a + a) := by abel
      _ = 0 := sub_eq_zero.mpr h8
  have h3sq : ∀ a : R, 3 • (a * a) = 3 • a := by
    intro a
    have h1 : (a + 1) ^ 3 = a + 1 := h3 (a + 1)
    have hexp1 : (a + 1) ^ 3 = a ^ 3 + 3 • (a * a) + 3 • a + 1 := by
      simp only [pow_succ, pow_zero, one_mul, mul_one, add_mul, mul_add]
      abel
    rw [hexp1, h3 a] at h1
    have hadd : 3 • (a * a) + 3 • a = 0 := by
      calc 3 • (a * a) + 3 • a = (a + 3 • (a * a) + 3 • a + 1) - (a + 1) := by abel
        _ = 0 := sub_eq_zero.mpr h1
    have h6a := h6 a
    calc 3 • (a * a) = (3 • (a * a) + 3 • a) - 3 • a := by abel
      _ = 0 - 3 • a := by rw [hadd]
      _ = 6 • a - 3 • a := by rw [h6a]
      _ = 3 • a := by abel
  have hcomm3 : ∀ x y : R, 3 • (x * y) = 3 • (y * x) := by
    intro x y
    have hxy := h3sq (x + y)
    have hx := h3sq x
    have hy := h3sq y
    have hexp : 3 • ((x + y) * (x + y)) = 3 • (x * x) + 3 • (x * y) + 3 • (y * x) + 3 • (y * y) := by
      simp only [add_mul, mul_add, smul_add]
      abel
    rw [hexp, hx, hy] at hxy
    have hsum : 3 • (x * y) + 3 • (y * x) = 0 := by
      calc 3 • (x * y) + 3 • (y * x)
          = (3 • x + 3 • (x * y) + 3 • (y * x) + 3 • y) - 3 • (x + y) := by
            rw [smul_add]; abel
        _ = 0 := sub_eq_zero.mpr hxy
    have h6yx := h6 (y * x)
    calc 3 • (x * y) = (3 • (x * y) + 3 • (y * x)) - 3 • (y * x) := by abel
      _ = 0 - 3 • (y * x) := by rw [hsum]
      _ = 6 • (y * x) - 3 • (y * x) := by rw [h6yx]
      _ = 3 • (y * x) := by abel
  have hcomm2 : ∀ x y : R, 2 • (x * y) = 2 • (y * x) := by
    intro x y
    have hp := h3 (x + y)
    have hm := h3 (x - y)
    have hexp : (x + y) ^ 3 + (x - y) ^ 3 =
        2 • x ^ 3 + 2 • (x * y * y + y * x * y + y * y * x) := by
      simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
      abel
    have hadd : (x + y) ^ 3 + (x - y) ^ 3 = 2 • x := by
      rw [hp, hm]; abel
    rw [h3 x] at hexp
    have hmid : 2 • (x * y * y + y * x * y + y * y * x) = 0 := by
      calc 2 • (x * y * y + y * x * y + y * y * x)
          = (2 • x + 2 • (x * y * y + y * x * y + y * y * x)) - 2 • x := by abel
        _ = 0 := sub_eq_zero.mpr (hexp.symm.trans hadd)
    have hL : 2 • (y * (x * y * y + y * x * y + y * y * x)) = 0 := by
      rw [← mul_smul_comm, hmid, mul_zero]
    have hR : 2 • ((x * y * y + y * x * y + y * y * x) * y) = 0 := by
      rw [← smul_mul_assoc, hmid, zero_mul]
    have hsub : 2 • (y ^ 3 * x - x * y ^ 3) = 0 := by
      have hid : 2 • (y ^ 3 * x - x * y ^ 3) =
          2 • (y * (x * y * y + y * x * y + y * y * x)) -
          2 • ((x * y * y + y * x * y + y * y * x) * y) := by
        simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, mul_assoc,
          smul_add, smul_sub]
        abel
      rw [hid, hL, hR, sub_self]
    rw [h3 y, smul_sub] at hsub
    exact (sub_eq_zero.mp hsub).symm
  intro x y
  calc x * y = 3 • (x * y) - 2 • (x * y) := by abel
    _ = 3 • (y * x) - 2 • (y * x) := by rw [hcomm3, hcomm2]
    _ = y * x := by abel

end OMA.P_mo_486195

theorem OMA.solution : type_of% @OMA.S_mo_486195.main :=
  OMA.P_mo_486195.solution

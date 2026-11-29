import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3.H1 := by
  refine ⟨?_, ?_⟩
  · intro u v hu hu2 hv hv2 h0 h1
    have hs : 0 < 1 - u 2 := by linarith
    have ht : 0 < 1 - v 2 := by linarith
    have hs' : (1 - u 2) ≠ 0 := hs.ne'
    have ht' : (1 - v 2) ≠ 0 := ht.ne'
    rw [div_eq_div_iff hs' ht'] at h0 h1
    have hu' : u 0 ^ 2 + u 1 ^ 2 = (1 - u 2) * (1 + u 2) := by linear_combination hu
    have hv' : v 0 ^ 2 + v 1 ^ 2 = (1 - v 2) * (1 + v 2) := by linear_combination hv
    have key : (u 0 ^ 2 + u 1 ^ 2) * (1 - v 2) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * (1 - u 2) ^ 2 := by
      linear_combination (u 0 * (1 - v 2) + v 0 * (1 - u 2)) * h0 +
        (u 1 * (1 - v 2) + v 1 * (1 - u 2)) * h1
    rw [hu', hv'] at key
    have hprod : ((1 - u 2) * (1 - v 2)) * (2 * (u 2 - v 2)) = 0 := by linear_combination key
    have hne : (1 - u 2) * (1 - v 2) ≠ 0 := mul_ne_zero hs' ht'
    have h2 : u 2 = v 2 := by
      have := (mul_eq_zero.mp hprod).resolve_left hne
      linarith
    have hst : 1 - u 2 = 1 - v 2 := by rw [h2]
    rw [hst] at h0 h1
    have e0 : u 0 = v 0 := mul_right_cancel₀ ht' h0
    have e1 : u 1 = v 1 := mul_right_cancel₀ ht' h1
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact h2
  · intro u n hu2
    have hs : (1 - u 2) ≠ 0 := by linarith
    constructor
    · intro h
      have : n 0 * (u 0 / (1 - u 2)) + n 1 * (u 1 / (1 - u 2)) + n 2 =
          (n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2)) / (1 - u 2) := by
        field_simp
      rw [this, h, zero_div]
    · intro h
      have : n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) =
          (n 0 * (u 0 / (1 - u 2)) + n 1 * (u 1 / (1 - u 2)) + n 2) * (1 - u 2) := by
        field_simp
      rw [this, h, zero_mul]

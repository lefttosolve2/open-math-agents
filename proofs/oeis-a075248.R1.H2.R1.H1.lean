import OMAReductions.R_oeis_a075248_R1_H2_R1
import Mathlib

-- Credit: @wqty123

theorem OMA.solution : OMA.R_oeis_a075248_R1_H2_R1.H1 := by
  intro n d u v hn hd h5 hu hv huv
  obtain ⟨x, hxeq⟩ := h5
  have hdiv : (n + d) / 5 = x := by
    rw [hxeq]
    exact Nat.mul_div_cancel_left x (by norm_num)
  rw [hdiv] at hu hv
  obtain ⟨t, hteq⟩ := huv
  obtain ⟨U, hUeq⟩ := hu
  obtain ⟨V, hVeq⟩ := hv
  have hxpos : 0 < x := by
    have : 0 < 5 * x := by rw [← hxeq]; omega
    omega
  have hnx : 0 < n * x := Nat.mul_pos hn hxpos
  have hupos : 0 < u := by
    by_contra h
    have : u = 0 := by omega
    rw [this, zero_mul] at hUeq
    omega
  have hvpos : 0 < v := by
    by_contra h
    have : v = 0 := by omega
    rw [this, zero_mul] at hVeq
    omega
  have hUpos : 0 < U := by
    by_contra h
    have : U = 0 := by omega
    rw [this, mul_zero] at hUeq
    omega
  have hVpos : 0 < V := by
    by_contra h
    have : V = 0 := by omega
    rw [this, mul_zero] at hVeq
    omega
  have htpos : 0 < t := by
    have huvpos : 0 < u + v := by omega
    rw [hteq] at huvpos
    by_contra hz
    have ht0 : t = 0 := by omega
    rw [ht0, mul_zero] at hteq
    omega
  refine ⟨x, U * t, V * t, hxpos, Nat.mul_pos hUpos htpos, Nat.mul_pos hVpos htpos, ?_⟩
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast htpos.ne'
  have hU0 : (U : ℚ) ≠ 0 := by exact_mod_cast hUpos.ne'
  have hV0 : (V : ℚ) ≠ 0 := by exact_mod_cast hVpos.ne'
  have key : (5 : ℚ) / n = 1 / x + 1 / (U * t) + 1 / (V * t) := by
    have e1 : (n : ℚ) + d = 5 * x := by exact_mod_cast hxeq
    have e2 : (u : ℚ) + v = d * t := by exact_mod_cast hteq
    have e3 : (n : ℚ) * x = u * U := by exact_mod_cast hUeq
    have e4 : (n : ℚ) * x = v * V := by exact_mod_cast hVeq
    field_simp
    ring_nf
    linear_combination (-(U : ℚ) * V * t) * e1 - (U : ℚ) * V * e2 - (V : ℚ) * e3 - (U : ℚ) * e4
  have htargetq : (5 : ℚ) * x * (U * t) * (V * t) =
      n * (x * (U * t) + (U * t) * (V * t) + (V * t) * x) := by
    have hnq : (n : ℚ) ≠ 0 := hn0
    have hxq : (x : ℚ) ≠ 0 := hx0
    have hyq : (U * t : ℚ) ≠ 0 := mul_ne_zero hU0 ht0
    have hzq : (V * t : ℚ) ≠ 0 := mul_ne_zero hV0 ht0
    field_simp at key
    linear_combination (t : ℚ) * key
  exact_mod_cast htargetq

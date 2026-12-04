import OMAStatements.S_mse_991947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_991947.main := by
  intro a b c ha hb hc h
  rcases ha.eq_two_or_odd' with rfl | hao
  · norm_num at h
    have hlt : b < c := by
      by_contra hh
      push_neg at hh
      have := Nat.pow_le_pow_left hh 2
      omega
    have h1 : (b + 1) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hlt 2
    have h2 := hb.two_le
    nlinarith
  rcases hb.eq_two_or_odd' with rfl | hbo
  · norm_num at h
    have hlt : a < c := by
      by_contra hh
      push_neg at hh
      have := Nat.pow_le_pow_left hh 2
      omega
    have h1 : (a + 1) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hlt 2
    have h2 := ha.two_le
    nlinarith
  have hc2 : Even (c ^ 2) := by
    rw [← h]
    exact hao.pow.add_odd hbo.pow
  have hce : Even c := (Nat.even_pow.mp hc2).1
  have hc2e : c = 2 := (Nat.Prime.even_iff hc).mp hce
  subst hc2e
  have h1 := ha.two_le
  have h2 := hb.two_le
  nlinarith

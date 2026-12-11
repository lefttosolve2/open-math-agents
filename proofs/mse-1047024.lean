import OMAStatements.S_mse_1047024
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1047024.main := by
  intro K _ _ h
  obtain ⟨g, hg⟩ := h.exists_zsmul_surjective
  have hg0 : g ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := hg 1
    have hk' : k • g = 1 := hk
    rw [h0, smul_zero] at hk'
    exact zero_ne_one hk'
  obtain ⟨k, hk⟩ := hg (g / 2)
  have hk' : k • g = g / 2 := hk
  rw [zsmul_eq_mul] at hk'
  have h2 : (2 * (k : K) - 1) * g = 0 := by linear_combination 2 * hk'
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have h4 : ((2 * k - 1 : ℤ) : K) = 0 := by
      push_cast
      exact h3
    have h5 := Int.cast_eq_zero.1 h4
    omega
  · exact hg0 h3

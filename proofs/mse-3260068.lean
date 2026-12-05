import OMAStatements.S_mse_3260068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3260068.main := by
  intro a b c d ha hb hc hd hA hC n
  obtain ⟨a', ha'⟩ := hA
  obtain ⟨c', hc'⟩ := hC
  have hD : a * d - b * c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha'
    linarith
  have key : a' * d - c' * b = 1 := by
    apply mul_left_cancel₀ hD
    calc (a * d - b * c) * (a' * d - c' * b) = ((a * d - b * c) * a') * d - ((a * d - b * c) * c') * b := by ring
      _ = a * d - c * b := by rw [← ha', ← hc']
      _ = (a * d - b * c) * 1 := by ring
  apply Int.isCoprime_iff_gcd_eq_one.mp
  refine ⟨-c', a', ?_⟩
  linear_combination key - c' * (n : ℤ) * ha' + a' * (n : ℤ) * hc'

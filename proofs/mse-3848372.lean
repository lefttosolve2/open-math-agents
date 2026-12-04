import OMAStatements.S_mse_3848372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3848372.main := by
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, hy, h⟩
    refine ⟨hx, hy, ?_⟩
    by_contra hc
    push_neg at hc
    have hx2 : 2 ≤ x := by omega
    have hy2 : 2 ≤ y := by omega
    have a1 : x ^ 2 ≤ x ^ y := Nat.pow_le_pow_right hx hy2
    have a2 : y ^ 2 ≤ y ^ x := Nat.pow_le_pow_right hy hx2
    nlinarith
  · rintro ⟨hx, hy, h | h⟩
    · subst h
      refine ⟨hx, hy, ?_⟩
      simp
    · subst h
      refine ⟨hx, hy, ?_⟩
      simp

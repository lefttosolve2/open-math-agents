import OMAStatements.S_mo_444926
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hnq : n = q := by
    by_contra hne
    have hsqne : ((n : ℝ) ^ 2 - (q : ℝ) ^ 2) ≠ 0 := by
      intro h0
      have h1 : (n : ℝ) ^ 2 = (q : ℝ) ^ 2 := by linarith
      have h2 : (n : ℝ) = (q : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) q]
      exact hne (Nat.cast_injective h2)
    have hrat : ((((p : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((n : ℚ) ^ 2 - (q : ℚ) ^ 2) : ℚ) : ℝ) = alpha := by
      push_cast
      rw [div_eq_iff hsqne]
      linarith
    exact ha ⟨((p : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((n : ℚ) ^ 2 - (q : ℚ) ^ 2), hrat⟩
  subst hnq
  have hm2 : (m : ℝ) ^ 2 = (p : ℝ) ^ 2 := by linarith
  have hm : (m : ℝ) = (p : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) p]
  exact ⟨Nat.cast_injective hm, rfl⟩

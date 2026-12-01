import OMAStatements.S_mo_161917
import Mathlib

open OMA.S_mo_161917

theorem OMA.solution : type_of% @OMA.S_mo_161917.main := by
  intro n₁ n₂ L C F h1 h2 hF _
  have hc := Fintype.card_le_of_injective F hF
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hc
  have hpos : (0 : ℝ) < ((n₁ * n₂ : ℕ) : ℝ) := by
    have : 0 < n₁ * n₂ := Nat.mul_pos h1 h2
    exact_mod_cast this
  have hle : ((n₁ * n₂ : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hc
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2, ← Real.log_pow]
  exact Real.log_le_log hpos hle

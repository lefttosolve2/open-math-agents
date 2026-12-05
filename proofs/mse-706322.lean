import OMAStatements.S_mse_706322
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_706322.main := by
  intro n V _ _ _ hn L hL
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 : Module.finrank ℝ (LinearMap.range L) ≤ 1 := by
    have h := Submodule.finrank_le (LinearMap.range L)
    simpa using h
  have h3 : 0 < Module.finrank ℝ (LinearMap.range L) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    exact hL (LinearMap.range_eq_bot.mp h0)
  omega

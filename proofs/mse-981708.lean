import OMAStatements.S_mse_981708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_981708.main := by
  intro h
  have hs : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1 / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := h.comp hs
  have hc : ((fun x : ℝ => (⌊x⌋ : ℝ) - x) ∘ fun n : ℕ => (n : ℝ) + 1 / 2) = fun _ => -(1 / 2 : ℝ) := by
    funext n
    have hf : ⌊(n : ℝ) + 1 / 2⌋ = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    simp only [Function.comp, hf]
    push_cast
    ring
  rw [hc] at h2
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  norm_num at h3

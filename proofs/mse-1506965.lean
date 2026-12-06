import OMAStatements.S_mse_1506965
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1506965.main := by
  intro f hf h0 h1
  have hc : IsClosed (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {0}) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hne : (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {0}).Nonempty := ⟨1, ⟨by norm_num, by norm_num⟩, h1⟩
  have hbdd : BddBelow (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {0}) := ⟨0, fun x hx => hx.1.1⟩
  have hmem := hc.csInf_mem hne hbdd
  exact ⟨sInf (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' {0}), hmem.1, hmem.2,
    fun x hx hfx => csInf_le hbdd ⟨hx, hfx⟩⟩

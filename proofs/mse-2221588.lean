import OMAStatements.S_mse_2221588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2221588.main := by
  intro a b f hf hne
  have hc : IsClosed (Set.Icc a b ∩ f ⁻¹' {0}) := by
    obtain ⟨u, hu, hue⟩ := continuousOn_iff_isClosed.mp hf {0} isClosed_singleton
    have : Set.Icc a b ∩ f ⁻¹' {0} = u ∩ Set.Icc a b := by rw [Set.inter_comm, hue]
    rw [this]
    exact hu.inter isClosed_Icc
  have hk : IsCompact (Set.Icc a b ∩ f ⁻¹' {0}) := isCompact_Icc.of_isClosed_subset hc Set.inter_subset_left
  exact ⟨sInf (Set.Icc a b ∩ f ⁻¹' {0}), hk.sInf_mem hne, fun x hx => csInf_le hk.bddBelow hx⟩

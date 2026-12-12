import OMAStatements.S_mse_1225405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1225405.main := by
  intro G _ H K hHK hN
  have key : ∀ g ∈ K, ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
    intro g hg h hh
    have := hN.conj_mem ⟨h, hHK hh⟩ (by simpa [Subgroup.mem_subgroupOf] using hh) ⟨g, hg⟩
    simpa [Subgroup.mem_subgroupOf] using this
  intro k hk
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · exact fun hh => key k hk h hh
  · intro hh
    have := key k⁻¹ (K.inv_mem hk) _ hh
    simpa [mul_assoc] using this

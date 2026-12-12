import OMAStatements.S_mse_322418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_322418.main := by
  intro G _ hc
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ Subgroup.center G := by
    by_contra h
    push_neg at h
    exact hc.1 ((Subgroup.eq_top_iff' _).mpr h)
  have hlt : Subgroup.center G < Subgroup.centralizer {g} := by
    refine lt_of_le_of_ne (Subgroup.center_le_centralizer {g}) ?_
    intro heq
    apply hg
    rw [heq]
    exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have htop := hc.2 _ hlt
  apply hg
  rw [Subgroup.mem_center_iff]
  intro h
  have hh : h ∈ Subgroup.centralizer {g} := by
    rw [htop]
    exact Subgroup.mem_top h
  exact Subgroup.mem_centralizer_singleton_iff.mp hh

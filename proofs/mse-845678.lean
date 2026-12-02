import OMAStatements.S_mse_845678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_845678.main := by
  intro G _ H hH
  obtain ⟨a, ha⟩ : ∃ a, a ∉ H := by
    by_contra h
    push_neg at h
    exact hH (eq_top_iff.2 fun x _ => h x)
  rw [eq_top_iff]
  intro g _
  by_cases hg : g ∈ H
  · have h1 : g * a ∈ Subgroup.closure ((H : Set G)ᶜ) :=
      Subgroup.subset_closure (fun h => ha ((H.mul_mem_cancel_left hg).1 h))
    have h2 : a ∈ Subgroup.closure ((H : Set G)ᶜ) := Subgroup.subset_closure ha
    have h3 := mul_mem h1 (inv_mem h2)
    simpa using h3
  · exact Subgroup.subset_closure hg

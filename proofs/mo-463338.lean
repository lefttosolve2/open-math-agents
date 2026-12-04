import OMAStatements.S_mo_463338
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by
  intro n d hnd v
  have hW : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
    intro h
    have h1 : (Set.range v).finrank ℝ ≤ Fintype.card (Fin n) := finrank_range_le_card v
    have h2 : (Set.range v).finrank ℝ = d := by
      unfold Set.finrank
      rw [h, finrank_top, Module.finrank_fin_fun]
    rw [h2, Fintype.card_fin] at h1
    omega
  have hsub : {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} ⊆
      (Submodule.span ℝ (Set.range v) : Set (Fin d → ℝ)) := by
    rintro x ⟨-, c, -, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hvol : MeasureTheory.volume {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} = 0 :=
    MeasureTheory.measure_mono_null hsub
      (MeasureTheory.Measure.addHaar_submodule _ _ hW)
  refine ⟨?_, hvol⟩
  by_contra hne
  have hpos := MeasureTheory.Measure.measure_pos_of_nonempty_interior
    MeasureTheory.volume (Set.nonempty_iff_ne_empty.mpr hne)
  rw [hvol] at hpos
  exact lt_irrefl _ hpos

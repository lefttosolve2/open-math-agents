import OMAStatements.S_mo_463338
open OMA.S_mo_463338
open Set MeasureTheory
namespace OMAAux_S_mo_463338

theorem main_aux : ∀ (n d : ℕ) (hnd : n < d) (v : Fin n → (Fin d → ℝ)),
    interior {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} = ∅ ∧
    volume {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} = 0  := by
  intro n d hnd v
  set S := {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧ ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} with hS
  have hsub : S ⊆ (Submodule.span ℝ (Set.range v) : Set (Fin d → ℝ)) := by
    rintro x ⟨-, c, -, rfl⟩
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have htop : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
    intro h
    have h1 := finrank_range_le_card (R := ℝ) v
    rw [Set.finrank, h, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
    omega
  have h0 : volume S = 0 :=
    measure_mono_null hsub (Measure.addHaar_submodule volume _ htop)
  exact ⟨Measure.interior_eq_empty_of_null h0, h0⟩
end OMAAux_S_mo_463338

theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by exact @OMAAux_S_mo_463338.main_aux

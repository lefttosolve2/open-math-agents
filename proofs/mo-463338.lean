import OMAStatements.S_mo_463338
import Mathlib

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by
  intro n d hnd v
  set W := Submodule.span ℝ (Set.range v) with hW
  have hsub : {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} ⊆ (W : Set (Fin d → ℝ)) := by
    rintro x ⟨_, c, _, rfl⟩
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hne : W ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ W ≤ n := by
      have := finrank_range_le_card (R := ℝ) (b := v)
      simpa [Set.finrank] using this
    rw [htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  have h0 : volume (W : Set (Fin d → ℝ)) = 0 := Measure.addHaar_submodule volume W hne
  have hvol := measure_mono_null hsub h0
  refine ⟨?_, hvol⟩
  have hi : volume (interior {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i}) = 0 :=
    measure_mono_null interior_subset hvol
  exact (isOpen_interior.measure_eq_zero_iff volume).mp hi

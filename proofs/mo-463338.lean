import OMAStatements.S_mo_463338
import Mathlib

/-!
The set lies in the span `W` of the `n` vectors `v i`, a subspace of dimension at most
`n < d`, hence a proper subspace of `ℝ^d`, which is Lebesgue-null. So the set is null, and a
null set has empty interior, since nonempty open sets have positive Lebesgue measure.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by
  intro n d hnd v
  let W : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ (Set.range v)
  have hW : W ≠ ⊤ := by
    intro h
    have h1 : Module.finrank ℝ W ≤ n :=
      (finrank_range_le_card (R := ℝ) v).trans_eq (Fintype.card_fin n)
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    omega
  have hsub : {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} ⊆ (W : Set (Fin d → ℝ)) := by
    rintro x ⟨_, c, _, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hvol := measure_mono_null hsub (Measure.addHaar_submodule volume W hW)
  refine ⟨Set.not_nonempty_iff_eq_empty.mp fun h => ?_, hvol⟩
  exact (Measure.measure_pos_of_nonempty_interior volume h).ne' hvol

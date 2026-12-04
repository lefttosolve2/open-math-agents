import OMAStatements.S_mo_227954
import Mathlib

-- Pick a pointwise minimiser of each finite row; it minimises the weighted sum.
theorem OMA.solution : type_of% @OMA.S_mo_227954.main := by
  intro n k g weight hw
  have h : ∀ t, ∃ u : Fin (k+1), ∀ v, g t u ≤ g t v := by
    intro t
    obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ (g t) Finset.univ_nonempty
    exact ⟨u, fun v => hu v (Finset.mem_univ v)⟩
  choose u hu using h
  refine ⟨u, hu, fun v => Finset.sum_le_sum fun t _ => ?_⟩
  exact mul_le_mul_of_nonneg_left (hu t (v t)) (hw t)

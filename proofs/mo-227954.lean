import OMAStatements.S_mo_227954
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227954.main := by
  intro n k g weight hw
  have hmin : ∀ t, ∃ u : Fin (k + 1), ∀ v, g t u ≤ g t v := by
    intro t
    obtain ⟨u, -, hu⟩ := Finset.exists_min_image Finset.univ (g t) Finset.univ_nonempty
    exact ⟨u, fun v => hu v (Finset.mem_univ v)⟩
  choose u hu using hmin
  refine ⟨u, fun t v => hu t v, fun v => ?_⟩
  exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hu t (v t)) (hw t)

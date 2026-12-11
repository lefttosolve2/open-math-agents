import OMAStatements.S_mse_3593906
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3593906.main := by
  intro A
  have hm : Monotone (fun n : ℕ => A ∩ Set.Ioo (-(n : ℝ)) n) := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ⟨hx.1, Set.Ioo_subset_Ioo (neg_le_neg hmn') hmn' hx.2⟩
  have hU : (⋃ n : ℕ, A ∩ Set.Ioo (-(n : ℝ)) n) = A := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioo]
    constructor
    · rintro ⟨n, hx, _⟩
      exact hx
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, hx, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := MeasureTheory.volume) hm
  have hU2 : MeasureTheory.volume (⋃ n : ℕ, A ∩ Set.Ioo (-(n : ℝ)) n) = MeasureTheory.volume A := by rw [hU]
  rw [← hU2]
  exact h

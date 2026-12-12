import OMAStatements.S_arxiv_2610_22829
import Mathlib

open OMA.S_arxiv_2610_22829 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22829.main := by
  intro d V h
  rw [convexHull_eq_union] at h
  simp only [Set.mem_iUnion] at h
  obtain ⟨t, hts, hai, h0⟩ := h
  refine ⟨t, by exact_mod_cast hts, ?_, h0⟩
  have h1 := hai.card_le_finrank_succ
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → Fin d → ℝ)))
  simp only [Module.finrank_fin_fun, Fintype.card_coe] at h1 h2
  omega

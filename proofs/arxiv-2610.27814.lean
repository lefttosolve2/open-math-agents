import OMAStatements.S_arxiv_2610_27814
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_27814.main := by
  intro a b rLeft r rRight z l k ha hb h1 h2 t
  dsimp [OMA.S_arxiv_2610_27814.companion, OMA.S_arxiv_2610_27814.cubic]
  field_simp at h1 h2 ⊢
  by_contra h_c; push_neg at h_c
  grind

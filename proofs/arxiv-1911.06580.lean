import OMAStatements.S_arxiv_1911_06580
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_06580.main := by
  intro V W _ _ _ _ pairV pairW _ _ φ scale _ hφ
  ext x
  apply pairV.injective
  ext y
  simp [hφ]

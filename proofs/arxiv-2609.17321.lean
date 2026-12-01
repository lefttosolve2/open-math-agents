import OMAStatements.S_arxiv_2609_17321
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_17321.main := by
  intro q α β i j hq hα hβ
  have hs : 0 < α + β := by linarith
  have h : q ^ (α / (α + β) * (i / α) + β / (α + β) * (j / β)) ≤
      α / (α + β) * q ^ (i / α) + β / (α + β) * q ^ (j / β) :=
    (convexOn_rpow_left hq).2 (Set.mem_univ _) (Set.mem_univ _) (by positivity)
      (by positivity) (by field_simp)
  have e : α / (α + β) * (i / α) + β / (α + β) * (j / β) = (i + j) / (α + β) := by
    field_simp
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hs.le
  calc (α + β) * q ^ ((i + j) / (α + β))
      ≤ (α + β) * (α / (α + β) * q ^ (i / α) + β / (α + β) * q ^ (j / β)) := h2
    _ = α * q ^ (i / α) + β * q ^ (j / β) := by
      field_simp

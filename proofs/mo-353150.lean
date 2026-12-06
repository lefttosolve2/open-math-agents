import OMAStatements.S_mo_353150

open OMA.S_mo_353150

private lemma tr3 : tableaux [3] row = 1 := by decide
private lemma tr12 : tableaux [1, 2] row = 1 := by decide
private lemma tr111 : tableaux [1, 1, 1] row = 1 := by decide

private lemma th3 : tableaux [3] hook = 1 := by decide
private lemma th12 : tableaux [1, 2] hook = 2 := by decide
private lemma th111 : tableaux [1, 1, 1] hook = 2 := by decide

private lemma tc3 : tableaux [3] column = 1 := by decide
private lemma tc12 : tableaux [1, 2] column = 1 := by decide
private lemma tc111 : tableaux [1, 1, 1] column = 1 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  intro x y z
  refine ⟨?_, ?_, ?_⟩
  · simp only [expand, tr3, tr12, tr111, schur3, schur21]
    push_cast
    ring
  · simp only [expand, th3, th12, th111, schur3, schur21]
    push_cast
    ring
  · simp only [expand, tc3, tc12, tc111, schur3, schur21]
    push_cast
    ring

import OMAStatements.S_arxiv_1901_01746

-- Proof against a statement another account has sent (pull request 128849); not merged yet.
-- In the Clifford algebra x y + y x = polar q x y, which is zero here.

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_01746.main := by
  intro F _ V _ _ q x y h
  have h1 := CliffordAlgebra.ι_mul_ι_add_swap (Q := q) x y
  rw [h, map_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1

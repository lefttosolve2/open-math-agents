import OMAStatements.S_arxiv_2610_27814
open OMA.S_arxiv_2610_27814 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_27814.main := by
  intro a b rL r rR z l k ha hb h1 h2 t
  have hk : k = l + (rL / a + 2 * (1 / a + 1 / b) * r + rR / b) / 2 := by linarith
  have key : (rR / b - rL / a) * (1 / a + 1 / b) = 0 := by
    linear_combination 2 * h2 - (1 / b - 1 / a) * h1
  rcases mul_eq_zero.mp key with h | h
  · have hr : rR = rL * b / a := by
      field_simp at h ⊢
      linarith
    subst hr
    subst hk
    unfold companion cubic
    field_simp
    ring
  · have hb' : b = -a := by
      field_simp at h
      linarith
    subst hb'
    subst hk
    unfold companion cubic
    field_simp
    ring

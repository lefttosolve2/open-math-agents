import OMAStatements.S_arxiv_1905_12025

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12025.main := by
  intro G H _ _ factors π θ
  induction factors using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton l g ih =>
    intro hyp
    have ih' := ih (fun left right g' h => hyp left (right ++ [g]) g' (by simp [h]))
    have hg := hyp l [] g (by simp)
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.prod_cons,
      map_mul, ih', hg, List.prod_append, List.prod_singleton, map_mul]
    group

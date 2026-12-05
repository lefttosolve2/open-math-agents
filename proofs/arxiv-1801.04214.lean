import OMAStatements.S_arxiv_1801_04214

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have hm : Squarefree (2 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  have hu := (h 3 2 2 0 1 (by decide) (by decide) hm).mpr ⟨0, 0, by norm_num, by norm_num⟩
  have hn := Zsqrtd.norm_eq_one_iff.mpr hu
  norm_num [Zsqrtd.norm] at hn

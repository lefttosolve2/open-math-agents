import OMAStatements.S_arxiv_2003_12123
open OMA.S_arxiv_2003_12123

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := by
  intro n lt h
  obtain ⟨horder, hnat, hint⟩ := h
  letI : IsStrictOrder (Fin n) lt := horder
  have step {a b c : Fin n} (hab : lt a b) (hbc : lt b c) : lt a c :=
    IsTrans.trans a b c hab hbc
  have flip {a b : Fin n} (hab : Inc lt a b) : Inc lt b a :=
    ⟨hab.1.symm, hab.2.2, hab.2.1⟩
  constructor
  · rintro ⟨a, b, c, d, hba, hcb, had, hdc⟩
    have hdb : Inc lt d b := by
      refine ⟨?_, fun h => had.2.2 (step h hba), fun h => hdc.2.2 (step hcb h)⟩
      intro he
      exact had.2.2 (by simpa only [he] using hba)
    exact (not_lt_of_ge (hint _ _ _ hba hdb (flip had)).1.le)
      (hint _ _ _ hcb hdc hdb).2
  · rintro ⟨a, b, c, d, hba, hdc, hcb, had⟩
    have hac : a ≠ c := by
      intro he
      exact hcb.2.2 (by simpa only [he] using hba)
    have hca : Inc lt c a := ⟨hac.symm,
      fun h => had.2.2 (step hdc h), fun h => hcb.2.2 (step hba h)⟩
    exact (not_lt_of_ge (hint _ _ _ hba hcb hca).2.le)
      (hint _ _ _ hdc had (flip hca)).2

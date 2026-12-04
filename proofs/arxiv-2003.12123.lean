import OMAStatements.S_arxiv_2003_12123
import Mathlib

open OMA.S_arxiv_2003_12123 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := by
  intro n lt ⟨hso, hlt, hax⟩
  have tr : ∀ a b c, lt a b → lt b c → lt a c := fun a b c h1 h2 => hso.toIsTrans.trans a b c h1 h2
  have isym : ∀ a b, Inc lt a b → Inc lt b a := by
    rintro a b ⟨h1, h2, h3⟩; exact ⟨Ne.symm h1, h3, h2⟩
  constructor
  · rintro ⟨a, b, c, d, hba, hcb, had, hdc⟩
    have hdb : Inc lt d b := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact had.2.2 hba
      · intro h; exact had.2.2 (tr d b a h hba)
      · intro h; exact hdc.2.2 (tr c b d hcb h)
    have e1 := hax d c b hcb hdc hdb
    have e2 := hax d b a hba hdb (isym _ _ had)
    exact absurd (e1.2.trans e2.1) (lt_irrefl d)
  · rintro ⟨a, b, c, d, hba, hdc, hcb, had⟩
    have hca : Inc lt c a := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact hcb.2.2 hba
      · intro h; exact had.2.2 (tr d c a hdc h)
      · intro h; exact hcb.2.2 (tr b a c hba h)
    have e1 := hax c b a hba hcb hca
    have e2 := hax a d c hdc had (isym _ _ hca)
    exact absurd (e1.2.trans e2.2) (lt_irrefl c)

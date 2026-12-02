import OMAStatements.S_arxiv_2003_12123
import Mathlib

open OMA.S_arxiv_2003_12123

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := by
  intro n lt ⟨hso, _, hnat⟩
  have htrans : ∀ {x y z}, lt x y → lt y z → lt x z := fun h1 h2 => hso.toIsTrans.trans _ _ _ h1 h2
  have hinc_symm : ∀ {x y}, Inc lt x y → Inc lt y x :=
    fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩
  constructor
  · rintro ⟨a, b, c, d, hba, hcb, had, hdc⟩
    have hda := hinc_symm had
    have hdb : Inc lt d b := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact hda.2.1 hba
      · intro h; exact hda.2.1 (htrans h hba)
      · intro h; exact hdc.2.2 (htrans hcb h)
    have h1 := (hnat d c b hcb hdc hdb).2
    have h2 := (hnat d b a hba hdb hda).1
    exact lt_asymm h1 h2
  · rintro ⟨a, b, c, d, hba, hdc, hcb, had⟩
    have hac : Inc lt a c := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact hcb.2.2 hba
      · intro h; exact hcb.2.2 (htrans hba h)
      · intro h; exact had.2.2 (htrans hdc h)
    have hca := hinc_symm hac
    have h1 := (hnat c b a hba hcb hca).2
    have h2 := (hnat a d c hdc had hac).2
    exact lt_asymm h1 h2

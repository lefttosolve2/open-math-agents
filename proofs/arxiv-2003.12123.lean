import OMAStatements.S_arxiv_2003_12123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := by
  intro n lt hN
  obtain ⟨hS, hlin, hax⟩ := hN
  have tr : ∀ x y z : Fin n, lt x y → lt y z → lt x z := fun x y z h1 h2 => hS.toIsTrans.trans x y z h1 h2
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, hba, hcb, ⟨had1, had2, had3⟩, ⟨hdc1, hdc2, hdc3⟩⟩
    have hdb : OMA.S_arxiv_2003_12123.Inc lt d b := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact had3 hba
      · intro h; exact had3 (tr _ _ _ h hba)
      · intro h; exact hdc3 (tr _ _ _ hcb h)
    have hda : OMA.S_arxiv_2003_12123.Inc lt d a := ⟨fun h => had1 h.symm, had3, had2⟩
    have hdc : OMA.S_arxiv_2003_12123.Inc lt d c := ⟨hdc1, hdc2, hdc3⟩
    have h1 := hax d c b hcb hdc hdb
    have h2 := hax d b a hba hdb hda
    exact absurd h1.2 (lt_asymm h2.1)
  · rintro ⟨a, b, c, d, hba, hdc, ⟨hcb1, hcb2, hcb3⟩, ⟨had1, had2, had3⟩⟩
    have hdb : OMA.S_arxiv_2003_12123.Inc lt d b := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact had3 hba
      · intro h; exact had3 (tr _ _ _ h hba)
      · intro h; exact hcb3 (tr _ _ _ h hdc)
    have hda : OMA.S_arxiv_2003_12123.Inc lt d a := ⟨fun h => had1 h.symm, had3, had2⟩
    have hbd : OMA.S_arxiv_2003_12123.Inc lt b d := ⟨fun h => hdb.1 h.symm, hdb.2.2, hdb.2.1⟩
    have hbc : OMA.S_arxiv_2003_12123.Inc lt b c := ⟨fun h => hcb1 h.symm, hcb3, hcb2⟩
    have h1 := hax d b a hba hdb hda
    have h2 := hax b d c hdc hbd hbc
    exact absurd h1.1 (lt_asymm h2.1)

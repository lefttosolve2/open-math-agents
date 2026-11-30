import OMAStatements.S_arxiv_2003_12123
import Mathlib

open OMA.S_arxiv_2003_12123

namespace OMA.P_arxiv_2003_12123

lemma inc_symm {n : ℕ} {lt : Fin n → Fin n → Prop} {a b : Fin n} (h : Inc lt a b) :
    Inc lt b a :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

end OMA.P_arxiv_2003_12123

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := by
  intro n lt hP
  obtain ⟨hso, _hlin, hcond⟩ := hP
  have := hso
  have htr : ∀ x y z : Fin n, lt x y → lt y z → lt x z := fun x y z h1 h2 => trans_of lt h1 h2
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, hba, hcb, had, hdc⟩
    have hdb : Inc lt d b := by
      refine ⟨?_, ?_, ?_⟩
      · intro h
        subst h
        exact had.2.2 hba
      · exact fun h => had.2.2 (htr _ _ _ h hba)
      · exact fun h => hdc.2.2 (htr _ _ _ hcb h)
    have h1 := hcond d b a hba hdb (OMA.P_arxiv_2003_12123.inc_symm had)
    have h2 := hcond d c b hcb hdc hdb
    exact absurd h1.1 (not_lt.2 h2.2.le)
  · rintro ⟨a, b, c, d, hba, hdc, hcb, had⟩
    have hca : Inc lt c a := by
      refine ⟨?_, ?_, ?_⟩
      · intro h
        subst h
        exact had.2.2 hdc
      · exact fun h => had.2.2 (htr _ _ _ hdc h)
      · exact fun h => hcb.2.2 (htr _ _ _ hba h)
    have h1 := hcond c b a hba hcb hca
    have h2 := hcond a d c hdc had (OMA.P_arxiv_2003_12123.inc_symm hca)
    exact absurd h1.2 (not_lt.2 h2.2.le)

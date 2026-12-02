import OMAStatements.S_arxiv_2003_12123
import Mathlib

-- Problem: natural unit interval orders avoid (3+1) and (2+2) (arXiv 2003.12123)
-- Transitivity forces the remaining pairs in each pattern to be incomparable; the defining
-- axiom (x ≺ y, z ∼ x, z ∼ y ⇒ x < z < y numerically) applied twice then gives d < b < d.

namespace OMA.P2003_12123

open OMA.S_arxiv_2003_12123

theorem inc_symm {n : ℕ} {lt : Fin n → Fin n → Prop} {a b : Fin n} (h : Inc lt a b) :
    Inc lt b a := ⟨h.1.symm, h.2.2, h.2.1⟩

end OMA.P2003_12123

open OMA.S_arxiv_2003_12123 OMA.P2003_12123 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := by
  intro n lt ⟨hso, _, hax⟩
  have trans : ∀ a b c : Fin n, lt a b → lt b c → lt a c := fun a b c =>
    hso.toIsTrans.trans a b c
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d, hba, hcb, had, hdc⟩
    have hca := trans c b a hcb hba
    -- d is incomparable to b
    have hdb : Inc lt d b := by
      refine ⟨?_, fun h => ?_, fun h => ?_⟩
      · rintro rfl; exact hdc.2.2 hcb
      · exact had.2.2 (trans d b a h hba)
      · exact hdc.2.2 (trans c b d hcb h)
    have h1 := hax d c b hcb (inc_symm (inc_symm hdc)) hdb
    have h2 := hax d b a hba hdb (inc_symm had)
    exact absurd (lt_trans h1.2 h2.1) (lt_irrefl _)
  · rintro ⟨a, b, c, d, hba, hdc, hcb, had⟩
    have hbd : Inc lt b d := by
      refine ⟨?_, fun h => ?_, fun h => ?_⟩
      · rintro rfl; exact hcb.2.2 hdc
      · exact hcb.2.2 (trans b d c h hdc)
      · exact had.2.2 (trans d b a h hba)
    have hbc : Inc lt b c := inc_symm hcb
    have hda : Inc lt d a := inc_symm had
    have hdb : Inc lt d b := inc_symm hbd
    have h1 := hax d b a hba hdb hda
    have h2 := hax b d c hdc hbd hbc
    exact absurd (lt_trans h1.1 h2.1) (lt_irrefl _)

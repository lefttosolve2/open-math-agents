import OMAStatements.S_arxiv_1912_05363
import Mathlib

/-!
After unfolding the definitions, the first two identities are the two hypotheses multiplied by
`-Gamma` and by `-gamma`; the last four are identities of commutative rings.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05363.main := by
  intro R _ P gamma Gamma hg hG
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-Gamma) * hg
  · linear_combination (-gamma) * hG
  · ring
  · ring
  · ring
  · ring

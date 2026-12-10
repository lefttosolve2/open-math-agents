import OMAReductions.R_oeis_a367742_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_oeis_a367742_R1.H1 states the same proposition as OMA.R_oeis_a301743_R1.H1,
-- solved in proofs/oeis-a301743.R1.H1.lean (LTS 265b211). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/265b21151df33a821001ff8d605778646a2805aa/proofs/oeis-a301743.R1.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_oeis_a367742_R1.H1 := by
  obtain ⟨f, _, _, hf⟩ :=
    OMA.R_oeis_a367742_R1.exists_strictMono_valid_from_digit 1 (by decide) (by decide)
  exact ⟨f, hf⟩

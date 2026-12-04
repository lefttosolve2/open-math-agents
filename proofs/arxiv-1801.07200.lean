import OMAStatements.S_arxiv_1801_07200
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07200.main := by

  intro n l e _ _ _ charge _ tableau k _ i j _
  unfold OMA.S_arxiv_1801_07200.onWall OMA.S_arxiv_1801_07200.addableResidue
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linear_combination hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by linear_combination hm⟩

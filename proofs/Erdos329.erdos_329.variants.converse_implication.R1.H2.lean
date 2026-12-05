import OMAReductions.R_Erdos329_erdos_329_variants_converse_implication_R1
import Mathlib

-- Credit: @wqty123

open OMA.R_Erdos329_erdos_329_variants_converse_implication_R1 in
theorem OMA.solution : OMA.R_Erdos329_erdos_329_variants_converse_implication_R1.H2 := by
  intro S c hne hc hub hsup
  have hle : sSup S ≤ c := csSup_le hne hub
  rw [hsup] at hle
  linarith

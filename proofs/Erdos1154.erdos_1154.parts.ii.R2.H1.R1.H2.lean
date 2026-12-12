import OMAReductions.R_Erdos1154_erdos_1154_parts_ii_R2_H1_R1

open MeasureTheory

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_ii_R2_H1_R1.H2 := by
  intro A a h
  rw [dimH_iUnion]
  exact iSup_le h

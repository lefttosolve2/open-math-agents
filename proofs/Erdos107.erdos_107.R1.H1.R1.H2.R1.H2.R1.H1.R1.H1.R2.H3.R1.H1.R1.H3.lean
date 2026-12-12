import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H1_R1.H3 := by
  intro g packet _ _ _ _ _ h567 _ h789 _ h569 _ h568
  have p := packet 5 6 7 8 (by decide) (by decide) (by decide)
  have q := packet 5 7 8 9 (by decide) (by decide) (by decide)
  have r := packet 5 6 8 9 (by decide) (by decide) (by decide)
  clear packet
  -- The first two packets force g 5 7 8 and then g 5 8 9 to be false.
  -- The last packet cannot begin with false, true, false.
  grind only

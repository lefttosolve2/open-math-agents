import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3

-- Step Erdos1191.erdos_1191.parts.i.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1191.erdos_1191.parts.i.R1.H2.R3
-- Credit: @xiehaifeng717-ui
-- H2 := ∀ (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p],     (S.filter p).card = ((↑S : Set ℕ) ∩ {a : ℕ | p a}).ncard

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3.H2 :=
  OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3.bridge


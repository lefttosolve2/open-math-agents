import OMAReductions.R_oeis_a302092_R1

-- Step oeis-a302092.R1.H2: hypothesis H2 of reduction oeis-a302092.R1
-- Credit: @xiehaifeng717-ui
-- H2 := ((∃ n, _root_.OMA.S_oeis_a302092.a n = 4) ∧ _root_.OMA.S_oeis_a302092.IsSemiprime 4) ∧   ((∃ n, _root_.OMA.S_oeis_a302092.a n = 25) ∧ _root_.OMA.S_oeis_a302092.IsSemiprime 25)

theorem OMA.solution : OMA.R_oeis_a302092_R1.H2 :=
  OMA.R_oeis_a302092_R1.h2_true


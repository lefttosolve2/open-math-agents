import OMAReductions.R_oeis_a270360_R1

-- Step oeis-a270360.R1.H1: hypothesis H1 of reduction oeis-a270360.R1
-- Credit: @theopavlove
-- The reduction module proves this hypothesis outright, as `obstruction`; this step cites it.

theorem OMA.solution : OMA.R_oeis_a270360_R1.H1 := OMA.R_oeis_a270360_R1.obstruction

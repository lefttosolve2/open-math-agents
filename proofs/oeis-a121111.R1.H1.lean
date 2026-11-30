import OMAReductions.R_oeis_a121111_R1
-- Step oeis-a121111.R1.H1: hypothesis H1 of reduction oeis-a121111.R1
-- Credit: @ehsanmok
-- Direct kernel evaluation: for every n <= 300 the 11-fold iterated digit product is below 10.

open OMA.S_oeis_a121111

theorem OMA.Aoeis_a121111H1.check : (List.range 301).all (fun n => decide (dp^[11] n < 10)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a121111_R1.H1 := by
  intro n hn _ _
  have h := List.all_eq_true.mp OMA.Aoeis_a121111H1.check n (List.mem_range.mpr (by omega))
  simpa using h

import OMAReductions.R_oeis_a020735_R2

/-!
The range up to 10004 is already established inside the reduction file from an explicit witness
table checked by the kernel; this step re-exports that theorem.
-/

theorem OMA.solution : OMA.R_oeis_a020735_R2.H1 :=
  OMA.R_oeis_a020735_R2.Tab.finite_part

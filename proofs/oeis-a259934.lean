import OMAStatements.S_oeis_a259934
import Mathlib

open OMA.S_oeis_a259934 in
theorem OMA.solution : type_of% @OMA.S_oeis_a259934.main := by
  intro a h0 hrec k hk
  have h1 := hrec (k + 1) (by omega)
  have h2 := hrec (k + 2) (by omega)
  rw [show k + 1 - 1 = k by omega] at h1
  rw [show k + 2 - 1 = k + 1 by omega] at h2
  have hd : d (a (k + 2)) = d (a (k + 1)) := by omega
  have e : a (k + 2) = a (k + 1) + d (a (k + 1)) := by omega
  rw [← e, hd]

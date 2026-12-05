import OMAReductions.R_oeis_a362001_R1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a362001_R1.H1 := by
  have check : ∀ i : Fin 23,
      (Nat.digits 10 ((i.val + 328) ^ 2)).Sublist (Nat.digits 10 (1 <<< (i.val + 328))) :=
    by decide
  intro k hk
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
  let i : Fin 23 := ⟨k - 328, by omega⟩
  have hi : i.val + 328 = k := Nat.sub_add_cancel hlo
  simpa only [Nat.shiftLeft_eq, one_mul, hi] using check i

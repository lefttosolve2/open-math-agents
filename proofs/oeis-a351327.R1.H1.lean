import OMAReductions.R_oeis_a351327_R1

open OMA.S_oeis_a351327

theorem OMA.solution : OMA.R_oeis_a351327_R1.H1 := by
  let trapped : List ℕ := [2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 36, 49, 64, 81, 256, 324, 576, 1296, 3600, 11664,
    20736, 44100, 63504, 129600]
  have closed : trapped.all (fun z => decide (f z ∈ trapped)) = true := by decide +kernel
  have avoids : 1 ∉ trapped := by decide +kernel
  have small : ∀ z : Fin 26, z.val = 0 ∨ f^[3] z.val = 1 ∨ z.val ∈ trapped := by decide +kernel
  intro k limit term
  rcases small ⟨k,by omega⟩ with zero | reached | start
  · exact (term.1.ne' zero).elim
  · exact reached
  · obtain ⟨i,hit⟩ := term.2
    have stays (j : ℕ) : f^[j] k ∈ trapped := by
      induction j with
      | zero => exact start
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        simpa using List.all_eq_true.mp closed _ ih
    exact (avoids (hit ▸ stays i)).elim

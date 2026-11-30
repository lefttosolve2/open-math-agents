import OMAReductions.R_oeis_a182049_R1

/-!
# oeis-a182049.R1.H1: 41! omits a digit

41! = 33452526613163807108170062053440751665152000000000 has no digit 9.
-/

theorem OMA.solution : OMA.R_oeis_a182049_R1.H1 := by
  have hf : Nat.factorial 41 = 33452526613163807108170062053440751665152000000000 := by
    decide +kernel
  show ¬ ∀ d < 10, d ∈ Nat.digits 10 (Nat.factorial 41)
  intro h
  have h9 := h 9 (by norm_num)
  rw [hf] at h9
  norm_num at h9

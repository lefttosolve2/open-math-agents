import OMAReductions.R_oeis_a254130_R1
import Mathlib

/-!
`16! = 20922789888000` has decimal digits among `0, 2, 7, 8, 9`, while `16` has digits `1, 6`.
-/

theorem OMA.solution : OMA.R_oeis_a254130_R1.H1 := by
  have hf : Nat.factorial 16 = 20922789888000 := by decide
  have h16 : Nat.digits 10 16 = [6, 1] := by norm_num
  have hd : Nat.digits 10 20922789888000 = [0, 0, 0, 8, 8, 8, 9, 8, 7, 2, 2, 9, 0, 2] := by
    norm_num
  intro d hmem
  change d ∈ Nat.digits 10 16 at hmem
  change d ∉ Nat.digits 10 (Nat.factorial 16)
  rw [hf, hd]
  rw [h16] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
  omega

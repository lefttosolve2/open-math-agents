import OMAReductions.R_oeis_a098034_R1
import Mathlib

/-!
The number has digit-square sum `119` and digit-square product `99225`, both of which divide it
(explicit quotients), and it contains the digit `5`.
-/

theorem OMA.solution : OMA.R_oeis_a098034_R1.H1 := by
  have hd : Nat.digits 10 1111111111131111131111111111175 = [5, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
    norm_num
  refine ⟨⟨by norm_num, ?_, ?_⟩, ?_⟩
  · unfold OMA.S_oeis_a098034.sumSqDigits
    rw [hd]
    exact ⟨9337068160765639757236227825, by norm_num⟩
  · unfold OMA.S_oeis_a098034.prodSqDigits
    rw [hd]
    exact ⟨11197894795979955969877663, by norm_num⟩
  · change 5 ∈ Nat.digits 10 1111111111131111131111111111175
    rw [hd]
    simp

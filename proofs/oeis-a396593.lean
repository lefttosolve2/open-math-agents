import OMAStatements.S_oeis_a396593
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a396593.main := by
  intro h
  refine ⟨fun k hk => ?_, fun k n h1 h2 => ?_⟩
  · have a := h k hk
    have b : OMA.S_oeis_a396593.diff (k+1) 0 = 1 := h (k+1) (by omega)
    have e : OMA.S_oeis_a396593.diff (k+1) 0 = (OMA.S_oeis_a396593.diff k 0 - OMA.S_oeis_a396593.diff k (0+1)) + (OMA.S_oeis_a396593.diff k (0+1) - OMA.S_oeis_a396593.diff k 0) := by
      rw [OMA.S_oeis_a396593.diff]
    simp only [zero_add] at e
    omega
  · simp only [OMA.S_oeis_a396593.diff]
    omega

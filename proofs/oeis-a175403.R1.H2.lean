import OMAReductions.R_oeis_a175403_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a175403_R1.H2 := by
  unfold OMA.R_oeis_a175403_R1.H2
  intro m n h
  unfold OMA.S_oeis_a175403.Needs at h ⊢
  refine ⟨?_, fun j hj => ?_⟩
  · have := h.1
    rwa [Function.iterate_succ_apply] at this
  · have := h.2 (j + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

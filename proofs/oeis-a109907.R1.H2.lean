import OMAReductions.R_oeis_a109907_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a109907_R1.H2 := by
  intro m q hq
  have hne : (OMA.S_oeis_a109907.cands m).Nonempty := ⟨q, hq⟩
  refine ⟨(OMA.S_oeis_a109907.cands m).sup id, ?_, ?_, ?_⟩
  · simp [OMA.S_oeis_a109907.step, hne]
  · obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup (OMA.S_oeis_a109907.cands m) hne id
    rw [hxe]
    unfold OMA.S_oeis_a109907.cands at hx
    exact (Finset.mem_filter.mp hx).2
  · exact Finset.le_sup (f := id) hq

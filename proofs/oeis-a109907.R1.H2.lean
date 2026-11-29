import OMAReductions.R_oeis_a109907_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a109907_R1.H2 := by
  unfold OMA.R_oeis_a109907_R1.H2
  intro m q hq
  have hne : (OMA.S_oeis_a109907.cands m).Nonempty := ⟨q, hq⟩
  refine ⟨(OMA.S_oeis_a109907.cands m).sup id, ?_, ?_, ?_⟩
  · unfold OMA.S_oeis_a109907.step
    rw [if_pos hne]
  · obtain ⟨r, hr, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [hsup]
    unfold OMA.S_oeis_a109907.cands at hr
    exact (Finset.mem_filter.1 hr).2
  · exact Finset.le_sup (f := id) hq

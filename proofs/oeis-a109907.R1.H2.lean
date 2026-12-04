import OMAReductions.R_oeis_a109907_R1

-- Credit: @eltociear
-- If q is a candidate then cands m is nonempty, so step m = some (sup of cands m); the sup of a
-- nonempty finset is one of its elements (hence prime) and bounds every element (so q ≤ sup).

open OMA.S_oeis_a109907 in
theorem OMA.solution : OMA.R_oeis_a109907_R1.H2 := by
  intro m q hq
  have hne : (cands m).Nonempty := ⟨q, hq⟩
  obtain ⟨r, hr, heq⟩ := Finset.exists_mem_eq_sup (cands m) hne id
  refine ⟨(cands m).sup id, by simp [step, hne], ?_, Finset.le_sup (f := id) hq⟩
  rw [heq]
  exact (Finset.mem_filter.mp hr).2

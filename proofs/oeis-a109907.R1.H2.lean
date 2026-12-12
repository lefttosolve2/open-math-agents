import OMAReductions.R_oeis_a109907_R1

-- Step oeis-a109907.R1.H2: hypothesis H2 of reduction oeis-a109907.R1
-- Credit: @3178617829-sketch
-- H2 := ∀ m q : ℕ, q ∈ cands m → ∃ r, step m = some r ∧ r.Prime ∧ q ≤ r

theorem OMA.solution : OMA.R_oeis_a109907_R1.H2 := by
  intro m q hq
  have hne : (OMA.S_oeis_a109907.cands m).Nonempty := ⟨q, hq⟩
  refine ⟨(OMA.S_oeis_a109907.cands m).sup id, ?_, ?_, ?_⟩
  · simp [OMA.S_oeis_a109907.step, hne]
  · have hmem : (OMA.S_oeis_a109907.cands m).sup id ∈ OMA.S_oeis_a109907.cands m := by
      have hmax : (OMA.S_oeis_a109907.cands m).sup id = (OMA.S_oeis_a109907.cands m).max' hne := by
        apply le_antisymm
        · exact Finset.sup_le fun x hx => Finset.le_max' _ x hx
        · exact Finset.le_sup (f := id) (Finset.max'_mem _ hne)
      rw [hmax]
      exact Finset.max'_mem _ hne
    exact (Finset.mem_filter.mp hmem).2
  · exact Finset.le_sup (f := id) hq


import OMAReductions.R_Erdos323_erdos_323_parts_i_R1_H2_R1

-- Step Erdos323.erdos_323.parts.i.R1.H2.R1.H2: hypothesis H2 of reduction Erdos323.erdos_323.parts.i.R1.H2.R1
-- Credit: @markgoho
-- H2 := ∀ k x l : ℕ, 1 ≤ k → l ≤ x →     (((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 x).filter       (fun v => ∑ i, v i ^ k ≤ x)).filter       (fun v => ∑ i, v i ^ k = l)).card =     {v : Fin k → ℕ | (∀ i, 0 < v i) ∧ ∑ i, v i ^ k = l}.ncard

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R1.H2 := by
  intro k x l hk hlx
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Finset.coe_filter, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hv, _⟩, hs⟩
    exact ⟨fun i => (hv i).1, hs⟩
  · rintro ⟨hpos, hs⟩
    refine ⟨⟨fun i => ⟨hpos i, ?_⟩, hs ▸ hlx⟩, hs⟩
    calc v i ≤ v i ^ k := Nat.le_self_pow (by omega) _
      _ ≤ ∑ j, v j ^ k := Finset.single_le_sum (f := fun j => v j ^ k) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = l := hs
      _ ≤ x := hlx

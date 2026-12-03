import OMAStatements.S_mo_215792
import Mathlib

/-!
Fix an initial state. The set of times at which the trajectory lies in `N` is closed and contains
`0`. At such a time the state is either interior to `N`, and continuity keeps the trajectory in
`N` nearby, or on the boundary, where the hypothesis gives a short forward time in `N`. Continuous
induction on the interval then covers every nonnegative time.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by
  intro X _ φ N Init h0 hadd hcont hN hInit hbd x hx t ht
  have hs : IsClosed {r : ℝ | φ r x ∈ N} := hN.preimage (hcont x)
  have key : Set.Icc 0 t ⊆ {r : ℝ | φ r x ∈ N} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hs.inter isClosed_Icc) ?_ ?_
    · change φ 0 x ∈ N
      rw [h0]
      exact hInit hx
    · rintro r ⟨hr, hr0, _⟩
      by_cases hint : φ r x ∈ interior N
      · have hopen : IsOpen {u : ℝ | φ u x ∈ interior N} :=
          isOpen_interior.preimage (hcont x)
        exact mem_nhdsWithin_of_mem_nhds
          (Filter.mem_of_superset (hopen.mem_nhds hint)
            fun u (hu : φ u x ∈ interior N) => (interior_subset hu : φ u x ∈ N))
      · have hfr : φ r x ∈ frontier N := by
          rw [hN.frontier_eq]
          exact ⟨hr, hint⟩
        obtain ⟨δ, hδ, hδN⟩ := hbd x hx r hr0 hfr
        refine Filter.mem_of_superset (Ioo_mem_nhdsGT (show r < r + δ by linarith)) ?_
        intro y hy
        have hy' : y - r ∈ Set.Ico 0 δ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have h1 := hδN (y - r) hy'
        rw [← hadd, sub_add_cancel] at h1
        exact h1
  exact key ⟨ht, le_rfl⟩

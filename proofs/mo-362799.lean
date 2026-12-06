import OMAStatements.S_mo_362799

theorem OMA.solution : type_of% @OMA.S_mo_362799.main := by
  intro P _ _
  classical
  refine ⟨⟨fun p => Pi.single p 1, ?_⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro f _
    rw [← Finset.univ_sum_single f]
    refine AddSubmonoid.sum_mem _ fun p _ => ?_
    have : Pi.single p (f p) = f p • (Pi.single p 1 : P → ℕ) := by
      funext x; by_cases hx : x = p <;> simp [hx, Pi.single_apply]
    rw [this]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self (f := fun p => (Pi.single p 1 : P → ℕ)) p)) _
  · intro a b
    constructor
    · intro h
      exact ⟨b - a, by funext x; simp [Nat.add_sub_cancel' (h x)]⟩
    · rintro ⟨c, rfl⟩
      intro x; simp
  · refine ⟨OrderEmbedding.ofMapLEIff (fun x y => if y ≤ x then 1 else 0) ?_⟩
    intro x y
    constructor
    · intro h
      have := h x
      simp at this
      by_contra hc
      simp [hc] at this
    · intro h z
      by_cases hz : z ≤ x
      · simp [hz, le_trans hz h]
      · simp [hz]

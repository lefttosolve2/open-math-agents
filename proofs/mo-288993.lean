import OMAStatements.S_mo_288993

/-!
# Proof for MathOverflow 288993

Unfolding `enumerate G` via `Finset.mem_biUnion`, `Finset.mem_image`, `Finset.mem_filter`, and
`Finset.mem_powerset` shows directly that `(s, t) ∈ enumerate G` holds if and only if `s` and `t`
are nonempty cliques whose elements are pairwise distinct and nonadjacent (`Disjoint s t` and
`∀ v ∈ s, ∀ w ∈ t, ¬ G.Adj v w`).
-/

/-- Proof of `OMA.S_mo_288993.main`: `enumerate G` captures all ordered pairs of nonempty
disjoint cliques with no edges between them. -/
theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  simp only [OMA.S_mo_288993.enumerate, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_powerset, Finset.subset_univ, true_and, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨s', ⟨hs'_ne, hs'_cl⟩, t', ⟨ht'_sub, ht'_ne, ht'_cl⟩, rfl, rfl⟩
    have hprop : ∀ w ∈ t', ∀ v ∈ s', v ≠ w ∧ ¬ G.Adj v w :=
      fun w hwt => (Finset.mem_filter.mp (ht'_sub hwt)).2
    refine ⟨hs'_ne, ht'_ne, hs'_cl, ht'_cl, Finset.disjoint_left.mpr ?_, ?_⟩
    · intro v hvs hvt
      exact (hprop v hvt v hvs).1 rfl
    · intro v hvs w hwt
      exact (hprop w hwt v hvs).2
  · rintro ⟨hs_ne, ht_ne, hs_cl, ht_cl, hdisj, hno_adj⟩
    refine ⟨s, ⟨hs_ne, hs_cl⟩, t, ⟨?_, ht_ne, ht_cl⟩, rfl, rfl⟩
    intro w hwt
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, fun v hvs => ⟨?_, hno_adj v hvs w hwt⟩⟩
    intro hvw
    subst hvw
    exact Finset.disjoint_left.mp hdisj hvs hwt

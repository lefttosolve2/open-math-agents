import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7

/-! Same statement as lower.R4.H2 on main; this reuses its proof (pair argument from lower.R2.card_bound_two,
@Mapika supremum step in #39906): any two distinct elements form a 2-AP. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7.H2 := by
  intro N
  apply csSup_le'
  rintro _ ⟨S, _, hf, rfl⟩
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have no {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (h : x < y) : False :=
    (by decide : ¬(2 : ℕ∞) ≤ 1) (hf _ (Set.pair_subset hx hy) (Nat.isAPOfLength_pair h))
  exact le_antisymm (le_of_not_gt (no hb ha)) (le_of_not_gt (no ha hb))

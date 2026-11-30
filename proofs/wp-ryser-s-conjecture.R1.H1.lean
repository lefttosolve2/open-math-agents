import OMAReductions.R_wp_ryser_s_conjecture_R1

/-!
Step wp-ryser-s-conjecture.R1.H1: the case where the edges of the `r`-partite `r`-uniform
hypergraph are pairwise disjoint.

Then the whole edge set is already a matching (`M = H`), and picking one vertex from each edge —
its unique vertex in part `0`, which exists because every edge meets every part in exactly one
vertex and `Fin r` is nonempty as `r ≥ 2` — gives a transversal `T` of size at most `|H|`, which
is `≤ (r - 1) * |M|` since `r - 1 ≥ 1`. The empty edge set is the trivial boundary case.
Credit: @jaxon-zhou
-/

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R1.H1 := by
  intro r hr V _ _ part H hH hdisj
  have hr0 : 0 < r := by omega
  let i0 : Fin r := ⟨0, hr0⟩
  -- every edge has a vertex in part `0`
  have key : ∀ p : {x // x ∈ H}, ∃ v, v ∈ p.1 ∧ part v = i0 := by
    intro p
    obtain ⟨w, hw, -⟩ := hH p.1 p.2 i0
    exact ⟨w, hw⟩
  let v' : {x // x ∈ H} → V := fun p => Classical.choose (key p)
  have hv' : ∀ p : {x // x ∈ H}, v' p ∈ p.1 := fun p =>
    (Classical.choose_spec (key p)).1
  refine ⟨H.attach.image v', ?_, H, Finset.Subset.refl H, hdisj, ?_⟩
  · -- one chosen vertex per edge meets every edge
    intro e he
    exact ⟨v' ⟨e, he⟩, Finset.mem_inter.mpr
      ⟨hv' ⟨e, he⟩, Finset.mem_image_of_mem v' (Finset.mem_attach H ⟨e, he⟩)⟩⟩
  · -- the transversal has at most one vertex per edge, and `r - 1 ≥ 1`
    calc (H.attach.image v').card
        ≤ H.attach.card := Finset.card_image_le
      _ = H.card := Finset.card_attach
      _ ≤ (r - 1) * H.card := Nat.le_mul_of_pos_left H.card (by omega)

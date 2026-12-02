import OMAStatements.S_mo_177853

open Set Metric Bornology

theorem OMA.solution : type_of% @OMA.S_mo_177853.main := by
  intro E _ _ _ hSurj C hAnti hClosed hConv hBound
  obtain ⟨R, hR⟩ := hBound
  let T := toWeakSpace ℝ E
  let D (n : ℕ) := T '' (C n ∩ closedBall 0 R)
  have hc (n : ℕ) : IsClosed (D n) := by
    have h := ((hConv n).inter (convex_closedBall (0 : E) R)).toWeakSpace_closure ℝ
    rw [((hClosed n).inter isClosed_closedBall).closure_eq] at h
    change IsClosed (T '' (C n ∩ closedBall 0 R))
    rw [h]
    exact isClosed_closure
  have hw : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ E) :=
    StrongDual.toWeakDual.surjective.comp (hSurj.comp T.symm.surjective)
  have hk (n : ℕ) : IsCompact (D n) := by
    rw [← (hc n).closure_eq]
    apply NormedSpace.isCompact_closure_of_isBounded
    · change IsBounded (T ⁻¹' (T '' (C n ∩ closedBall 0 R)))
      rw [preimage_image_eq _ T.injective]
      exact isBounded_closedBall.subset inter_subset_right
    · rw [hw.range_eq]
      exact subset_univ _
  have hnon (n : ℕ) : (D n).Nonempty := by
    obtain ⟨x, hx, hnx⟩ := hR n
    exact ⟨T x, x, ⟨hx, by simpa [mem_closedBall, dist_zero_right] using hnx⟩, rfl⟩
  have ha : Antitone D := fun _ _ h => image_mono (inter_subset_inter_left _ (hAnti h))
  have htotal := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D (fun i => ha (Nat.le_succ i)) hnon (hk 0) hc
  obtain ⟨x, hx⟩ := htotal
  refine ⟨T.symm x, mem_iInter.2 fun n => ?_⟩
  obtain ⟨y, hy, he⟩ := mem_iInter.1 hx n
  have hye : y = T.symm x := T.injective (he.trans (T.apply_symm_apply x).symm)
  exact hye ▸ hy.1

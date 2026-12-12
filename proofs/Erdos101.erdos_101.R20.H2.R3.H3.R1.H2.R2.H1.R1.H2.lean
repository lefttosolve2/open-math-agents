import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H1_R1

open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H1_R1.H2 := by
  classical
  intro T U sub inj B rich
  -- Recover each endpoint from its first coordinate, then span the line.
  let g := Function.invFunOn (fun p : ℝ² => p 0) (T : Set ℝ²)
  let f (e : ℝ × ℝ) := affineSpan ℝ {g e.1, g e.2}
  have select : ∀ L ∈ B, ∃ e : ℝ × ℝ, f e = L ∧ e.1 < e.2 ∧
      (∃ p ∈ U, p ∈ L ∧ p 0 = e.1) ∧ (∃ q ∈ U, q ∈ L ∧ q 0 = e.2) := by
    intro L hL
    obtain ⟨line, many⟩ := rich L hL
    obtain ⟨p, hp, q, hq, ne⟩ := one_lt_card.mp many
    obtain ⟨pU, pL⟩ := mem_filter.mp hp
    obtain ⟨qU, qL⟩ := mem_filter.mp hq
    obtain ⟨p, q, pU, pL, qU, qL, lt⟩ :
        ∃ p q : ℝ², p ∈ U ∧ p ∈ L ∧ q ∈ U ∧ q ∈ L ∧ p 0 < q 0 := by
      rcases lt_or_gt_of_ne (show p 0 ≠ q 0 from fun h => ne (inj (sub pU) (sub qU) h)) with a | a
      · exact ⟨p, q, pU, pL, qU, qL, a⟩
      · exact ⟨q, p, qU, qL, pU, pL, a⟩
    refine ⟨(p 0, q 0), ?_, lt, ⟨p, pU, pL, rfl⟩, ⟨q, qU, qL, rfl⟩⟩
    change affineSpan ℝ {g (p 0), g (q 0)} = L
    have recover (a : ℝ²) (ha : a ∈ U) : g (a 0) = a := inj.leftInvOn_invFunOn (sub ha)
    rw [recover p pU, recover q qU]
    obtain ⟨a, _, b, _, _, rfl⟩ := line.1
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne pL qL (fun h => lt.ne (congrArg (· 0) h))
  choose! edge spec using select
  have left : Set.LeftInvOn f edge (B : Set (AffineSubspace ℝ ℝ²)) :=
    fun L hL => (spec L hL).1
  refine ⟨B.image edge, f, card_image_iff.mpr left.injOn, ?_, ?_⟩
  · intro e he e' he' h
    obtain ⟨L, hL, rfl⟩ := mem_image.mp he
    obtain ⟨M, hM, rfl⟩ := mem_image.mp he'
    rw [left hL, left hM] at h
    exact congrArg edge h
  · intro e he
    obtain ⟨L, hL, rfl⟩ := mem_image.mp he
    rw [left hL]
    exact ⟨hL, (spec L hL).2⟩

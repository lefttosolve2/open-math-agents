import OMAStatements.S_mo_207083

open Set

private abbrev Plane := Fin 2 → ℝ

private theorem splitCell {S : Set Plane} (hi : S.Infinite) (hc : Convex ℝ S) :
    ∃ A B : Set Plane, A.Nonempty ∧ B.Nonempty ∧ Convex ℝ A ∧ Convex ℝ B ∧
      Disjoint A B ∧ A ∪ B = S := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hi.nontrivial
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  let c := (x i + y i) / 2
  let A := S ∩ {z : Plane | z i ≤ c}
  let B := S ∩ {z : Plane | c < z i}
  have ha : Convex ℝ A := hc.inter
    (convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).isLinear c)
  have hb : Convex ℝ B := hc.inter
    (convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).isLinear c)
  have hn : A.Nonempty ∧ B.Nonempty := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨⟨x, hx, by dsimp [c]; linarith⟩, ⟨y, hy, by dsimp [c]; linarith⟩⟩
    · exact ⟨⟨y, hy, by dsimp [c]; linarith⟩, ⟨x, hx, by dsimp [c]; linarith⟩⟩
  refine ⟨A, B, hn.1, hn.2, ha, hb, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro z hz hz'
    exact (not_lt_of_ge (show z i ≤ c from hz.2)) (show c < z i from hz'.2)
  · ext z
    change (z ∈ S ∧ z i ≤ c) ∨ (z ∈ S ∧ c < z i) ↔ z ∈ S
    exact ⟨fun h => h.elim And.left And.left,
      fun hz => (le_or_gt (z i) c).elim (fun h => Or.inl ⟨hz, h⟩)
        (fun h => Or.inr ⟨hz, h⟩)⟩

private theorem enlarge {n : ℕ} {P : Fin n → Set Plane} {X : Set Plane}
    (hX : X.Infinite) (Q : Finset (Set Plane))
    (hc : ∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i)
    (hd : (Q : Set (Set Plane)).PairwiseDisjoint id)
    (hu : ⋃₀ (Q : Set (Set Plane)) = X) :
    ∀ k : ℕ, ∃ R : Finset (Set Plane), R.card = Q.card + k ∧
      (∀ s ∈ R, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) ∧
      (R : Set (Set Plane)).PairwiseDisjoint id ∧ ⋃₀ (R : Set (Set Plane)) = X := by
  classical
  intro k
  induction k with
  | zero => exact ⟨Q, by simp, hc, hd, hu⟩
  | succ k ih =>
    obtain ⟨R, hR, hc, hd, hu⟩ := ih
    have hsome : ∃ s ∈ R, s.Infinite := by
      by_contra! h
      apply hX
      rw [← hu]
      exact R.finite_toSet.sUnion h
    obtain ⟨s, hs, hi⟩ := hsome
    obtain ⟨hns, hcs, i, hsi⟩ := hc s hs
    obtain ⟨A, B, hA, hB, hcA, hcB, hAB, huAB⟩ := splitCell hi hcs
    have hAs : A ⊆ s := huAB ▸ subset_union_left
    have hBs : B ⊆ s := huAB ▸ subset_union_right
    have hnA : A ∉ R.erase s := by
      intro h
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h
      obtain ⟨x, hx⟩ := hA
      exact (disjoint_left.mp (hd hm hs hne)) hx (hAs hx)
    have hnB : B ∉ R.erase s := by
      intro h
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h
      obtain ⟨x, hx⟩ := hB
      exact (disjoint_left.mp (hd hm hs hne)) hx (hBs hx)
    have hne : A ≠ B := by
      rintro rfl
      obtain ⟨x, hx⟩ := hA
      exact (disjoint_left.mp hAB) hx hx
    let R' := insert A (insert B (R.erase s))
    refine ⟨R', ?_, ?_, ?_, ?_⟩
    · simp [R', Finset.card_insert_of_notMem, hne, hnA, hnB, Finset.card_erase_of_mem hs]
      have := Finset.card_pos.mpr ⟨s, hs⟩
      omega
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨hA, hcA, i, hAs.trans hsi⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨hB, hcB, i, hBs.trans hsi⟩
      exact hc t (Finset.mem_of_mem_erase ht)
    · have hcross (t : Set Plane) (ht : t ∈ R.erase s) :
          Disjoint A t ∧ Disjoint B t := by
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ht
        have hst := hd hs hm hne.symm
        exact ⟨hst.mono_left hAs, hst.mono_left hBs⟩
      intro a ha b hb hab
      change Disjoint a b
      simp only [Finset.mem_coe, R', Finset.mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      all_goals first
        | exact (hab rfl).elim
        | exact hAB
        | exact hAB.symm
        | exact (hcross _ hb).1
        | exact (hcross _ hb).2
        | exact (hcross _ ha).1.symm
        | exact (hcross _ ha).2.symm
        | exact hd (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
    · rw [← hu]
      ext x
      simp only [mem_sUnion, Finset.mem_coe, R', Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨t, rfl | rfl | ⟨_, ht⟩, hx⟩
        · exact ⟨s, hs, hAs hx⟩
        · exact ⟨s, hs, hBs hx⟩
        · exact ⟨t, ht, hx⟩
      · rintro ⟨t, ht, hx⟩
        by_cases h : t = s
        · subst t
          rw [← huAB] at hx
          rcases hx with hx | hx
          · exact ⟨A, Or.inl rfl, hx⟩
          · exact ⟨B, Or.inr (Or.inl rfl), hx⟩
        · exact ⟨t, Or.inr (Or.inr ⟨h, ht⟩), hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by
  intro n X Y P hi hc _ hxy hP hd hu
  classical
  let Q := (Finset.univ.filter fun i => (X ∩ P i).Nonempty).image fun i => X ∩ P i
  have hcard : Q.card ≤ n :=
    calc
      _ ≤ _ := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hm (s : Set Plane) : s ∈ Q ↔ ∃ i, (X ∩ P i).Nonempty ∧ X ∩ P i = s := by
    simp [Q]
  have hgood : ∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i := by
    intro s hs
    obtain ⟨i, hn, rfl⟩ := (hm s).1 hs
    exact ⟨hn, hc.inter (hP i).2, i, inter_subset_right⟩
  have hdis : (Q : Set (Set Plane)).PairwiseDisjoint id := by
    intro s hs t ht hne
    obtain ⟨i, _, rfl⟩ := (hm _).1 hs
    obtain ⟨j, _, rfl⟩ := (hm _).1 ht
    exact (hd (fun e => hne (by rw [e]))).mono inter_subset_right inter_subset_right
  have hcov : ⋃₀ (Q : Set (Set Plane)) = X := by
    ext x
    constructor
    · rintro ⟨s, hs, hx⟩
      obtain ⟨i, _, rfl⟩ := (hm s).1 hs
      exact hx.1
    · intro hx
      have hy := hxy hx
      rw [← hu, mem_iUnion] at hy
      obtain ⟨i, hp⟩ := hy
      exact ⟨X ∩ P i, (hm _).2 ⟨i, ⟨x, hx, hp⟩, rfl⟩, hx, hp⟩
  obtain ⟨R, hR, hrest⟩ := enlarge hi Q hgood hdis hcov (n - Q.card)
  exact ⟨R, by omega, hrest⟩

import OMAReductions.R_erdos_132_R2_H1_R1_H2_R1

-- Step erdos-132.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction erdos-132.R2.H1.R1.H2.R1
-- Credit: @aren209
-- H1 := ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (u v : EuclideanSpace ℝ (Fin 2)),   u ∈ A → v ∈ A → u ≠ v → dist u v ≠ d → 0 < d →   d ∉ ((A \ {u,v}).offDiag.image (fun p => dist p.1 p.2)) → pairMultiplicity A d ≤ A.card

theorem OMA.solution : OMA.R_erdos_132_R2_H1_R1_H2_R1.H1 := by
  classical
  intro A d u v hu hv huv hduv _hdpos hmiss
  unfold OMA.S_erdos_132.pairMultiplicity
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  change F.card / 2 ≤ A.card
  let B := A \ {u, v}
  let Nu := B.filter (fun x => dist x u = d)
  let Nv := B.filter (fun x => dist x v = d)
  let Fu1 := Nu.image (fun x => (x, u))
  let Fu2 := Nu.image (fun x => (u, x))
  let Fv1 := Nv.image (fun x => (x, v))
  let Fv2 := Nv.image (fun x => (v, x))
  have hFsub : F ⊆ Fu1 ∪ Fu2 ∪ Fv1 ∪ Fv2 := by
    intro ⟨x, y⟩ hxy
    have hm := Finset.mem_filter.mp hxy
    have hmem := Finset.mem_offDiag.mp hm.1
    have hxA : x ∈ A := hmem.1
    have hyA : y ∈ A := hmem.2.1
    have hne : x ≠ y := hmem.2.2
    have hdist : dist x y = d := hm.2
    by_cases hxu : x = u
    · have hyu : y ≠ u := fun h => hne (hxu.trans h.symm)
      have hyv : y ≠ v := fun h => hduv (by rw [← hxu, ← h, hdist])
      have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨hyA, by simp [hyu, hyv]⟩
      have hyNu : y ∈ Nu := Finset.mem_filter.mpr ⟨hyB, by rw [dist_comm, ← hxu, hdist]⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨y, hyNu, by rw [hxu]⟩)))
    · by_cases hxv : x = v
      · have hyv : y ≠ v := fun h => hne (hxv.trans h.symm)
        have hyu : y ≠ u := fun h => hduv (by rw [dist_comm, ← hxv, ← h, hdist])
        have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨hyA, by simp [hyu, hyv]⟩
        have hyNv : y ∈ Nv := Finset.mem_filter.mpr ⟨hyB, by rw [dist_comm, ← hxv, hdist]⟩
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyNv, by rw [hxv]⟩)
      · have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨hxA, by simp [hxu, hxv]⟩
        by_cases hyu : y = u
        · have hxNu : x ∈ Nu := Finset.mem_filter.mpr ⟨hxB, by rw [← hyu, hdist]⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨x, hxNu, by rw [hyu]⟩)))
        · by_cases hyv : y = v
          · have hxNv : x ∈ Nv := Finset.mem_filter.mpr ⟨hxB, by rw [← hyv, hdist]⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨x, hxNv, by rw [hyv]⟩))
          · have hyB : y ∈ B := Finset.mem_sdiff.mpr ⟨hyA, by simp [hyu, hyv]⟩
            exact False.elim (hmiss (Finset.mem_image.mpr
              ⟨(x, y), Finset.mem_offDiag.mpr ⟨hxB, hyB, hne⟩, hdist⟩))
  have hFcard : F.card ≤ 2 * (Nu.card + Nv.card) := by
    have h1 : F.card ≤ (Fu1 ∪ Fu2 ∪ Fv1 ∪ Fv2).card := Finset.card_le_card hFsub
    have h2 : (Fu1 ∪ Fu2 ∪ Fv1 ∪ Fv2).card ≤ Fu1.card + Fu2.card + Fv1.card + Fv2.card := by
      have hu123 := Finset.card_union_le (Fu1 ∪ Fu2 ∪ Fv1) Fv2
      have hu12 := Finset.card_union_le (Fu1 ∪ Fu2) Fv1
      have hu1 := Finset.card_union_le Fu1 Fu2
      omega
    have hc1 : Fu1.card ≤ Nu.card := Finset.card_image_le
    have hc2 : Fu2.card ≤ Nu.card := Finset.card_image_le
    have hc3 : Fv1.card ≤ Nv.card := Finset.card_image_le
    have hc4 : Fv2.card ≤ Nv.card := Finset.card_image_le
    omega
  have hUnion : (Nu ∪ Nv).card ≤ B.card := by
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  have hBcard : B.card + 2 = A.card := by
    have huvA : ({u, v} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsplit := Finset.card_sdiff_add_card_eq_card huvA
    rw [Finset.card_pair huv] at hsplit
    exact hsplit
  have hInter : (Nu ∩ Nv).card ≤ 2 := by
    have hsub : Nu ∩ Nv ⊆ B.filter (fun x => dist x u = d ∧ dist x v = d) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    exact (Finset.card_le_card hsub).trans
      (OMA.R_erdos_132_R2.card_circle_inter_le_two B u v huv d d)
  have hUI := Finset.card_union_add_card_inter Nu Nv
  omega

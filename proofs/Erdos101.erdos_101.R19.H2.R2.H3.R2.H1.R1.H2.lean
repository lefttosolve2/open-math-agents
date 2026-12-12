import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H1_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H1_R1.H2 := by
  classical
  intro S p hp h5 f inj cols back T
  have cap (D : Finset ℝ²) (hd : D ⊆ S) (hc : Collinear ℝ (D : Set ℝ²)) :
      D.card ≤ 4 := by
    by_contra! h
    obtain ⟨A,hA,hcA⟩ := exists_subset_card_eq (show 5 ≤ D.card by omega)
    apply h5 ↑A (show A ⊆ S from hA.trans hd) (finite_toSet A)
      (by rw [Set.ncard_coe_finset,hcA])
    exact hc.subset (show A ⊆ D from hA)
  have count (P : ℝ × ℝ → Prop) [DecidablePred P] :
      (T.filter P).card = ((S.erase p).filter fun u => P (f u)).card := by
    unfold T
    rw [filter_image]
    exact card_image_of_injOn (inj.mono (filter_subset _ _))
  constructor
  · intro x
    rw [count]
    let D := (S.erase p).filter fun u => (f u).1 = x
    change D.card ≤ 3
    by_cases h : D.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨u,hu⟩ := h
    obtain ⟨hu',hux⟩ := mem_filter.mp hu
    have hu₂ : p ≠ u := (mem_erase.mp hu').1.symm
    have hs : insert p D ⊆ S :=
      insert_subset hp ((filter_subset _ _).trans (erase_subset _ _))
    have hc : Collinear ℝ (↑(insert p D) : Set ℝ²) := by
      have inside : (↑(insert p D) : Set ℝ²) ⊆ (line[ℝ,p,u] : Set ℝ²) := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact left_mem_affineSpan_pair _ _ _
        obtain ⟨hv',hvx⟩ := mem_filter.mp hv
        have hcol := (cols u hu' v hv').mp (hux.trans hvx.symm)
        exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hu₂
      apply Collinear.subset inside
      rw [collinear_iff_finrank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
        direction_affineSpan, vectorSpan_pair,finrank_span_singleton (vsub_ne_zero.mpr hu₂)]
    have hne : p ∉ D := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    have hh := cap _ hs hc
    rw [card_insert_of_notMem hne] at hh
    omega
  intro a b
  rw [count]
  exact cap _ ((filter_subset _ _).trans (erase_subset _ _)) (back a b)

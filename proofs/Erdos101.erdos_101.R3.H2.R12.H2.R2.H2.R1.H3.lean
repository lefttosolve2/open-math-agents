import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1.H3 := by
  classical
  intro T X A u v g U hu hv _ hx lines marked iu iv inj coord S Y
  have sub : X ⊆ U := fun p hp => mem_filter.mpr ⟨hx hp,(marked p hp).1⟩
  refine ⟨card_image_of_injOn (inj.mono sub),image_mono g sub,?_,?_⟩
  · intro i x hx' y hy' he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy'
    have h := (coord p (sub hp) q (sub hq) i).mp he
    apply congrArg g
    split at h
    · exact iu hp hq h
    exact iv hp hq h
  intro y hy i
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  let a := if i = 0 then u else v
  have ha : a ∈ T ∧ a ∈ line[ℝ,u,v] ∧ line[ℝ,a,p] ∈ A := by
    unfold a
    split
    · exact ⟨hu,left_mem_affineSpan_pair _ _ _,(marked _ hp).2.1⟩
    exact ⟨hv,right_mem_affineSpan_pair _ _ _,(marked _ hp).2.2⟩
  let V := T.filter fun q => q ∈ line[ℝ,a,p]
  have hc : V.card = 4 := by
    have h := (lines _ ha.2.2).2
    have e : ((line[ℝ,a,p] : Set ℝ²) ∩ ↑T) = (V : Set ℝ²) := by
      ext q
      simp [V,and_comm]
    rwa [e,Set.ncard_coe_finset] at h
  have hmem : a ∈ V := mem_filter.mpr ⟨ha.1,left_mem_affineSpan_pair _ _ _⟩
  -- A second deleted point of this secant would put p on the deleted line.
  have he : (U.filter fun q => g q i = g p i) = V.erase a := by
    ext q
    constructor
    · intro h
      obtain ⟨hq,heq⟩ := mem_filter.mp h
      have neq : q ≠ a := fun e => (mem_filter.mp hq).2 (e.symm ▸ ha.2.1)
      have el : line[ℝ,a,q] = line[ℝ,a,p] := (coord q hq p (sub hp) i).mp heq
      refine mem_erase.mpr ⟨neq,mem_filter.mpr ⟨(mem_filter.mp hq).1,?_⟩⟩
      rw [← el]
      exact right_mem_affineSpan_pair _ _ _
    intro h
    obtain ⟨hne,hV⟩ := mem_erase.mp h
    obtain ⟨ht,hl⟩ := mem_filter.mp hV
    have el : line[ℝ,a,q] = line[ℝ,a,p] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hl hne.symm
    have hq : q ∈ U := by
      refine mem_filter.mpr ⟨ht,?_⟩
      intro hq
      have e : line[ℝ,a,q] = line[ℝ,u,v] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne ha.2.1 hq hne.symm
      apply (marked p hp).1
      rw [← e,el]
      exact right_mem_affineSpan_pair _ _ _
    exact mem_filter.mpr ⟨hq,(coord q hq p (sub hp) i).mpr el⟩
  unfold S
  rw [filter_image,card_image_of_injOn (inj.mono (filter_subset _ _)),he,card_erase_of_mem hmem,hc]

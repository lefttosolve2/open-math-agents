import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry

-- Use collinearity of the entire span of a pair, including the coincident case.
private lemma on_pair (D : Finset ℝ²) (u v : ℝ²)
    (h : ∀ p ∈ D, p ∈ line[ℝ,u,v]) : Collinear ℝ (D : Set ℝ²) := by
  apply Collinear.subset (show (D : Set ℝ²) ⊆ (line[ℝ,u,v] : Set ℝ²) from fun p hp => h p hp)
  rw [collinear_iff_finrank_le_one,← direction_affineSpan,AffineSubspace.affineSpan_coe,
    direction_affineSpan]
  exact (collinear_pair ℝ u v).finrank_le_one

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1.H2 := by
  classical
  intro T B u v g U _ h5 hB clear gen inj col S E
  have us : U ⊆ T := filter_subset _ _
  have sub : B ⊆ U := fun p hp => mem_filter.mpr ⟨hB hp,clear p hp⟩
  have hs : S.card = U.card := card_image_of_injOn inj
  refine ⟨hs.trans_le (card_le_card us),?_,card_image_of_injOn (inj.mono sub),?_,
    image_mono g sub,?_⟩
  · have cap : (T \ U).card ≤ 4 := by
      by_contra! h
      obtain ⟨D,hd,hc⟩ := exists_subset_card_eq (show 5 ≤ _ from h)
      apply h5 ↑D (show D ⊆ T from hd.trans sdiff_subset) (finite_toSet D)
        (by rw [Set.ncard_coe_finset,hc])
      apply on_pair D u v
      intro p hp
      obtain ⟨ht,hn⟩ := mem_sdiff.mp (hd hp)
      by_contra h'
      exact hn (mem_filter.mpr ⟨ht,h'⟩)
    have h := card_sdiff_add_card_eq_card us
    omega
  · intro Z hZ _ hcard hline
    let D := U.filter fun p => g p ∈ Z
    have du : D ⊆ U := filter_subset _ _
    have eq : (↑(D.image g) : Set ℝ²) = Z := by
      ext z
      constructor
      · intro hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hp).2
      intro hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (hZ hz)
      exact mem_image_of_mem g (mem_filter.mpr ⟨hp,hz⟩)
    rw [← eq,Set.ncard_coe_finset,card_image_of_injOn (inj.mono du)] at hcard
    apply h5 ↑D (show D ⊆ T from du.trans us) (finite_toSet D)
      (by rw [Set.ncard_coe_finset,hcard])
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < D.card by omega)
    have ne : g a ≠ g b := fun he => hab (inj (du ha) (du hb) he)
    apply on_pair D a b
    intro p hp
    apply (col a (du ha) b (du hb) p (du hp)).mpr
    exact hline.mem_affineSpan_of_mem_of_ne (mem_filter.mp ha).2
      (mem_filter.mp hb).2 (mem_filter.mp hp).2 ne
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  rcases gen p (us hp) with h | ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hne,h₁,h₂⟩
  · exact Or.inl (mem_image_of_mem g h)
  right
  refine ⟨g a,mem_image_of_mem g ha,g b,mem_image_of_mem g hb,
    g c,mem_image_of_mem g hc,g d,mem_image_of_mem g hd,
    fun he => hab (inj (sub ha) (sub hb) he),fun he => hcd (inj (sub hc) (sub hd) he),?_,
    (col _ (sub ha) _ (sub hb) _ hp).mp h₁,(col _ (sub hc) _ (sub hd) _ hp).mp h₂⟩
  intro he
  apply hne
  apply affineSpan_pair_eq_of_mem_of_mem_of_ne _ _ hab
  · apply (col _ (sub hc) _ (sub hd) _ (sub ha)).mpr
    rw [← he]
    exact left_mem_affineSpan_pair _ _ _
  · apply (col _ (sub hc) _ (sub hd) _ (sub hb)).mpr
    rw [← he]
    exact right_mem_affineSpan_pair _ _ _

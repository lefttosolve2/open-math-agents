import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry

namespace RichImages
private abbrev Line := AffineSubspace ℝ ℝ²

-- Transport every point of the intersection, not just the two generators.
private lemma project (T U : Finset ℝ²) (g : ℝ² → ℝ²) (sub : U ⊆ T)
    (inj : Set.InjOn g U)
    (col : ∀ a ∈ U, ∀ b ∈ U, ∀ p ∈ U, p ∈ line[ℝ,a,b] ↔ g p ∈ line[ℝ,g a,g b])
    (L : Line) (hl : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (ok : ∀ p ∈ T, p ∈ L → p ∈ U) :
    ∃ M ∈ linesWithPointsFor 4 (↑(U.image g) : Set ℝ²), ∀ p ∈ U, p ∈ L ↔ g p ∈ M := by
  classical
  obtain ⟨⟨a,ha,b,hb,hab,rfl⟩,hc⟩ := hl
  have ha' := ok a ha (left_mem_affineSpan_pair _ _ _)
  have hb' := ok b hb (right_mem_affineSpan_pair _ _ _)
  have ne : g a ≠ g b := fun he => hab (inj ha' hb' he)
  refine ⟨line[ℝ,g a,g b],⟨⟨g a,mem_image_of_mem g ha',g b,mem_image_of_mem g hb',ne,rfl⟩,?_⟩,
    col a ha' b hb'⟩
  let V := T.filter fun p => p ∈ line[ℝ,a,b]
  have sub' : V ⊆ U := fun p hp => ok p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have eq : ((line[ℝ,a,b] : Set ℝ²) ∩ ↑T) = (V : Set ℝ²) := by
    ext x
    simp [V,and_comm]
  have eq' : ((line[ℝ,g a,g b] : Set ℝ²) ∩ ↑(U.image g)) = (↑(V.image g) : Set ℝ²) := by
    ext x
    constructor
    · rintro ⟨h,h'⟩
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h'
      exact mem_image_of_mem g (mem_filter.mpr ⟨sub hp,(col a ha' b hb' p hp).mpr h⟩)
    intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact ⟨(col a ha' b hb' p (sub' hp)).mp (mem_filter.mp hp).2,mem_image_of_mem g (sub' hp)⟩
  rw [eq,Set.ncard_coe_finset] at hc
  rwa [eq',Set.ncard_coe_finset,card_image_of_injOn (inj.mono sub')]

end RichImages
open RichImages

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1.H4 := by
  classical
  intro T A u v g U _ h5 lines inj col S
  let D := T \ U
  have cap : D.card ≤ 4 := by
    by_contra! h
    obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (show 5 ≤ D.card from h)
    apply h5 ↑B (show B ⊆ T from hb.trans sdiff_subset) (finite_toSet B)
      (by rw [Set.ncard_coe_finset,hc])
    have hs : (B : Set ℝ²) ⊆ (line[ℝ,u,v] : Set ℝ²) := by
      intro p hp
      obtain ⟨ht,hn⟩ := mem_sdiff.mp (hb hp)
      by_contra h'
      exact hn (mem_filter.mpr ⟨ht,h'⟩)
    apply Collinear.subset hs
    rw [collinear_iff_finrank_le_one,← direction_affineSpan,AffineSubspace.affineSpan_coe,
      direction_affineSpan]
    exact (collinear_pair ℝ u v).finrank_le_one
  let K := A.filter fun L => ∀ p ∈ T, p ∈ L → p ∈ U
  have good (L : Line) (hl : L ∈ K) :=
    project T U g (filter_subset _ _) inj col L (lines _ (mem_filter.mp hl).1) (mem_filter.mp hl).2
  choose! f hf equiv using good
  have fi : Set.InjOn f K := by
    intro L hl M hm he
    obtain ⟨a,ha,b,hb,hab,heL⟩ := (lines L (mem_filter.mp hl).1).1
    have incl (p : ℝ²) (hp : p ∈ T) (h : p ∈ L) : p ∈ M := by
      have hu := (mem_filter.mp hl).2 p hp h
      apply (equiv M hm p hu).mpr
      rw [← he]
      exact (equiv L hl p hu).mp h
    have ha' := incl a ha (heL ▸ left_mem_affineSpan_pair ℝ a b)
    have hb' := incl b hb (heL ▸ right_mem_affineSpan_pair ℝ a b)
    obtain ⟨x,_,y,_,_,heM⟩ := (lines M (mem_filter.mp hm).1).1
    rw [← heM] at ha' hb'
    exact heL.symm.trans ((affineSpan_pair_eq_of_mem_of_mem_of_ne ha' hb' hab).trans heM)
  refine ⟨K.image f,?_,?_⟩
  · intro l hl
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hl
    exact hf _ hm
  intro p hp
  let J := A.filter fun L => p ∈ L
  let G := J.filter fun L => L ∈ K
  have gsub : G ⊆ K := fun _ h => (mem_filter.mp h).2
  have gain : G.card ≤ ((K.image f).filter fun M => g p ∈ M).card := by
    rw [← card_image_of_injOn (fi.mono gsub)]
    apply card_le_card
    intro M h
    obtain ⟨L,hl,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem f (gsub hl),
      (equiv L (gsub hl) p hp).mp (mem_filter.mp (mem_filter.mp hl).1).2⟩
  have loss : (J \ G).card ≤ 4 := by
    refine le_trans (card_le_card ?_) (le_trans (card_image_le (s := D)
      (f := fun q => line[ℝ,p,q])) cap)
    intro L hl
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hl
    obtain ⟨ha,hpL⟩ := mem_filter.mp hj
    have no : ¬ ∀ q ∈ T, q ∈ L → q ∈ U := fun h =>
      hn (mem_filter.mpr ⟨hj,mem_filter.mpr ⟨ha,h⟩⟩)
    push Not at no
    obtain ⟨q,hq,hqL,hnq⟩ := no
    have ne : p ≠ q := fun e => hnq (e ▸ hp)
    obtain ⟨a,_,b,_,_,he⟩ := (lines L ha).1
    rw [← he] at hpL hqL
    exact mem_image.mpr ⟨q,mem_sdiff.mpr ⟨hq,hnq⟩,
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL ne).trans he⟩
  have h : (J \ G).card + G.card = J.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change J.card ≤ _
  omega

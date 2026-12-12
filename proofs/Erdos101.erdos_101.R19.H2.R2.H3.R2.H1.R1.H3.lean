import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H1_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H1_R1.H3 := by
  classical
  intro S p hp f g inj cols graphs E sub good T L
  have count (l : AffineSubspace ℝ ℝ²) (hl : l ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
      (S.filter fun x => x ∈ l).card = 4 := by
    have hh := hl.2
    have he : ((l : Set ℝ²) ∩ ↑S) = (↑(S.filter fun x => x ∈ l) : Set ℝ²) := by
      ext x
      simp [and_comm]
    rwa [he,Set.ncard_coe_finset] at hh
  have transfer (P : ℝ × ℝ → Prop) [DecidablePred P] :
      (T.filter P).card = ((S.erase p).filter fun x => P (f x)).card := by
    unfold T
    rw [filter_image]
    exact card_image_of_injOn (inj.mono (filter_subset _ _))
  have full (u : ℝ²) (hu : u ∈ S.erase p)
      (hl : line[ℝ,p,u] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
      (T.filter fun q => q.1 = (f u).1).card = 3 := by
    let A := S.filter fun x => x ∈ line[ℝ,p,u]
    have he : (S.erase p).filter (fun x => (f x).1 = (f u).1) = A.erase p := by
      ext x
      constructor
      · intro h
        obtain ⟨hx,hc⟩ := mem_filter.mp h
        have hcol := (cols u hu x hx).mp hc.symm
        exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_filter.mpr ⟨(mem_erase.mp hx).2,
          hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (mem_erase.mp hu).1.symm⟩⟩
      intro h
      obtain ⟨hn,h'⟩ := mem_erase.mp h
      obtain ⟨hs,hi⟩ := mem_filter.mp h'
      have hx := mem_erase.mpr ⟨hn,hs⟩
      refine mem_filter.mpr ⟨hx,(cols x hx u hu).mpr ?_⟩
      exact collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ p u)
        hi (right_mem_affineSpan_pair ℝ p u)
    have hpa : p ∈ A := mem_filter.mpr ⟨hp,left_mem_affineSpan_pair _ _ _⟩
    rw [transfer,he,card_erase_of_mem hpa]
    exact congrArg (· - 1) (count _ hl)
  intro l hl
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hl
  obtain ⟨e,he,rfl⟩ := mem_image.mp hm
  obtain ⟨hn,lx,ly,le⟩ := good e he
  obtain ⟨hx,hy⟩ := mem_product.mp (sub he)
  have ex : e.1 ∈ S.erase p := mem_erase.mpr ⟨(ne₁₂_of_not_collinear hn).symm,hx⟩
  have ey : e.2 ∈ S.erase p := mem_erase.mpr ⟨(ne₁₃_of_not_collinear hn).symm,hy⟩
  let m := line[ℝ,e.1,e.2]
  have np : p ∉ m := fun h => hn (collinear_insert_of_mem_affineSpan_pair h)
  have lineM : IsLine m := by
    unfold IsLine m
    rw [direction_affineSpan,vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr (ne₂₃_of_not_collinear hn))
  let J (q : ℝ × ℝ) := q.2 = (g m).1 * q.1 + (g m).2
  have gg := graphs m lineM np
  constructor
  · have eq : ((S.erase p).filter fun x => J (f x)) = S.filter fun x => x ∈ m := by
      ext x
      constructor
      · intro h
        obtain ⟨hx,hj⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨(mem_erase.mp hx).2,(gg x hx).mpr hj⟩
      intro h
      obtain ⟨hx,hi⟩ := mem_filter.mp h
      have hh : x ∈ S.erase p := mem_erase.mpr ⟨fun hxp => np (hxp ▸ hi),hx⟩
      exact mem_filter.mpr ⟨hh,(gg x hh).mp hi⟩
    exact (transfer J).trans ((congrArg card eq).trans (count m le))
  apply one_lt_card.mpr
  refine ⟨f e.1,mem_filter.mpr ⟨mem_image_of_mem f ex,
    (gg _ ex).mp (left_mem_affineSpan_pair _ _ _),full _ ex lx⟩,f e.2,
    mem_filter.mpr ⟨mem_image_of_mem f ey,(gg _ ey).mp (right_mem_affineSpan_pair _ _ _),
      full _ ey ly⟩,?_⟩
  exact fun h => ne₂₃_of_not_collinear hn (inj ex ey h)

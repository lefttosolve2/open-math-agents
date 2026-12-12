import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H1_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry

private lemma enumerate_by {α : Type} {K : ℕ} (V : Finset α) (hV : V.card = 4)
    (f : α → Fin K) (hf : Set.InjOn f V) :
    ∃ r : Fin 4 ≃ ↥V, StrictMono fun j => f (r j) := by
  classical
  have hc : (V.image f).card = 4 := (card_image_of_injOn hf).trans hV
  let g : Fin 4 ↪o Fin K := (V.image f).orderEmbOfFin hc
  have ex (j : Fin 4) : ∃ a : ↥V, f a = g j := by
    obtain ⟨p,hp,he⟩ := mem_image.mp (orderEmbOfFin_mem (V.image f) hc j)
    exact ⟨⟨p,hp⟩,he⟩
  choose r hr using ex
  have hm : StrictMono fun j => f (r j) := by
    intro j k hjk
    change f (r j) < f (r k)
    rw [hr,hr]
    exact g.strictMono hjk
  have hb : Function.Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => hm.injective (congrArg (fun a : ↥V => f a) h), by simp [hV]⟩
  exact ⟨Equiv.ofBijective r hb, hm⟩

private lemma along (x : Fin 4 → ℝ²) (hx : StrictMono fun j => x j 0)
    (hy : Function.Injective fun j => x j 1) (hl : Collinear ℝ (Set.range x)) :
    (StrictMono fun i => x i 1) ∨ (StrictAnti fun i => x i 1) := by
  let a := x 0
  let b := x 1
  have ha : a ∈ Set.range x := ⟨0,rfl⟩
  rw [collinear_iff_of_mem ha] at hl
  obtain ⟨v,hv⟩ := hl
  have eq (i : Fin 4) :
      (b 0 - a 0) * (x i 1 - a 1) = (b 1 - a 1) * (x i 0 - a 0) := by
    obtain ⟨s,hs⟩ := hv b ⟨1,rfl⟩
    obtain ⟨t,ht⟩ := hv (x i) ⟨i,rfl⟩
    rw [hs,ht]
    simp
    ring
  have step (i j : Fin 4) :
      (b 0 - a 0) * (x j 1 - x i 1) = (b 1 - a 1) * (x j 0 - x i 0) := by
    linear_combination eq j - eq i
  have hb : 0 < b 0 - a 0 := sub_pos.mpr (hx (by decide : (0 : Fin 4) < 1))
  have ne : a 1 ≠ b 1 := hy.ne (by decide : (0 : Fin 4) ≠ 1)
  rcases ne.lt_or_gt with h | h
  · left
    intro i j ij
    have hh := mul_pos (sub_pos.mpr h) (sub_pos.mpr (show x i 0 < x j 0 from hx ij))
    rw [← step i j] at hh
    exact sub_pos.mp (pos_of_mul_pos_right hh hb.le)
  right
  intro i j ij
  have hh := mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr (show x i 0 < x j 0 from hx ij))
  rw [← step i j] at hh
  exact sub_neg.mp (neg_of_mul_neg_right hh hb.le)

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H1_R1.H2 := by
  classical
  intro m
  -- A code records both rank bins and the mark, so it also works for an empty family.
  let Code := Finset (Fin m × Fin m × Bool)
  have hc : 0 < (Fintype.card Code : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨1 / (Fintype.card Code : ℝ),by positivity,?_⟩
  intro S T C f g hf hg lines sub fx gy
  rcases C.eq_empty_or_nonempty with h | h
  · subst C
    refine ⟨fun _ => ∅,0,1,∅,?_⟩
    simp
  let V (L : AffineSubspace ℝ ℝ²) := S.filter fun p => p ∈ L
  let tag (p : ℝ²) := (f (p 0),g (p 1),decide (p ∈ T))
  let code (L : AffineSubspace ℝ ℝ²) : Code := (V L).image tag
  let fiber (a : Code) := C.filter fun L => code L = a
  obtain ⟨a,_,hm⟩ := (univ : Finset Code).exists_max_image (fun z => (fiber z).card) univ_nonempty
  have bound : C.card ≤ (fiber a).card * Fintype.card Code := by
    calc
      _ = ∑ z, (fiber z).card := card_eq_sum_card_fiberwise (fun e _ => mem_univ (code e))
      _ ≤ ∑ _z : Code, (fiber a).card := sum_le_sum hm
      _ = _ := by simp [Nat.mul_comm]
  have hne : (fiber a).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,zero_mul] at bound
    exact (card_pos.mpr h).not_ge bound
  obtain ⟨L,hL⟩ := hne
  obtain ⟨hl,ha⟩ := mem_filter.mp hL
  obtain ⟨hfour,z,hz,hzL⟩ := lines L hl
  have card : (V L).card = 4 := by
    have hh := hfour.2
    have he : ((L : Set ℝ²) ∩ ↑S) = (V L : Set ℝ²) := by
      ext p
      simp [V,and_comm]
    rwa [he,Set.ncard_coe_finset] at hh
  have inL (p : ↥(V L)) : p.val ∈ ((S : Set ℝ²) ∩ L) := mem_filter.mp p.property
  obtain ⟨r,hr⟩ := enumerate_by (V L) card (fun p => f (p 0))
    (fun _ hp _ hq => fx L hl (mem_filter.mp hp) (mem_filter.mp hq))
  let x (i : Fin 4) := (r i).val
  have hx : StrictMono fun j => x j 0 := by
    intro i j ij
    exact lt_of_not_ge (fun h => (hr ij).not_ge (hf h))
  have hy : Function.Injective fun j => g (x j 1) := by
    intro i j he
    exact r.injective (Subtype.ext (gy L hl (inL (r i)) (inL (r j)) he))
  have col : Collinear ℝ (Set.range x) := by
    obtain ⟨p,_,q,_,_,he⟩ := hfour.1
    have hs : Set.range x ⊆ (line[ℝ,p,q] : Set ℝ²) := by
      rw [he]
      rintro _ ⟨i,rfl⟩
      exact (inL (r i)).2
    apply Collinear.subset hs
    rw [collinear_iff_finrank_le_one,← direction_affineSpan,AffineSubspace.affineSpan_coe,
      direction_affineSpan]
    exact (collinear_pair ℝ p q).finrank_le_one
  obtain ⟨k,hk⟩ := r.surjective ⟨z,mem_filter.mpr ⟨sub hz,hzL⟩⟩
  have hxt : x k ∈ T := by unfold x; rw [hk]; exact hz
  let B (i : Fin 4) := S.filter fun p => tag p = tag (x i)
  have xbin (i : Fin 4) {p : ℝ²} (hp : p ∈ B i) : f (p 0) = f (x i 0) :=
    congrArg Prod.fst (mem_filter.mp hp).2
  have ybin (i : Fin 4) {p : ℝ²} (hp : p ∈ B i) : g (p 1) = g (x i 1) :=
    congrArg (fun z => z.2.1) (mem_filter.mp hp).2
  have orient : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ i j : Fin 4, i < j → ∀ p ∈ B i, ∀ q ∈ B j, σ * p 1 < σ * q 1 := by
    rcases along x hx (fun _ _ h' => hy (congrArg g h')) col with pos | neg
    · refine ⟨1,Or.inl rfl,?_⟩
      intro i j ij p hp q hq
      rw [one_mul,one_mul]
      have hlt : g (x i 1) < g (x j 1) := (hg (pos ij).le).lt_of_ne (hy.ne ij.ne)
      rw [← ybin i hp,← ybin j hq] at hlt
      exact lt_of_not_ge (fun h => hlt.not_ge (hg h))
    refine ⟨-1,Or.inr rfl,?_⟩
    intro i j ij p hp q hq
    rw [neg_one_mul,neg_one_mul,neg_lt_neg_iff]
    have hlt : g (x j 1) < g (x i 1) := (hg (neg ij).le).lt_of_ne (hy.ne ij.ne.symm)
    rw [← ybin i hp,← ybin j hq] at hlt
    exact lt_of_not_ge (fun h => hlt.not_ge (hg h))
  obtain ⟨σ,hs,hy'⟩ := orient
  refine ⟨B,k,σ,fiber a,hs,fun i => filter_subset _ _,?_,?_,filter_subset _ _,?_,?_⟩
  · intro p hp
    have e : decide (p ∈ T) = decide (x k ∈ T) := congrArg (fun z => z.2.2) (mem_filter.mp hp).2
    simpa [hxt] using e
  · intro i j ij p hp q hq
    refine ⟨?_,hy' i j ij p hp q hq⟩
    have hlt : f (x i 0) < f (x j 0) := hr ij
    rw [← xbin i hp,← xbin j hq] at hlt
    exact lt_of_not_ge (fun h => hlt.not_ge (hf h))
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hc]
    exact_mod_cast bound
  intro M hM i
  obtain ⟨hm',he⟩ := mem_filter.mp hM
  have ht : tag (x i) ∈ code M := by
    rw [he,← ha]
    exact mem_image_of_mem tag (r i).property
  obtain ⟨p,hp,ep⟩ := mem_image.mp ht
  obtain ⟨hS,hL'⟩ := mem_filter.mp hp
  apply card_eq_one.mpr
  refine ⟨p,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hS,ep⟩,hL'⟩,?_⟩⟩
  intro q hq
  obtain ⟨hq,hqL⟩ := mem_filter.mp hq
  apply fx M hm' (show q ∈ _ from ⟨(mem_filter.mp hq).1,hqL⟩) (show p ∈ _ from ⟨hS,hL'⟩)
  exact congrArg Prod.fst ((mem_filter.mp hq).2.trans ep.symm)

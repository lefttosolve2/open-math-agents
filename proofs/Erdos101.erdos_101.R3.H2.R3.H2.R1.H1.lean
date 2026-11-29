import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1

open EuclideanGeometry Finset AffineMap
open scoped Classical

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (lineMap a b r) i = r * (b i - a i) + a i := by
  rw [lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma vertical_coord {p q z : ℝ²} (h0 : p 0 = q 0) (hz : z ∈ line[ℝ, p, q]) : z 0 = p 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [← ht, lineMap_coord, h0]
  ring

lemma mem_vertical_line {p q z : ℝ²} (h0 : p 0 = q 0) (hne : p ≠ q) (hz : z 0 = p 0) :
    z ∈ line[ℝ, p, q] := by
  have h1 : q 1 ≠ p 1 := by
    intro h
    exact hne (r2_ext h0 h.symm)
  let t : ℝ := (z 1 - p 1) / (q 1 - p 1)
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · rw [lineMap_coord]
    change t * (q 0 - p 0) + p 0 = z 0
    rw [h0.symm, hz]
    ring
  · rw [lineMap_coord]
    have hden : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr h1
    have ht : t * (q 1 - p 1) = z 1 - p 1 := div_mul_cancel₀ _ hden
    calc
      t * (q 1 - p 1) + p 1 = (z 1 - p 1) + p 1 := by rw [ht]
      _ = z 1 := by ring

lemma four_on_line {T : Finset ℝ²} {x y : ℝ²} (hne : x ≠ y) (h0 : x 0 = y 0)
    (hL : line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p 0 = x 0)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ line[ℝ, x, y]) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ, x, y] : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext p
    simp [and_comm]
  have hcard : (T.filter (fun p => p ∈ line[ℝ, x, y])).card = 4 := by
    rw [← Set.ncard_coe_finset, he]
    exact hL.2
  have hfilt : T.filter (fun p => p ∈ line[ℝ, x, y]) = T.filter (fun p => p 0 = x 0) := by
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨hpT, hpL⟩
      exact ⟨hpT, vertical_coord h0 hpL⟩
    · rintro ⟨hpT, hp0⟩
      exact ⟨hpT, mem_vertical_line h0 hne hp0⟩
  simpa [hfilt] using hcard

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1.H1 := by
  intro T
  let fiber : ℝ → Finset ℝ² := fun r => T.filter (fun p => p 0 = r)
  let xs : Finset ℝ := (T.image (fun p => p 0)).filter (fun r => (fiber r).card = 4)
  let pairs : Finset (Finset ℝ²) := xs.biUnion fun r => (fiber r).powersetCard 2
  let F := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧ line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let gen : Finset ℝ² → Finset (Finset ℝ²) := fun e => (T \ e).image fun z => e ∪ {z}
  have hdisj : (xs : Set ℝ).PairwiseDisjoint (fun r => (fiber r).powersetCard 2) := by
    intro r _hr r' _hr' hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro e he he'
    rw [mem_powersetCard] at he he'
    have hePos : 0 < e.card := by rw [he.2]; omega
    obtain ⟨p, hp⟩ := card_pos.mp hePos
    have hpr : p 0 = r := (mem_filter.mp (he.1 hp)).2
    have hpr' : p 0 = r' := (mem_filter.mp (he'.1 hp)).2
    exact hne (hpr.symm.trans hpr')
  have hpair : pairs.card = 6 * xs.card := by
    have h6 : ∀ r ∈ xs, ((fiber r).powersetCard 2).card = 6 := by
      intro r hr
      rw [card_powersetCard, (mem_filter.mp hr).2]
      decide
    rw [card_biUnion hdisj, sum_congr rfl h6, sum_const, Nat.nsmul_eq_mul, mul_comm]
  have hfibers : (xs : Set ℝ).PairwiseDisjoint fiber := by
    intro r _hr r' _hr' hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro p hp hp'
    exact hne (((mem_filter.mp hp).2).symm.trans (mem_filter.mp hp').2)
  have h4 : 4 * xs.card ≤ T.card := by
    have hsub : xs.biUnion fiber ⊆ T := by
      intro p hp
      obtain ⟨_r, _hr, hpr⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hpr).1
    have hcard : (xs.biUnion fiber).card = 4 * xs.card := by
      rw [card_biUnion hfibers]
      have hlen : ∀ r ∈ xs, (fiber r).card = 4 := fun r hr => (mem_filter.mp hr).2
      rw [sum_congr rfl hlen, sum_const, Nat.nsmul_eq_mul, mul_comm]
    exact hcard ▸ card_le_card hsub
  have hgen : ∀ e ∈ pairs, (gen e).card = T.card - 2 := by
    intro e he
    obtain ⟨_r, _hr, he2⟩ := mem_biUnion.mp he
    rw [mem_powersetCard] at he2
    have hecard : e.card = 2 := he2.2
    have hesub : e ⊆ T := he2.1.trans (filter_subset _ _)
    have hinj : Set.InjOn (fun z => e ∪ {z}) (↑(T \ e)) := by
      intro z₁ hz₁ z₂ hz₂ hz
      have hz₁not : z₁ ∉ e := (mem_sdiff.mp hz₁).2
      have hzset : e ∪ {z₁} = e ∪ {z₂} := hz
      have hz₁mem : z₁ ∈ e ∪ {z₂} := by
        rw [← hzset]
        exact mem_union_right _ (mem_singleton_self _)
      rw [mem_union, mem_singleton] at hz₁mem
      rcases hz₁mem with hz₁mem | rfl
      · exact (hz₁not hz₁mem).elim
      · rfl
    rw [card_image_of_injOn hinj]
    have hinter : e ∩ T = e := by
      rw [inter_comm]
      exact inter_eq_right.mpr hesub
    rw [card_sdiff, hinter, hecard]
  have hcover : F ⊆ pairs.biUnion gen := by
    intro s hs
    rw [mem_filter] at hs
    obtain ⟨hsP, x, hx, y, hy, hne, h0, hL⟩ := hs
    rw [mem_powersetCard] at hsP
    have hfiber := four_on_line hne h0 hL
    have hr : x 0 ∈ xs := by
      refine mem_filter.mpr ⟨?_, hfiber⟩
      exact mem_image.mpr ⟨x, hsP.1 hx, rfl⟩
    let e : Finset ℝ² := {x, y}
    have he : e ∈ pairs := by
      refine mem_biUnion.mpr ⟨x 0, hr, ?_⟩
      refine mem_powersetCard.mpr ⟨?_, card_pair hne⟩
      intro p hp
      rw [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_filter.mpr ⟨hsP.1 hx, rfl⟩
      · exact mem_filter.mpr ⟨hsP.1 hy, h0.symm⟩
    have hpairsub : e ⊆ s := by
      intro p hp
      rw [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hx
      · exact hy
    have hdiff : (s \ e).card = 1 := by
      have hinter : e ∩ s = e := by
        rw [inter_comm]
        exact inter_eq_right.mpr hpairsub
      rw [card_sdiff, hinter, card_pair hne, hsP.2]
    obtain ⟨z, hz⟩ := card_eq_one.mp hdiff
    have hsEq : s = e ∪ {z} := by
      have hun : s \ e ∪ e = s := sdiff_union_of_subset hpairsub
      have hun' : e ∪ (s \ e) = s := by
        rw [union_comm]
        exact hun
      simpa [hz] using hun'.symm
    have hzT : z ∈ T \ e := by
      have hzmem : z ∈ s \ e := by simp [hz]
      rw [mem_sdiff] at hzmem
      exact mem_sdiff.mpr ⟨hsP.1 hzmem.1, hzmem.2⟩
    refine mem_biUnion.mpr ⟨e, he, ?_⟩
    refine mem_image.mpr ⟨z, hzT, ?_⟩
    simpa [gen] using hsEq.symm
  have hle : F.card ≤ 6 * xs.card * T.card := by
    have hsuble : F.card ≤ ∑ e ∈ pairs, (gen e).card :=
      (card_le_card hcover).trans card_biUnion_le
    have hsum : ∑ e ∈ pairs, (gen e).card = pairs.card * (T.card - 2) := by
      rw [sum_congr rfl hgen, sum_const, Nat.nsmul_eq_mul]
    have hdrop : pairs.card * (T.card - 2) ≤ pairs.card * T.card :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have : F.card ≤ pairs.card * T.card := hsuble.trans (hsum ▸ hdrop)
    simpa [hpair] using this
  have h6L : 6 * xs.card ≤ 4 * T.card := by omega
  have hmul : (6 * xs.card) * T.card ≤ (4 * T.card) * T.card :=
    Nat.mul_le_mul_right _ h6L
  have : F.card ≤ (4 * T.card) * T.card := by
    have hre : 6 * xs.card * T.card = (6 * xs.card) * T.card := by rw [mul_assoc]
    exact hle.trans (hre ▸ hmul)
  simpa [pow_two, mul_assoc] using this

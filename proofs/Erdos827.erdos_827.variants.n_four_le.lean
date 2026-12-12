import FormalConjectures.ErdosProblems.«827»

/-
Martínez and Roldán-Pensado's bound for four points.

Retain the choice of a shared chord and the final count from the previous proof.
If two four-sets assigned to a chord share a third point, the three points
determine their common radius. The possible centers for the entire union
then lie on two circles. Each center allows just one point outside the chord.

Source: https://github.com/lefttosolve2/open-math-agents/blob/8207a6d22f7ed3edda3d41809b21b8d54162366e/proofs/Erdos827.erdos_827.variants.n_four_le.lean
-/

open Finset EuclideanGeometry Erdos827

private lemma two_circles {S : Finset ℝ²} {a b : ℝ²} {r s : ℝ} (ne : a ≠ b)
    (ha : ∀ p ∈ S, dist p a = r) (hb : ∀ p ∈ S, dist p b = s) : S.card ≤ 2 := by
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := two_lt_card_iff.mp h
  exact (eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) ne xy
    (ha x hx) (ha y hy) (ha z hz) (hb x hx) (hb y hy) (hb z hz)).elim xz.symm yz.symm

theorem OMA.solution : type_of% @Erdos827.erdos_827.variants.n_four_le := by
  classical
  refine n_le fun X hX hpos => ?_
  by_contra! hbad
  let Shares (E G : Finset ℝ²) := E ⊆ G ∧ E.card = 2 ∧ ∃ r, ∀ x ∈ G \ E, OnCircleOfRadius (insert x E) r
  have hmatch : ∀ G ∈ X.powersetCard 4, ∃ E, Shares E G := fun G hG => by
    obtain ⟨hGX, hGc⟩ := mem_powersetCard.mp hG
    have hb := hbad G hGX hGc
    unfold HasDistinctCircumradii at hb; push Not at hb
    obtain ⟨T, hT, U, hU, hTc, hUc, hTU, r, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hb
    have hsub : T ∪ U ⊆ G := union_subset hT hU
    have h4 : (T ∪ U).card = 4 := by
      have := card_le_card hsub
      have : 3 < (T ∪ U).card := by
        by_contra! h
        exact hTU ((eq_of_subset_of_card_le subset_union_left (hTc ▸ h)).trans
          (eq_of_subset_of_card_le subset_union_right (hUc ▸ h)).symm)
      omega
    have hfull : T ∪ U = G := eq_of_subset_of_card_le hsub (by omega)
    refine ⟨T ∩ U, inter_subset_left.trans hT, by have := card_union_add_card_inter T U; omega, r,
      fun x hx => ?_⟩
    rcases mem_union.mp (hfull ▸ (mem_sdiff.mp hx).1) with h | h
    · exact ⟨c, fun p hp => hc p (insert_subset h inter_subset_left hp)⟩
    · exact ⟨d, fun p hp => hd p (insert_subset h inter_subset_right hp)⟩
  choose! f hf using hmatch
  let fiber (E : Finset ℝ²) := (X.powersetCard 4).filter (f · = E)
  have hfiber : ∀ E ∈ X.powersetCard 2, (fiber E).card ≤ 3 := fun E hE => by
    obtain ⟨hEX, hEc⟩ := mem_powersetCard.mp hE
    have hpair : (fiber E : Set (Finset ℝ²)).PairwiseDisjoint (· \ E) := by
      intro G hg H hh ne
      obtain ⟨g, ge⟩ := mem_filter.mp hg
      obtain ⟨h, he⟩ := mem_filter.mp hh
      obtain ⟨eg, _, r, gr⟩ := ge ▸ hf G g
      obtain ⟨eh, _, s, hs⟩ := he ▸ hf H h
      obtain ⟨gx, gc⟩ := mem_powersetCard.mp g
      obtain ⟨hx, hc⟩ := mem_powersetCard.mp h
      refine disjoint_left.mpr fun x xg xh => ?_
      have rs : r = s := by
        obtain ⟨u, hu⟩ := gr x xg
        obtain ⟨v, hv⟩ := hs x xh
        by_cases eq : u = v
        · rw [← hu x (mem_insert_self ..), eq, hv x (mem_insert_self ..)]
        · have le := two_circles eq hu hv
          simp [(mem_sdiff.mp xg).2, hEc] at le
      subst s
      let S := (G ∪ H) \ E
      have circles : ∀ z ∈ S, ∃ c : ℝ², ∀ p ∈ insert z E, dist p c = r := by
        intro z hz
        obtain ⟨inGH, out⟩ := mem_sdiff.mp hz
        rcases mem_union.mp inGH with inside | inside
        · exact gr z (mem_sdiff.mpr ⟨inside, out⟩)
        · exact hs z (mem_sdiff.mpr ⟨inside, out⟩)
      choose! C hC using circles
      have inj : Set.InjOn C S := by
        intro y hy z hz eq
        obtain ⟨yg, ye⟩ := mem_sdiff.mp hy
        obtain ⟨zg, ze⟩ := mem_sdiff.mp hz
        have sub := union_subset gx hx
        by_contra yz
        apply hpos.2 (↑(insert y (insert z E)) : Set ℝ²)
        · exact coe_subset.mpr (insert_subset (sub yg) (insert_subset (sub zg) hEX))
        · simp [yz, ye, ze, hEc]
        · refine ⟨C z, r, fun p hp => ?_⟩
          rcases mem_insert.mp (mem_coe.mp hp) with rfl | h'
          · rw [← eq]
            exact hC _ hy _ (mem_insert_self ..)
          · exact hC _ hz _ h'
      have chord (p) (hp : p ∈ E) : ∀ q ∈ S.image C, dist q p = r := by
        intro q hq
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
        rw [dist_comm]
        exact hC _ hz _ (mem_insert_of_mem hp)
      obtain ⟨a, b, ab, e⟩ := card_eq_two.mp hEc
      have bound := two_circles ab (chord a (by simp [e])) (chord b (by simp [e]))
      rw [card_image_of_injOn inj] at bound
      unfold S at bound
      rw [card_sdiff_of_subset (eg.trans subset_union_left)] at bound
      exact ne ((eq_of_subset_of_card_le subset_union_left (by omega : (G ∪ H).card ≤ G.card)).trans
        (eq_of_subset_of_card_le subset_union_right (by omega : (G ∪ H).card ≤ H.card)).symm)
    have hle := card_le_card (show (fiber E).biUnion (· \ E) ⊆ X \ E from
      biUnion_subset.mpr fun G hG => sdiff_subset_sdiff (mem_powersetCard.mp (mem_filter.mp hG).1).1 Subset.rfl)
    rw [card_biUnion hpair, card_sdiff_of_subset hEX, hX, hEc] at hle
    have hsum : ∑ G ∈ fiber E, (G \ E).card = (fiber E).card * 2 := by
      rw [sum_congr rfl fun G hG => by
        obtain ⟨hG4, hGf⟩ := mem_filter.mp hG
        rw [card_sdiff_of_subset (hGf ▸ hf G hG4).1, (mem_powersetCard.mp hG4).2, hEc],
        sum_const, smul_eq_mul]
    omega
  have hsum := card_eq_sum_card_fiberwise (f := f) (s := X.powersetCard 4) (t := X.powersetCard 2)
    fun G hG => mem_powersetCard.mpr ⟨(hf G hG).1.trans (mem_powersetCard.mp hG).1, (hf G hG).2.1⟩
  have hle := (sum_le_sum hfiber).trans_eq (by rw [sum_const, smul_eq_mul, card_powersetCard, hX])
  rw [card_powersetCard, hX] at hsum
  dsimp [fiber] at hle
  have : Nat.choose 9 4 = 126 := by decide
  have : Nat.choose 9 2 = 36 := by decide
  omega

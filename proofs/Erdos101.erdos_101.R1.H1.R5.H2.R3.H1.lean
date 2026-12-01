import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R5.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R5.H2.R3
-- Credit: @remik354

namespace OMA.Proof_Erdos101_R1_H1_R5_H2_R3_H1

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma four_points_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset]
  exact hL.2

private lemma line_eq_of_mem_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma collinear_of_subset_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {X : Set ℝ²} (hX : X ⊆ (L : Set ℝ²)) :
    Collinear ℝ X := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  have hcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
  exact hcol.subset hX

private lemma block_card_le' {S : Finset ℝ²}
    (hx : ∀ p ∈ S, ∀ q ∈ S, p 0 = q 0 → p = q)
    {qsz : ℕ} (hqsz : 0 < qsz) (k : ℕ) :
    (S.filter (fun p => (S.filter (fun q => q 0 < p 0)).card / qsz = k)).card ≤ qsz := by
  let rank : ℝ² → ℕ := fun p => (S.filter (fun q => q 0 < p 0)).card
  have hrank_lt : ∀ p ∈ S, ∀ q ∈ S, p 0 < q 0 → rank p < rank q := by
    intro p hp q hq hpq
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨hrS, hrp⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hrS, hrp.trans hpq⟩
    · intro heq
      have hpm : p ∈ S.filter (fun r => r 0 < q 0) := mem_filter.mpr ⟨hp, hpq⟩
      rw [← heq] at hpm
      exact lt_irrefl _ (mem_filter.mp hpm).2
  have hrank_inj : Set.InjOn rank (S : Set ℝ²) := by
    intro p hp q hq heq
    rcases lt_trichotomy (p 0) (q 0) with hlt | h0 | hgt
    · exact absurd heq (ne_of_lt (hrank_lt p hp q hq hlt))
    · exact hx p hp q hq h0
    · exact absurd heq (ne_of_gt (hrank_lt q hq p hp hgt))
  let B := S.filter (fun p => rank p / qsz = k)
  have hinj : Set.InjOn (fun p => rank p % qsz) (B : Set ℝ²) := by
    intro p hp q hq hmod
    have hpB := mem_filter.mp hp
    have hqB := mem_filter.mp hq
    have hr : rank p = rank q := by
      have h1 := Nat.div_add_mod (rank p) qsz
      have h2 := Nat.div_add_mod (rank q) qsz
      change rank p % qsz = rank q % qsz at hmod
      rw [hpB.2] at h1
      rw [hqB.2] at h2
      omega
    exact hrank_inj hpB.1 hqB.1 hr
  calc B.card
      = (B.image (fun p => rank p % qsz)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range qsz).card := card_le_card (by
        intro r hr
        obtain ⟨p, _, rfl⟩ := mem_image.mp hr
        exact mem_range.mpr (Nat.mod_lt _ hqsz))
    _ = qsz := card_range qsz

private lemma card_eq_three_iff {α : Type*} {s : Finset α} (h : s.card = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, s1, ha, rfl, h1⟩ := card_eq_succ.mp h
  obtain ⟨b, s2, hb, rfl, h2⟩ := card_eq_succ.mp h1
  obtain ⟨c, rfl⟩ := card_eq_one.mp h2
  simp only [mem_insert, mem_singleton, not_or] at ha hb
  exact ⟨a, b, c, ha.1, ha.2, hb, rfl⟩

set_option maxHeartbeats 800000 in
theorem solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3.H1 := by
  intro τ hτ
  let c : ℝ := τ ^ 2 / 4
  have hc : 0 < c := by dsimp [c]; positivity
  let M : ℕ := Nat.ceil (4 / c) + 4
  have hM4 : 4 ≤ M := by dsimp [M]; omega
  have hMpos : 0 < M := by omega
  have hM_gt : 4 / c ≤ (M : ℝ) := by
    have h1 : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / c) : ℝ) ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith
    exact h1.trans h2
  let δ : ℝ := c / (2 * (M : ℝ) ^ 4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((8 * (M : ℝ) + 4 * (M : ℝ) ^ 2) / c)
  let N : ℕ := max (max N0 (2 * M)) 5
  refine ⟨δ, hδ, N, ?_⟩
  intro S T hSN hTS hx _hnc hTcard hstars
  have hSpos : 0 < S.card := by
    have : 5 ≤ S.card := (le_max_right _ _).trans hSN
    omega
  have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  -- Step 1: Collect all 4-point lines meeting T and lower-bound their count.
  let allL : Finset (AffineSubspace ℝ ℝ²) :=
    ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])).filter
      (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hallL_mem : ∀ L : AffineSubspace ℝ ℝ²,
      L ∈ allL ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro L
    simp only [allL, mem_filter, and_iff_right_iff_imp]
    intro hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩
  let LT : Finset (AffineSubspace ℝ ℝ²) := allL.filter (fun L => ∃ p ∈ T, p ∈ L)
  have hLT_card : c * (S.card : ℝ) ^ 2 ≤ (LT.card : ℝ) := by
    have hdeg_p : ∀ p ∈ T, τ * (S.card : ℝ) ≤ ((LT.filter (fun L => p ∈ L)).card : ℝ) := by
      intro p hp
      obtain ⟨Ls, hLs_card, hLs_spec⟩ := hstars p hp
      refine hLs_card.trans ?_
      exact_mod_cast card_le_card (by
        intro L hL
        obtain ⟨hpL, hL4⟩ := hLs_spec L hL
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(hallL_mem L).mpr hL4, p, hp, hpL⟩, hpL⟩)
    have hsum_lb : (T.card : ℝ) * (τ * (S.card : ℝ)) ≤
        ∑ p ∈ T, ((LT.filter (fun L => p ∈ L)).card : ℝ) := by
      calc (T.card : ℝ) * (τ * (S.card : ℝ))
          = ∑ _p ∈ T, (τ * (S.card : ℝ)) := by simp
        _ ≤ ∑ p ∈ T, ((LT.filter (fun L => p ∈ L)).card : ℝ) := sum_le_sum hdeg_p
    have hdouble : (∑ p ∈ T, (LT.filter (fun L => p ∈ L)).card) =
        ∑ L ∈ LT, (T.filter (fun p => p ∈ L)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
    have hsum_ub : (∑ L ∈ LT, (T.filter (fun p => p ∈ L)).card) ≤ 4 * LT.card := by
      calc ∑ L ∈ LT, (T.filter (fun p => p ∈ L)).card
          ≤ ∑ L ∈ LT, (S.filter (fun p => p ∈ L)).card :=
            sum_le_sum fun L _ => card_le_card (filter_subset_filter _ hTS)
        _ = ∑ _L ∈ LT, 4 := sum_congr rfl fun L hL =>
            four_points_card ((hallL_mem L).mp (mem_filter.mp hL).1)
        _ = 4 * LT.card := by simp [mul_comm]
    have hsum_ubR : (∑ p ∈ T, ((LT.filter (fun L => p ∈ L)).card : ℝ)) ≤ 4 * (LT.card : ℝ) := by
      have h1 : (∑ p ∈ T, (LT.filter (fun L => p ∈ L)).card) ≤ 4 * LT.card := by
        rw [hdouble]; exact hsum_ub
      exact_mod_cast h1
    have hT_lb : τ * (S.card : ℝ) * (τ * (S.card : ℝ)) ≤ (T.card : ℝ) * (τ * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hTcard (by positivity)
    have h4LT : τ ^ 2 * (S.card : ℝ) ^ 2 ≤ 4 * (LT.card : ℝ) := by
      nlinarith
    dsimp [c]
    linarith
  -- Step 2: Partition S into M consecutive x-order blocks via rank.
  let rank : ℝ² → ℕ := fun p => (S.filter (fun q => q 0 < p 0)).card
  have hrank_lt_card : ∀ p ∈ S, rank p < S.card := by
    intro p hp
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
    intro heq
    have hpm : p ∈ S.filter (fun q => q 0 < p 0) := by rw [heq]; exact hp
    exact lt_irrefl _ (mem_filter.mp hpm).2
  have hrank_mono : ∀ p ∈ S, ∀ q ∈ S, p 0 < q 0 → rank p < rank q := by
    intro p hp q hq hpq
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨hrS, hrp⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hrS, hrp.trans hpq⟩
    · intro heq
      have hpm : p ∈ S.filter (fun r => r 0 < q 0) := mem_filter.mpr ⟨hp, hpq⟩
      rw [← heq] at hpm
      exact lt_irrefl _ (mem_filter.mp hpm).2
  have hx_of_rank_lt : ∀ p ∈ S, ∀ q ∈ S, rank p < rank q → p 0 < q 0 := by
    intro p hp q hq hlt
    rcases lt_trichotomy (p 0) (q 0) with h | h | h
    · exact h
    · exfalso
      have : p = q := hx p hp q hq h
      subst this
      exact lt_irrefl _ hlt
    · exfalso
      have := hrank_mono q hq p hp h
      omega
  let qsz : ℕ := S.card / M + 1
  have hqsz_pos : 0 < qsz := Nat.succ_pos _
  let bIdx : ℝ² → ℕ := fun p => rank p / qsz
  have hbIdx_lt : ∀ p ∈ S, bIdx p < M := by
    intro p hp
    have hr := hrank_lt_card p hp
    have hmul : S.card < M * qsz := by
      dsimp [qsz]
      have hdiv := Nat.div_add_mod S.card M
      have hmod := Nat.mod_lt S.card hMpos
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact (Nat.div_lt_iff_lt_mul hqsz_pos).mpr (hr.trans hmul)
  let block : ℕ → Finset ℝ² := fun k => S.filter (fun p => bIdx p = k)
  have hblock_card : ∀ k : ℕ, (block k).card ≤ qsz := fun k => block_card_le' hx hqsz_pos k
  have hblock_sep : ∀ k₁ k₂ : ℕ, k₁ < k₂ →
      ∀ u ∈ block k₁, ∀ v ∈ block k₂, u 0 < v 0 := by
    intro k₁ k₂ hk u hu v hv
    obtain ⟨huS, huk⟩ := mem_filter.mp hu
    obtain ⟨hvS, hvk⟩ := mem_filter.mp hv
    apply hx_of_rank_lt u huS v hvS
    have h1 := Nat.div_add_mod (rank u) qsz
    have h2 := Nat.div_add_mod (rank v) qsz
    have hm1 := Nat.mod_lt (rank u) hqsz_pos
    have hm2 := Nat.mod_lt (rank v) hqsz_pos
    have hle : k₁ + 1 ≤ k₂ := hk
    have hstep : qsz * (k₁ + 1) ≤ qsz * k₂ := Nat.mul_le_mul_left qsz hle
    change rank u / qsz = k₁ at huk
    change rank v / qsz = k₂ at hvk
    rw [huk] at h1
    rw [hvk] at h2
    rw [Nat.mul_add, Nat.mul_one] at hstep
    omega
  -- Step 3: Bound lines in LT that hit some block twice.
  let badL : Finset (AffineSubspace ℝ ℝ²) :=
    LT.filter (fun L => ∃ k ∈ range M, 2 ≤ ((block k).filter (fun p => p ∈ L)).card)
  let goodL : Finset (AffineSubspace ℝ ℝ²) :=
    LT.filter (fun L => ∀ k ∈ range M, ((block k).filter (fun p => p ∈ L)).card ≤ 1)
  have hbad_sub : badL ⊆ (range M).biUnion (fun k =>
      ((block k) ×ˢ (block k)).image (fun uv => line[ℝ, uv.1, uv.2])) := by
    intro L hL
    obtain ⟨hLT, k, hkM, h2⟩ := mem_filter.mp hL
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hallL_mem L).mp (mem_filter.mp hLT).1
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (show 1 < ((block k).filter (fun p => p ∈ L)).card by omega)
    obtain ⟨huB, huL⟩ := mem_filter.mp hu
    obtain ⟨hvB, hvL⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨k, hkM, mem_image.mpr
      ⟨(u, v), mem_product.mpr ⟨huB, hvB⟩, line_eq_of_mem_four hL4 huL hvL huv⟩⟩
  have hbad_card : badL.card ≤ M * (qsz * qsz) := by
    calc badL.card
        ≤ ((range M).biUnion (fun k =>
            ((block k) ×ˢ (block k)).image (fun uv => line[ℝ, uv.1, uv.2]))).card :=
          card_le_card hbad_sub
      _ ≤ ∑ k ∈ range M, (((block k) ×ˢ (block k)).image (fun uv => line[ℝ, uv.1, uv.2])).card :=
          card_biUnion_le
      _ ≤ ∑ k ∈ range M, ((block k) ×ˢ (block k)).card :=
          sum_le_sum fun k _ => card_image_le
      _ = ∑ k ∈ range M, (block k).card * (block k).card := by
          simp [card_product]
      _ ≤ ∑ _k ∈ range M, (qsz * qsz) :=
          sum_le_sum fun k _ => Nat.mul_le_mul (hblock_card k) (hblock_card k)
      _ = M * (qsz * qsz) := by simp
  have hbad_real : (badL.card : ℝ) ≤ (c / 2) * (S.card : ℝ) ^ 2 := by
    have hqszR : (qsz : ℝ) ≤ (S.card : ℝ) / (M : ℝ) + 1 := by
      have hdiv : (S.card / M : ℕ) * M ≤ S.card := Nat.div_mul_le_self S.card M
      have hdivR : ((S.card / M : ℕ) : ℝ) * (M : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hdiv
      have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
      have hle : ((S.card / M : ℕ) : ℝ) ≤ (S.card : ℝ) / (M : ℝ) :=
        (le_div_iff₀ hMposR).mpr hdivR
      dsimp [qsz]
      push_cast
      linarith
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hqsz_sq : (M : ℝ) * ((qsz : ℝ) * (qsz : ℝ)) ≤
        (S.card : ℝ) ^ 2 / (M : ℝ) + 2 * (S.card : ℝ) + (M : ℝ) := by
      have h1 : (qsz : ℝ) * (qsz : ℝ) ≤ ((S.card : ℝ) / (M : ℝ) + 1) ^ 2 := by
        rw [sq]
        exact mul_le_mul hqszR hqszR (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hMposR.le
      have hexp : (M : ℝ) * ((S.card : ℝ) / (M : ℝ) + 1) ^ 2 =
          (S.card : ℝ) ^ 2 / (M : ℝ) + 2 * (S.card : ℝ) + (M : ℝ) := by
        field_simp [hMposR.ne']
        ring
      linarith
    have hterm1 : (S.card : ℝ) ^ 2 / (M : ℝ) ≤ (c / 4) * (S.card : ℝ) ^ 2 := by
      have hinv : 1 / (M : ℝ) ≤ c / 4 := by
        rw [div_le_div_iff₀ hMposR (by norm_num : (0 : ℝ) < 4)]
        have := (div_le_iff₀ hc).mp hM_gt
        linarith
      calc (S.card : ℝ) ^ 2 / (M : ℝ) = (1 / (M : ℝ)) * (S.card : ℝ) ^ 2 := by ring
        _ ≤ (c / 4) * (S.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
    have hN0_le : (N0 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast ((le_max_left N0 (2 * M)).trans (le_max_left _ _)).trans hSN
    have hbig : (8 * (M : ℝ) + 4 * (M : ℝ) ^ 2) < c * (S.card : ℝ) := by
      have := (div_lt_iff₀ hc).mp (hN0.trans_le hN0_le)
      linarith
    have hterm2 : 2 * (S.card : ℝ) + (M : ℝ) ≤ (c / 4) * (S.card : ℝ) ^ 2 := by
      have hMS : (M : ℝ) ≤ (S.card : ℝ) := by
        have h1 : 2 * M ≤ S.card := ((le_max_right N0 (2 * M)).trans (le_max_left _ _)).trans hSN
        exact_mod_cast (show M ≤ S.card by omega)
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
      have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos
      nlinarith
    have hbadR : (badL.card : ℝ) ≤ (M : ℝ) * ((qsz : ℝ) * (qsz : ℝ)) := by exact_mod_cast hbad_card
    linarith
  have hgood_card : (c / 2) * (S.card : ℝ) ^ 2 ≤ (goodL.card : ℝ) := by
    have hunion : LT ⊆ badL ∪ goodL := by
      intro L hL
      rw [mem_union]
      by_cases hb : ∃ k ∈ range M, 2 ≤ ((block k).filter (fun p => p ∈ L)).card
      · exact Or.inl (mem_filter.mpr ⟨hL, hb⟩)
      · push Not at hb
        exact Or.inr (mem_filter.mpr ⟨hL, fun k hk => by have := hb k hk; omega⟩)
    have hle : LT.card ≤ badL.card + goodL.card :=
      (card_le_card hunion).trans (card_union_le _ _)
    have hleR : (LT.card : ℝ) ≤ (badL.card : ℝ) + (goodL.card : ℝ) := by exact_mod_cast hle
    linarith
  -- Step 4: Each good line determines 4 distinct block indices (k0, k1, k2, k3) with k0 holding a T-point.
  let hasTuple : AffineSubspace ℝ ℝ² → (Fin 4 → Fin M) → Prop := fun L f =>
    Function.Injective f ∧
    (∃ p ∈ block (f 0).val ∩ T, p ∈ L) ∧
    (∃ p ∈ block (f 1).val, p ∈ L) ∧
    (∃ p ∈ block (f 2).val, p ∈ L) ∧
    (∃ p ∈ block (f 3).val, p ∈ L)
  have hgood_cov : ∀ L ∈ goodL, ∃ f : Fin 4 → Fin M, hasTuple L f := by
    intro L hL
    obtain ⟨hLT, hone⟩ := mem_filter.mp hL
    obtain ⟨hLall, p0, hp0T, hp0L⟩ := mem_filter.mp hLT
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hallL_mem L).mp hLall
    let P := S.filter (fun p => p ∈ L)
    have hPcard : P.card = 4 := four_points_card hL4
    have hp0P : p0 ∈ P := mem_filter.mpr ⟨hTS hp0T, hp0L⟩
    have hP3 : (P.erase p0).card = 3 := by rw [card_erase_of_mem hp0P, hPcard]
    obtain ⟨p1, p2, p3, hp12, hp13, hp23, hP_erase⟩ := card_eq_three_iff hP3
    have hmemP : ∀ x, x ∈ P.erase p0 → x ∈ P ∧ x ≠ p0 := fun x hx' =>
      ⟨(mem_erase.mp hx').2, (mem_erase.mp hx').1⟩
    have hp1P : p1 ∈ P ∧ p1 ≠ p0 := hmemP p1 (by rw [hP_erase]; simp)
    have hp2P : p2 ∈ P ∧ p2 ≠ p0 := hmemP p2 (by rw [hP_erase]; simp)
    have hp3P : p3 ∈ P ∧ p3 ≠ p0 := hmemP p3 (by rw [hP_erase]; simp)
    let pts : Fin 4 → ℝ² := ![p0, p1, p2, p3]
    have hpts_mem : ∀ i : Fin 4, pts i ∈ P := by
      intro i; fin_cases i <;> [exact hp0P; exact hp1P.1; exact hp2P.1; exact hp3P.1]
    have hpts_inj : Function.Injective pts := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [pts, hp1P.2, hp2P.2, hp3P.2, hp1P.2.symm, hp2P.2.symm, hp3P.2.symm,
          hp12, hp13, hp23, hp12.symm, hp13.symm, hp23.symm] at hij ⊢
    let f : Fin 4 → Fin M := fun i =>
      ⟨bIdx (pts i), hbIdx_lt (pts i) (mem_filter.mp (hpts_mem i)).1⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hval : bIdx (pts i) = bIdx (pts j) := congrArg Fin.val hij
      have hki : bIdx (pts i) ∈ range M := mem_range.mpr (f i).2
      have hbi : pts i ∈ (block (bIdx (pts i))).filter (fun p => p ∈ L) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hpts_mem i)).1, rfl⟩,
          (mem_filter.mp (hpts_mem i)).2⟩
      have hbj : pts j ∈ (block (bIdx (pts i))).filter (fun p => p ∈ L) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hpts_mem j)).1, hval.symm⟩,
          (mem_filter.mp (hpts_mem j)).2⟩
      have hpair : ({pts i, pts j} : Finset ℝ²) ⊆ (block (bIdx (pts i))).filter (fun p => p ∈ L) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 := card_le_card hpair
      rw [card_pair (fun h => hne (hpts_inj h))] at h2
      have h1 := hone (bIdx (pts i)) hki
      omega
    refine ⟨f, hf_inj, ?_, ?_, ?_, ?_⟩
    · exact ⟨p0, mem_inter.mpr ⟨mem_filter.mpr ⟨hTS hp0T, rfl⟩, hp0T⟩, hp0L⟩
    · exact ⟨p1, mem_filter.mpr ⟨(mem_filter.mp hp1P.1).1, rfl⟩, (mem_filter.mp hp1P.1).2⟩
    · exact ⟨p2, mem_filter.mpr ⟨(mem_filter.mp hp2P.1).1, rfl⟩, (mem_filter.mp hp2P.1).2⟩
    · exact ⟨p3, mem_filter.mpr ⟨(mem_filter.mp hp3P.1).1, rfl⟩, (mem_filter.mp hp3P.1).2⟩
  -- Step 5: Pigeonhole over all M^4 tuples f : Fin 4 → Fin M.
  let Tuples : Finset (Fin 4 → Fin M) := Finset.univ
  have hTup_ne : Tuples.Nonempty := ⟨fun _ => ⟨0, hMpos⟩, mem_univ _⟩
  have hTup_card : Tuples.card = M ^ 4 := by
    simp [Tuples, Fintype.card_fin]
  have hcov_union : goodL ⊆ Tuples.biUnion (fun f => goodL.filter (fun L => hasTuple L f)) := by
    intro L hL
    obtain ⟨f, hf⟩ := hgood_cov L hL
    exact mem_biUnion.mpr ⟨f, mem_univ _, mem_filter.mpr ⟨hL, hf⟩⟩
  have hsum_ge : goodL.card ≤ ∑ f ∈ Tuples, (goodL.filter (fun L => hasTuple L f)).card :=
    (card_le_card hcov_union).trans card_biUnion_le
  have hex_f : ∃ f ∈ Tuples,
      δ * (S.card : ℝ) ^ 2 ≤ ((goodL.filter (fun L => hasTuple L f)).card : ℝ) := by
    by_contra! hall
    have hlt := sum_lt_sum_of_nonempty hTup_ne hall
    rw [sum_const, nsmul_eq_mul, hTup_card] at hlt
    have hsumR : (goodL.card : ℝ) ≤ ∑ f ∈ Tuples, ((goodL.filter (fun L => hasTuple L f)).card : ℝ) := by
      exact_mod_cast hsum_ge
    have hM4pos : (M : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (by exact_mod_cast hMpos.ne')
    have hprod : ((M ^ 4 : ℕ) : ℝ) * (δ * (S.card : ℝ) ^ 2) = (c / 2) * (S.card : ℝ) ^ 2 := by
      rw [Nat.cast_pow]
      dsimp only [δ]
      field_simp [hM4pos]
    linarith
  obtain ⟨f, _, hf_dense⟩ := hex_f
  let F := goodL.filter (fun L => hasTuple L f)
  have hF_pos : 0 < F.card := by
    have hposR : (0 : ℝ) < (F.card : ℝ) := lt_of_lt_of_le (by positivity) hf_dense
    exact_mod_cast hposR
  obtain ⟨L0, hL0⟩ := card_pos.mp hF_pos
  have hf_inj : Function.Injective f := (mem_filter.mp hL0).2.1
  let A : Finset ℝ² := block (f 0).val ∩ T
  let B : Finset ℝ² := block (f 1).val
  let C : Finset ℝ² := block (f 2).val
  let D : Finset ℝ² := block (f 3).val
  have hA_sub : A ⊆ block (f 0).val := inter_subset_left
  have hA_ne : A.Nonempty := by
    obtain ⟨p, hp, _⟩ := (mem_filter.mp hL0).2.2.1
    exact ⟨p, hp⟩
  have hB_ne : B.Nonempty := by
    obtain ⟨p, hp, _⟩ := (mem_filter.mp hL0).2.2.2.1
    exact ⟨p, hp⟩
  have hC_ne : C.Nonempty := by
    obtain ⟨p, hp, _⟩ := (mem_filter.mp hL0).2.2.2.2.1
    exact ⟨p, hp⟩
  have hD_ne : D.Nonempty := by
    obtain ⟨p, hp, _⟩ := (mem_filter.mp hL0).2.2.2.2.2
    exact ⟨p, hp⟩
  have hdisj_idx : ∀ i j : Fin 4, i ≠ j → Disjoint (block (f i).val) (block (f j).val) := by
    intro i j hij
    rw [disjoint_left]
    intro p hpi hpj
    have h1 := (mem_filter.mp hpi).2
    have h2 := (mem_filter.mp hpj).2
    exact hij (hf_inj (Fin.ext (h1.symm.trans h2)))
  have hne_of_disj : ∀ {U V : Finset ℝ²}, U.Nonempty → Disjoint U V → U ≠ V := by
    intro U V ⟨u, hu⟩ hd hEq
    subst hEq
    exact disjoint_left.mp hd hu hu
  have hsep_idx : ∀ i j : Fin 4, i ≠ j →
      (∀ u ∈ block (f i).val, ∀ v ∈ block (f j).val, u 0 < v 0) ∨
      (∀ u ∈ block (f i).val, ∀ v ∈ block (f j).val, v 0 < u 0) := by
    intro i j hij
    have hvalne : (f i).val ≠ (f j).val := fun h => hij (hf_inj (Fin.ext h))
    rcases lt_or_gt_of_ne hvalne with hlt | hgt
    · exact Or.inl (hblock_sep _ _ hlt)
    · exact Or.inr (fun u hu v hv => hblock_sep _ _ hgt v hv u hu)
  refine ⟨A, B, C, D, inter_subset_right, filter_subset _ _, filter_subset _ _, filter_subset _ _,
    ?_, ?_, ?_⟩
  · -- [A, B, C, D].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨hne_of_disj hA_ne ((hdisj_idx 0 1 (by decide)).mono_left hA_sub),
             hne_of_disj hA_ne ((hdisj_idx 0 2 (by decide)).mono_left hA_sub),
             hne_of_disj hA_ne ((hdisj_idx 0 3 (by decide)).mono_left hA_sub)⟩,
            ⟨hne_of_disj hB_ne (hdisj_idx 1 2 (by decide)),
             hne_of_disj hB_ne (hdisj_idx 1 3 (by decide))⟩,
            hne_of_disj hC_ne (hdisj_idx 2 3 (by decide))⟩
  · -- Pairwise x-separation
    intro U hU V hV hUV
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU hV
    rcases hU with rfl | rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl | rfl
    · exact (hUV rfl).elim
    · rcases hsep_idx 0 1 (by decide) with h | h
      · exact Or.inl fun u hu v hv => h u (hA_sub hu) v hv
      · exact Or.inr fun u hu v hv => h u (hA_sub hu) v hv
    · rcases hsep_idx 0 2 (by decide) with h | h
      · exact Or.inl fun u hu v hv => h u (hA_sub hu) v hv
      · exact Or.inr fun u hu v hv => h u (hA_sub hu) v hv
    · rcases hsep_idx 0 3 (by decide) with h | h
      · exact Or.inl fun u hu v hv => h u (hA_sub hu) v hv
      · exact Or.inr fun u hu v hv => h u (hA_sub hu) v hv
    · rcases hsep_idx 1 0 (by decide) with h | h
      · exact Or.inl fun u hu v hv => h u hu v (hA_sub hv)
      · exact Or.inr fun u hu v hv => h u hu v (hA_sub hv)
    · exact (hUV rfl).elim
    · exact hsep_idx 1 2 (by decide)
    · exact hsep_idx 1 3 (by decide)
    · rcases hsep_idx 2 0 (by decide) with h | h
      · exact Or.inl fun u hu v hv => h u hu v (hA_sub hv)
      · exact Or.inr fun u hu v hv => h u hu v (hA_sub hv)
    · exact hsep_idx 2 1 (by decide)
    · exact (hUV rfl).elim
    · exact hsep_idx 2 3 (by decide)
    · rcases hsep_idx 3 0 (by decide) with h | h
      · exact Or.inl fun u hu v hv => h u hu v (hA_sub hv)
      · exact Or.inr fun u hu v hv => h u hu v (hA_sub hv)
    · exact hsep_idx 3 1 (by decide)
    · exact hsep_idx 3 2 (by decide)
    · exact (hUV rfl).elim
  · -- Inject F into (A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D, Collinear ...)
    let EAB := (A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D,
      Collinear ℝ ({ab.1, ab.2, u, v} : Set ℝ²))
    have hF_le : F.card ≤ EAB.card := by
      have hex_ab : ∀ L ∈ F, ∃ ab : ℝ² × ℝ², ab.1 ∈ A ∧ ab.2 ∈ B ∧ ab.1 ∈ L ∧ ab.2 ∈ L ∧
          ∃ u ∈ C, ∃ v ∈ D, u ∈ L ∧ v ∈ L := by
        intro L hL
        obtain ⟨_, _, ⟨a, ha, haL⟩, ⟨b, hb, hbL⟩, ⟨u, hu, huL⟩, ⟨v, hv, hvL⟩⟩ := mem_filter.mp hL
        exact ⟨(a, b), ha, hb, haL, hbL, u, hu, v, hv, huL, hvL⟩
      choose g hg using hex_ab
      let φ : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L => if h : L ∈ F then g L h else (0, 0)
      refine card_le_card_of_injOn φ ?_ ?_
      · intro L hL
        have hLm : L ∈ F := hL
        change φ L ∈ EAB
        dsimp only [φ]
        rw [dif_pos hLm]
        obtain ⟨ha, hb, haL, hbL, u, hu, v, hv, huL, hvL⟩ := hg L hLm
        have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
          (hallL_mem L).mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hLm).1).1).1
        refine mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, u, hu, v, hv, ?_⟩
        refine collinear_of_subset_line hL4 ?_
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · intro L1 hL1 L2 hL2 heq
        have h1 : L1 ∈ F := hL1
        have h2 : L2 ∈ F := hL2
        change φ L1 = φ L2 at heq
        dsimp only [φ] at heq
        rw [dif_pos h1, dif_pos h2] at heq
        obtain ⟨ha1, hb1, haL1, hbL1, _⟩ := hg L1 h1
        obtain ⟨_, _, haL2, hbL2, _⟩ := hg L2 h2
        have hne : (g L1 h1).1 ≠ (g L1 h1).2 := fun h =>
          disjoint_left.mp ((hdisj_idx 0 1 (by decide)).mono_left hA_sub) ha1 (h ▸ hb1)
        have hL1_4 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
          (hallL_mem L1).mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h1).1).1).1
        have hL2_4 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
          (hallL_mem L2).mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h2).1).1).1
        rw [← line_eq_of_mem_four hL1_4 haL1 hbL1 hne,
            ← line_eq_of_mem_four hL2_4 (heq ▸ haL2) (heq ▸ hbL2) hne]
    exact hf_dense.trans (by exact_mod_cast hF_le)

end OMA.Proof_Erdos101_R1_H1_R5_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3.H1 :=
  OMA.Proof_Erdos101_R1_H1_R5_H2_R3_H1.solution

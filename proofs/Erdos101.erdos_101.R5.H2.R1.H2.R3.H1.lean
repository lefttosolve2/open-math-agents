import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R5.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R1.H2.R3
-- Credit: @tarnhold

/-! Quadrant concentration, incidence double-counting, and complete-4-line minimum-degree core peeling. -/

open EuclideanGeometry
open scoped Classical

private lemma line_mem_erase_of_notMem_r5 {W : Finset ℝ²} {l : AffineSubspace ℝ ℝ²} {p : ℝ²}
    (hl : l ∈ linesWithPointsFor 4 (W : Set ℝ²)) (hp : p ∉ l) :
    l ∈ linesWithPointsFor 4 ((W.erase p : Finset ℝ²) : Set ℝ²) := by
  have hinter : (l : Set ℝ²) ∩ ((W.erase p : Finset ℝ²) : Set ℝ²) = (l : Set ℝ²) ∩ (W : Set ℝ²) := by
    ext q
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨hql, _, hqW⟩
      exact ⟨hql, hqW⟩
    · rintro ⟨hql, hqW⟩
      refine ⟨hql, fun hqp => hp (hqp ▸ hql), hqW⟩
  have hcard : ((l : Set ℝ²) ∩ ((W.erase p : Finset ℝ²) : Set ℝ²)).ncard = 4 := by
    rw [hinter]
    exact hl.2
  have h2 : 1 < ((W.erase p).filter (fun q => q ∈ l)).card := by
    have heq : (((W.erase p).filter (fun q => q ∈ l) : Finset ℝ²) : Set ℝ²) =
        (l : Set ℝ²) ∩ ((W.erase p : Finset ℝ²) : Set ℝ²) := by
      ext q
      simp [and_comm]
    rw [← Set.ncard_coe_finset, heq, hcard]
    decide
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  obtain ⟨haW, hal⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbW, hbl⟩ := Finset.mem_filter.mp hb
  obtain ⟨⟨u, _, v, _, _, rfl⟩, _⟩ := hl
  have hline : line[ℝ, a, b] = line[ℝ, u, v] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hal hbl hab
  refine ⟨⟨a, haW, b, hbW, hab, hline⟩, hcard⟩

private lemma peel_core_r5 (t : ℝ) (ht : 0 ≤ t) :
    ∀ n : ℕ, ∀ (U' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
      U'.card = n →
      (∀ l ∈ L', l ∈ linesWithPointsFor 4 (U' : Set ℝ²)) →
      ∃ (U'' : Finset ℝ²) (L'' : Finset (AffineSubspace ℝ ℝ²)),
        U'' ⊆ U' ∧ L'' ⊆ L' ∧
        (∀ l ∈ L'', l ∈ linesWithPointsFor 4 (U'' : Set ℝ²)) ∧
        (L'.card : ℝ) - (L''.card : ℝ) ≤ t * ((U'.card : ℝ) - (U''.card : ℝ)) ∧
        (∀ p ∈ U'', t ≤ ((L''.filter (fun l => p ∈ l)).card : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U' L' hcard hL'
    by_cases hall : ∀ p ∈ U', t ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)
    · exact ⟨U', L', Finset.Subset.refl _, Finset.Subset.refl _, hL', by simp, hall⟩
    · push Not at hall
      obtain ⟨p, hpU', hpdeg⟩ := hall
      let U1 : Finset ℝ² := U'.erase p
      let L1 : Finset (AffineSubspace ℝ ℝ²) := L'.filter (fun l => p ∉ l)
      have hU1_lt : U1.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hpU'
      have hL1_four : ∀ l ∈ L1, l ∈ linesWithPointsFor 4 (U1 : Set ℝ²) := by
        intro l hl
        obtain ⟨hlL', hpl⟩ := Finset.mem_filter.mp hl
        exact line_mem_erase_of_notMem_r5 (hL' l hlL') hpl
      obtain ⟨U'', L'', hU''1, hL''1, hL''four, hloss, hmindeg⟩ :=
        ih U1.card hU1_lt U1 L1 rfl hL1_four
      refine ⟨U'', L'', hU''1.trans (Finset.erase_subset p U'),
        hL''1.trans (Finset.filter_subset _ L'), hL''four, ?_, hmindeg⟩
      have hsplit_L : (L'.filter (fun l => p ∈ l)).card + L1.card = L'.card :=
        Finset.card_filter_add_card_filter_not (s := L') (p := fun l => p ∈ l)
      have hsplit_U : U1.card + 1 = U'.card := Finset.card_erase_add_one hpU'
      have hsplit_Lr : ((L'.filter (fun l => p ∈ l)).card : ℝ) + (L1.card : ℝ) = (L'.card : ℝ) := by
        exact_mod_cast hsplit_L
      have hsplit_Ur : (U1.card : ℝ) + 1 = (U'.card : ℝ) := by
        exact_mod_cast hsplit_U
      nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R3.H1 := by
  intro c hc _ U W hWU _ hnz hdeg hWcard
  let Q : Bool × Bool → Finset ℝ² := fun sb =>
    let s0 : ℝ := if sb.1 then 1 else -1
    let s1 : ℝ := if sb.2 then 1 else -1
    W.filter (fun u => 0 < s0 * u 0 ∧ 0 < s1 * u 1)
  have hcov : W ⊆ Finset.univ.biUnion Q := by
    intro u hu
    obtain ⟨h0, h1⟩ := hnz u hu
    let b0 : Bool := decide (0 < u 0)
    let b1 : Bool := decide (0 < u 1)
    refine Finset.mem_biUnion.mpr ⟨(b0, b1), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hu, ?_, ?_⟩⟩
    · by_cases hpos : 0 < u 0
      · simp [b0, hpos]
      · have hneg : u 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
        simp [b0, hpos]; linarith
    · by_cases hpos : 0 < u 1
      · simp [b1, hpos]
      · have hneg : u 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) h1
        simp [b1, hpos]; linarith
  obtain ⟨sb0, _, hsbmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Bool × Bool)) (fun sb => (Q sb).card)
      ⟨(true, true), Finset.mem_univ _⟩
  have hW_le4 : W.card ≤ 4 * (Q sb0).card := by
    calc
      W.card ≤ (Finset.univ.biUnion Q).card := Finset.card_le_card hcov
      _ ≤ ∑ sb : Bool × Bool, (Q sb).card := Finset.card_biUnion_le
      _ ≤ ∑ _sb : Bool × Bool, (Q sb0).card := Finset.sum_le_sum fun sb hs => hsbmax sb hs
      _ = 4 * (Q sb0).card := by simp
  let s0 : ℝ := if sb0.1 then 1 else -1
  let s1 : ℝ := if sb0.2 then 1 else -1
  have hs0 : s0 = 1 ∨ s0 = -1 := by dsimp [s0]; split_ifs <;> simp
  have hs1 : s1 = 1 ∨ s1 = -1 := by dsimp [s1]; split_ifs <;> simp
  let W' : Finset ℝ² := Q sb0
  have hW'card : (c / 4) * (U.card : ℝ) ≤ (W'.card : ℝ) := by
    have h1 : (W.card : ℝ) ≤ 4 * (W'.card : ℝ) := by exact_mod_cast hW_le4
    linarith
  have hfin : (linesWithPointsFor 4 (U : Set ℝ²)).Finite := by
    apply (U.finite_toSet.image2 (fun p q => line[ℝ, p, q]) U.finite_toSet).subset
    rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
    exact ⟨p, hp, q, hq, he⟩
  let L0 : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
  have hL0_mem : ∀ l, l ∈ L0 ↔ l ∈ linesWithPointsFor 4 (U : Set ℝ²) := fun _ => hfin.mem_toFinset
  have hL0_four : ∀ l ∈ L0, l ∈ linesWithPointsFor 4 (U : Set ℝ²) := fun l hl => (hL0_mem l).mp hl
  have hL0_deg : ∀ u ∈ W, c * (U.card : ℝ) ≤ ((L0.filter (fun l => u ∈ l)).card : ℝ) := by
    intro u hu
    obtain ⟨Lset, hLset_card, hLset⟩ := hdeg u hu
    have hsub : Lset ⊆ L0.filter (fun l => u ∈ l) := by
      intro l hl
      exact Finset.mem_filter.mpr ⟨(hL0_mem l).mpr (hLset l hl).2, (hLset l hl).1⟩
    exact hLset_card.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hdouble : ∑ u ∈ W, (L0.filter (fun l => u ∈ l)).card =
      ∑ l ∈ L0, (W.filter (fun u => u ∈ l)).card := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := L0) (r := fun u l => u ∈ l)
  have hline4 : ∀ l ∈ L0, (W.filter (fun u => u ∈ l)).card ≤ 4 := by
    intro l hl
    have h4 : (U.filter (fun u => u ∈ l)).card = 4 := by
      have heq : ((U.filter (fun u => u ∈ l) : Finset ℝ²) : Set ℝ²) = (l : Set ℝ²) ∩ (U : Set ℝ²) := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, heq]
      exact (hL0_four l hl).2
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hWU)).trans_eq h4
  have hL0_card : (c ^ 2 / 4) * (U.card : ℝ) ^ 2 ≤ (L0.card : ℝ) := by
    have hsum_le : ∑ u ∈ W, (L0.filter (fun l => u ∈ l)).card ≤ 4 * L0.card := by
      rw [hdouble]
      calc
        ∑ l ∈ L0, (W.filter (fun u => u ∈ l)).card ≤ ∑ _l ∈ L0, 4 := Finset.sum_le_sum hline4
        _ = 4 * L0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_ge : (W.card : ℝ) * (c * (U.card : ℝ)) ≤
        ∑ u ∈ W, ((L0.filter (fun l => u ∈ l)).card : ℝ) := by
      calc
        (W.card : ℝ) * (c * (U.card : ℝ)) = ∑ _u ∈ W, c * (U.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ W, ((L0.filter (fun l => u ∈ l)).card : ℝ) := Finset.sum_le_sum hL0_deg
    have hsum_r : ∑ u ∈ W, ((L0.filter (fun l => u ∈ l)).card : ℝ) ≤ 4 * (L0.card : ℝ) := by
      exact_mod_cast hsum_le
    have hmul : (c * (U.card : ℝ)) * (c * (U.card : ℝ)) ≤ (W.card : ℝ) * (c * (U.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hWcard (mul_nonneg hc.le (Nat.cast_nonneg _))
    nlinarith
  let t : ℝ := (c ^ 2 / 8) * (U.card : ℝ)
  have ht : 0 ≤ t := mul_nonneg (div_nonneg (sq_nonneg c) (by norm_num)) (Nat.cast_nonneg _)
  obtain ⟨U', L', hU'U, _, hL'four, hloss, hmindeg⟩ :=
    peel_core_r5 t ht U.card U L0 rfl hL0_four
  have hL'card : (c ^ 2 / 8) * (U.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by
    have hU'_nn : (0 : ℝ) ≤ (U'.card : ℝ) := Nat.cast_nonneg _
    have h1 : t * ((U.card : ℝ) - (U'.card : ℝ)) ≤ t * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) ht
    have h2 : t * (U.card : ℝ) = (c ^ 2 / 8) * (U.card : ℝ) ^ 2 := by dsimp [t]; ring
    linarith
  refine ⟨s0, s1, W', U', L', hs0, hs1, Finset.filter_subset _ W, hU'U, hW'card, ?_, hL'four, hL'card, hmindeg⟩
  intro u hu
  exact (Finset.mem_filter.mp hu).2

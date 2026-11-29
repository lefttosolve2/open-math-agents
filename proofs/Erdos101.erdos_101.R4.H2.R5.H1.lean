import OMAReductions.R_Erdos101_erdos_101_R4_H2_R5

-- Step Erdos101.erdos_101.R4.H2.R5.H1: hypothesis H1 of reduction Erdos101.erdos_101.R4.H2.R5
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R4_H2_R5_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

private lemma od_lines_subset_image (k : ℕ) (S : Finset ℝ²) :
    linesWithPointsFor k (S : Set ℝ²) ⊆
      ↑((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])) := by
  intro L hL
  rcases hL.1 with ⟨p, hp, q, hq, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

private lemma od_line_eq_of_two {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma od_card_P {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

private lemma od_pair_bound (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * S.card - S.card := by
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF12 : ∀ L ∈ A, (F L).card = 12 := fun L hL => by
    dsimp only [F]
    rw [Finset.offDiag_card _, od_card_P (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L1 hL1 L2 hL2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    exact hne (od_line_eq_of_two (hA L1 (Finset.mem_coe.mp hL1))
      (hA L2 (Finset.mem_coe.mp hL2)) hpq_ne
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
  have hsub : A.biUnion F ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hm
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hbi : (A.biUnion F).card = 12 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF12, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    12 * A.card = (A.biUnion F).card := hbi.symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := Finset.offDiag_card S

private lemma od_lineSum (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = 4 * A.card := by
  rw [Finset.sum_congr rfl (fun L hL => od_card_P (hA L hL)), Finset.sum_const, smul_eq_mul, mul_comm]

private lemma od_incidence (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) := by
  constructor
  · rw [← od_lineSum S A hA]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  · intro p hp
    let F : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
    have hF3 : ∀ L ∈ A.filter (fun L => p ∈ L), (F L).card = 3 := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      have hpm : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
      dsimp only [F]
      rw [Finset.card_erase_of_mem hpm, od_card_P (hA L hLA)]
    have hdisj : ((A.filter (fun L => p ∈ L) : Finset _) :
        Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hL1)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hL2)
      exact hne (od_line_eq_of_two (hA L1 h1.1) (hA L2 h2.1) (Ne.symm hqp) h1.2
        (Finset.mem_filter.mp hq1').2 h2.2 (Finset.mem_filter.mp hq2').2)
    have hsub : (A.filter (fun L => p ∈ L)).biUnion F ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hq'⟩ := Finset.mem_erase.mp hm
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hq').1⟩
    have hbi : ((A.filter (fun L => p ∈ L)).biUnion F).card =
        3 * (A.filter (fun L => p ∈ L)).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF3, Finset.sum_const, smul_eq_mul,
        mul_comm]
    calc 3 * (A.filter (fun L => p ∈ L)).card
        = ((A.filter (fun L => p ∈ L)).biUnion F).card := hbi.symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hp

private lemma od_lines_finset (S : Finset ℝ²) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²), (A : Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor 4 (S : Set ℝ²) := by
  refine ⟨((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²)), ?_⟩
  ext L
  constructor
  · intro h
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
  · intro h
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (od_lines_subset_image 4 S h), h⟩)

private lemma od_t4_pair (U : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card * U.card - U.card := by
  obtain ⟨A, hA⟩ := od_lines_finset U
  rw [← hA, Set.ncard_coe_finset]
  exact od_pair_bound U A (fun L hL => by rw [← hA]; exact Finset.mem_coe.mpr hL)

private lemma od_t4_le_sq (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card ^ 2 := by
  have h := od_t4_pair S
  have h2 : S.card * S.card - S.card ≤ S.card ^ 2 := by rw [sq]; exact Nat.sub_le _ _
  omega

private lemma od_apex (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)) (hU : 0 < U.card)
    (hΔ : Δ ⊆ U.powersetCard 3) :
    ∃ v ∈ U, 3 * Δ.card ≤ U.card * (Δ.filter (fun s => v ∈ s)).card := by
  have hsum : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card = 3 * Δ.card := by
    have h1 : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card =
        ∑ s ∈ Δ, (U.filter (fun v => v ∈ s)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    have h2 : ∑ s ∈ Δ, (U.filter (fun v => v ∈ s)).card = ∑ _s ∈ Δ, 3 := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hsU, hs3⟩ := Finset.mem_powersetCard.mp (hΔ hs)
      have : U.filter (fun v => v ∈ s) = s := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsU h, h⟩⟩
      rw [this, hs3]
    rw [h1, h2, Finset.sum_const, smul_eq_mul, mul_comm]
  by_contra hno
  push_neg at hno
  have hne : U.Nonempty := Finset.card_pos.mp hU
  have hlt : ∑ v ∈ U, U.card * (Δ.filter (fun s => v ∈ s)).card < ∑ _v ∈ U, 3 * Δ.card :=
    Finset.sum_lt_sum_of_nonempty hne hno
  rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

theorem leaf : OMA.R_Erdos101_erdos_101_R4_H2_R5.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R4_H2_R5.H1
  intro η hη
  refine ⟨⌈3 / η ^ 4⌉₊, ?_⟩
  intro n X Y E hN hX hY hE hEc
  have hη4 : 0 < η ^ 4 := by positivity
  have hn3 : 3 / η ^ 4 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hnη : 3 ≤ η ^ 4 * (n : ℝ) := by
    have := (div_le_iff₀ hη4).mp hn3
    linarith
  have hnpos : (0 : ℝ) < n := by
    by_contra hcon
    push_neg at hcon
    nlinarith
  have CS : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ),
      (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
    intro ι s f
    have h := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
    linarith [h, mul_comm ((s.card : ℝ)) (∑ i ∈ s, f i ^ 2)]
  have N2 : E.card = ∑ y ∈ Y, (X.filter (fun x => (x, y) ∈ E)).card := by
    have h1 : E = (X ×ˢ Y).filter (fun q => q ∈ E) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · intro hq
        exact ⟨hE hq, hq⟩
      · exact fun h => h.2
    rw [congrArg Finset.card h1, Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.card_filter]
  have N1 : ∑ p ∈ X ×ˢ X, (Y.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card =
      ∑ y ∈ Y, (X.filter (fun x => (x, y) ∈ E)).card ^ 2 := by
    have hc : ∀ p : ℝ² × ℝ², (Y.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card =
        ∑ z ∈ Y, (if (p.1, z) ∈ E ∧ (p.2, z) ∈ E then 1 else 0) :=
      fun p => Finset.card_filter _ _
    rw [Finset.sum_congr rfl (fun p _ => hc p), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.card_filter]
    have hprod : (X ×ˢ X).filter (fun p : ℝ² × ℝ² => (p.1, z) ∈ E ∧ (p.2, z) ∈ E) =
        (X.filter (fun x => (x, z) ∈ E)) ×ˢ (X.filter (fun x => (x, z) ∈ E)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    rw [hprod, Finset.card_product, sq]
  have hG : (((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) =>
      (pq.1.1, pq.2.1) ∈ E ∧ (pq.1.1, pq.2.2) ∈ E ∧ (pq.1.2, pq.2.1) ∈ E ∧
        (pq.1.2, pq.2.2) ∈ E)).card =
      ∑ p ∈ X ×ˢ X, (Y.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card ^ 2 := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    have hprod : (Y ×ˢ Y).filter (fun q : ℝ² × ℝ² => (p.1, q.1) ∈ E ∧ (p.1, q.2) ∈ E ∧
        (p.2, q.1) ∈ E ∧ (p.2, q.2) ∈ E) =
        (Y.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)) ×ˢ
          (Y.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)) := by
      ext ⟨y, y'⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    rw [sq, ← Finset.card_product, ← hprod, Finset.card_filter]
    try rfl
  have hdeg : (((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) =>
      (pq.1.1, pq.2.1) ∈ E ∧ (pq.1.1, pq.2.2) ∈ E ∧ (pq.1.2, pq.2.1) ∈ E ∧
        (pq.1.2, pq.2.2) ∈ E)).card ≤
      ((X.offDiag ×ˢ Y.offDiag).filter (fun pq => (pq.1.1, pq.2.1) ∈ E ∧
        (pq.1.1, pq.2.2) ∈ E ∧ (pq.1.2, pq.2.1) ∈ E ∧ (pq.1.2, pq.2.2) ∈ E)).card +
      (X.card * (Y.card * Y.card) + X.card * X.card * Y.card) := by
    have hsub : ((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) =>
        (pq.1.1, pq.2.1) ∈ E ∧ (pq.1.1, pq.2.2) ∈ E ∧ (pq.1.2, pq.2.1) ∈ E ∧
          (pq.1.2, pq.2.2) ∈ E) ⊆
        ((X.offDiag ×ˢ Y.offDiag).filter (fun pq => (pq.1.1, pq.2.1) ∈ E ∧
          (pq.1.1, pq.2.2) ∈ E ∧ (pq.1.2, pq.2.1) ∈ E ∧ (pq.1.2, pq.2.2) ∈ E)) ∪
        ((X ×ˢ (Y ×ˢ Y)).image (fun t : ℝ² × (ℝ² × ℝ²) => ((t.1, t.1), t.2)) ∪
          ((X ×ˢ X) ×ˢ Y).image (fun t : (ℝ² × ℝ²) × ℝ² => (t.1, (t.2, t.2)))) := by
      rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ hg
      obtain ⟨hmem, hpred⟩ := Finset.mem_filter.mp hg
      simp only [Finset.mem_product] at hmem
      obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hmem
      by_cases hxx : x = x'
      · apply Finset.mem_union_right
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨(x, (y, y')),
          Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hy'⟩⟩, by rw [hxx]⟩
      by_cases hyy : y = y'
      · apply Finset.mem_union_right
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨((x, x'), y),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx, hx'⟩, hy⟩, by rw [hyy]⟩
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_offDiag.mpr ⟨hx, hx', hxx⟩, Finset.mem_offDiag.mpr ⟨hy, hy', hyy⟩⟩, hpred⟩
    have h0 := Finset.card_le_card hsub
    have h1 := Finset.card_union_le ((X.offDiag ×ˢ Y.offDiag).filter (fun pq => (pq.1.1, pq.2.1) ∈ E ∧
          (pq.1.1, pq.2.2) ∈ E ∧ (pq.1.2, pq.2.1) ∈ E ∧ (pq.1.2, pq.2.2) ∈ E))
      ((X ×ˢ (Y ×ˢ Y)).image (fun t : ℝ² × (ℝ² × ℝ²) => ((t.1, t.1), t.2)) ∪
          ((X ×ˢ X) ×ˢ Y).image (fun t : (ℝ² × ℝ²) × ℝ² => (t.1, (t.2, t.2))))
    have h2 := Finset.card_union_le
      ((X ×ˢ (Y ×ˢ Y)).image (fun t : ℝ² × (ℝ² × ℝ²) => ((t.1, t.1), t.2)))
      (((X ×ˢ X) ×ˢ Y).image (fun t : (ℝ² × ℝ²) × ℝ² => (t.1, (t.2, t.2))))
    have h3 : ((X ×ˢ (Y ×ˢ Y)).image (fun t : ℝ² × (ℝ² × ℝ²) => ((t.1, t.1), t.2))).card ≤
        X.card * (Y.card * Y.card) := by
      calc _ ≤ (X ×ˢ (Y ×ˢ Y)).card := Finset.card_image_le
        _ = _ := by rw [Finset.card_product, Finset.card_product]
    have h4 : (((X ×ˢ X) ×ˢ Y).image (fun t : (ℝ² × ℝ²) × ℝ² => (t.1, (t.2, t.2)))).card ≤
        X.card * X.card * Y.card := by
      calc _ ≤ ((X ×ˢ X) ×ˢ Y).card := Finset.card_image_le
        _ = _ := by rw [Finset.card_product, Finset.card_product]
    omega
  -- real inequalities
  have e1 : ((E.card : ℕ) : ℝ) = ∑ y ∈ Y, (((X.filter (fun x => (x, y) ∈ E)).card : ℕ) : ℝ) := by
    rw [N2, Nat.cast_sum]
  have e2 : (∑ p ∈ X ×ˢ X, (((Y.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℕ) : ℝ)) =
      ∑ y ∈ Y, (((X.filter (fun x => (x, y) ∈ E)).card : ℕ) : ℝ) ^ 2 := by
    rw [← Nat.cast_sum, N1, Nat.cast_sum]
    simp only [Nat.cast_pow]
  have e3 : ((((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) =>
      (pq.1.1, pq.2.1) ∈ E ∧ (pq.1.1, pq.2.2) ∈ E ∧ (pq.1.2, pq.2.1) ∈ E ∧
        (pq.1.2, pq.2.2) ∈ E)).card : ℝ) =
      ∑ p ∈ X ×ˢ X, (((Y.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℕ) : ℝ) ^ 2 := by
    rw [hG, Nat.cast_sum]
    simp only [Nat.cast_pow]
  have hS1 : ((E.card : ℕ) : ℝ) ^ 2 ≤ (Y.card : ℝ) *
      ∑ p ∈ X ×ˢ X, (((Y.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℕ) : ℝ) := by
    rw [e1, e2]
    exact CS Y (fun y => (((X.filter (fun x => (x, y) ∈ E)).card : ℕ) : ℝ))
  have hS2 := CS (X ×ˢ X) (fun p => (((Y.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℕ) : ℝ))
  rw [Finset.card_product, Nat.cast_mul, ← e3] at hS2
  set Gc := ((((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun pq : (ℝ² × ℝ²) × (ℝ² × ℝ²) =>
      (pq.1.1, pq.2.1) ∈ E ∧ (pq.1.1, pq.2.2) ∈ E ∧ (pq.1.2, pq.2.1) ∈ E ∧
        (pq.1.2, pq.2.2) ∈ E)).card : ℝ) with hGc
  set Sm := ∑ p ∈ X ×ˢ X, (((Y.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℕ) : ℝ)
    with hSm
  have hSm0 : 0 ≤ Sm := Finset.sum_nonneg (fun p _ => by positivity)
  have hGc0 : 0 ≤ Gc := by positivity
  have hXn : (X.card : ℝ) ≤ n := by exact_mod_cast hX
  have hYn : (Y.card : ℝ) ≤ n := by exact_mod_cast hY
  have hX0 : (0 : ℝ) ≤ X.card := by positivity
  have hY0 : (0 : ℝ) ≤ Y.card := by positivity
  have hE0 : (0 : ℝ) ≤ η * (n : ℝ) ^ 2 := by positivity
  -- E^4 ≤ Y^2 * Sm^2 ≤ Y^2 * X^2 * Gc ≤ n^4 * Gc
  have hA1 : (((E.card : ℕ) : ℝ) ^ 2) ^ 2 ≤ ((Y.card : ℝ) * Sm) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hS1 2
  have hA2 : ((Y.card : ℝ) * Sm) ^ 2 ≤ (Y.card : ℝ) ^ 2 * ((X.card : ℝ) * (X.card : ℝ) * Gc) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hS2 (by positivity)
  have hA3 : (η * (n : ℝ) ^ 2) ^ 4 ≤ ((E.card : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ hE0 hEc 4
  have hXX : (X.card : ℝ) * X.card ≤ (n : ℝ) * n := mul_le_mul hXn hXn hX0 (by positivity)
  have hYY : (Y.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hY0 hYn 2
  have hA4 : (Y.card : ℝ) ^ 2 * ((X.card : ℝ) * (X.card : ℝ) * Gc) ≤
      (n : ℝ) ^ 2 * ((n : ℝ) * n * Gc) := by
    apply mul_le_mul hYY _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hXX hGc0
  have hkey : (n : ℝ) ^ 4 * (η ^ 4 * (n : ℝ) ^ 4) ≤ (n : ℝ) ^ 4 * Gc := by
    have e4 : (((E.card : ℕ) : ℝ) ^ 2) ^ 2 = ((E.card : ℕ) : ℝ) ^ 4 := by ring
    have e5 : (η * (n : ℝ) ^ 2) ^ 4 = (n : ℝ) ^ 4 * (η ^ 4 * (n : ℝ) ^ 4) := by ring
    have e6 : (n : ℝ) ^ 2 * ((n : ℝ) * n * Gc) = (n : ℝ) ^ 4 * Gc := by ring
    linarith
  have hGlow : η ^ 4 * (n : ℝ) ^ 4 ≤ Gc := le_of_mul_le_mul_left hkey (by positivity)
  have hdegR : Gc ≤ (((X.offDiag ×ˢ Y.offDiag).filter (fun pq => (pq.1.1, pq.2.1) ∈ E ∧
        (pq.1.1, pq.2.2) ∈ E ∧ (pq.1.2, pq.2.1) ∈ E ∧ (pq.1.2, pq.2.2) ∈ E)).card : ℝ) +
      ((X.card : ℝ) * ((Y.card : ℝ) * Y.card) + (X.card : ℝ) * X.card * Y.card) := by
    rw [hGc]
    exact_mod_cast hdeg
  have hc1 : (X.card : ℝ) * ((Y.card : ℝ) * Y.card) ≤ (n : ℝ) ^ 3 := by
    have := mul_le_mul hXn (mul_le_mul hYn hYn hY0 (by positivity)) (by positivity) (by positivity)
    calc (X.card : ℝ) * ((Y.card : ℝ) * Y.card) ≤ (n : ℝ) * ((n : ℝ) * n) := this
      _ = (n : ℝ) ^ 3 := by ring
  have hc2 : (X.card : ℝ) * X.card * Y.card ≤ (n : ℝ) ^ 3 := by
    have := mul_le_mul hXX hYn hY0 (by positivity)
    calc (X.card : ℝ) * X.card * Y.card ≤ (n : ℝ) * n * n := this
      _ = (n : ℝ) ^ 3 := by ring
  have hfin : (n : ℝ) ^ 3 * 3 ≤ (n : ℝ) ^ 3 * (η ^ 4 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hnη (by positivity)
  have hn30 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have e7 : (n : ℝ) ^ 3 * (η ^ 4 * (n : ℝ)) = η ^ 4 * (n : ℝ) ^ 4 := by ring
  linarith [hGlow, hdegR, hc1, hc2, hfin, hn30, e7]

end ODStep_Erdos101_erdos_101_R4_H2_R5_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R5.H1 := ODStep_Erdos101_erdos_101_R4_H2_R5_H1.leaf

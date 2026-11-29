import OMAReductions.R_Erdos101_erdos_101_R1_H2_R7

-- Step Erdos101.erdos_101.R1.H2.R7.H1: hypothesis H1 (extraction of a linear-size minimum-degree subset)
-- Credit: @dogaozden; the deletion/min-degree argument is generalized from @NonEstSpes / @DPS0340 (PR #42371)

namespace ODLeaf_Erdos101_erdos_101_R1_H2_R7_H1

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-! ## Proof of `H1` -/

private lemma lines_subset_image (k : ℕ) (S : Finset ℝ²) :
    linesWithPointsFor k (S : Set ℝ²) ⊆
      ↑((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])) := by
  intro L hL
  rcases hL.1 with ⟨p, hp, q, hq, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

private lemma line_eq_of_two {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma card_P {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

private lemma four_line_restrict {S S' : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hP : S.filter (fun p => p ∈ L) ⊆ S')
    (hS'S : S' ⊆ S) : L ∈ linesWithPointsFor 4 (S' : Set ℝ²) := by
  obtain ⟨⟨p, hp, q, hq, hpq, hLpq⟩, h4⟩ := hL
  have hpL : p ∈ L := hLpq ▸ left_mem_affineSpan_pair ℝ p q
  have hqL : q ∈ L := hLpq ▸ right_mem_affineSpan_pair ℝ p q
  refine ⟨⟨p, ?_, q, ?_, hpq, hLpq⟩, ?_⟩
  · exact Finset.mem_coe.mpr (hP (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hp, hpL⟩))
  · exact Finset.mem_coe.mpr (hP (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hq, hqL⟩))
  · have hset : ((L : Set ℝ²) ∩ (S' : Set ℝ²)) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x
      constructor
      · rintro ⟨hxL, hxS'⟩
        exact ⟨hxL, Finset.mem_coe.mpr (hS'S (Finset.mem_coe.mp hxS'))⟩
      · rintro ⟨hxL, hxS⟩
        exact ⟨hxL, Finset.mem_coe.mpr (hP (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxS, hxL⟩))⟩
    rw [hset]
    exact h4

private lemma pair_bound {S S' : Finset ℝ²} {A' : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hP : ∀ L ∈ A', S.filter (fun p => p ∈ L) ⊆ S') :
    12 * A'.card ≤ S'.card * S'.card - S'.card := by
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF12 : ∀ L ∈ A', (F L).card = 12 := fun L hL => by
    dsimp only [F]
    rw [Finset.offDiag_card _, card_P (hA L hL)]
  have hdisj : (A' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L1 hL1 L2 hL2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    exact hne (line_eq_of_two (hA L1 (Finset.mem_coe.mp hL1))
      (hA L2 (Finset.mem_coe.mp hL2)) hpq_ne
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
  have hsub : A'.biUnion F ⊆ S'.offDiag := by
    intro pq hpq
    obtain ⟨L, hL, hm⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hm
    exact Finset.mem_offDiag.mpr ⟨hP L hL hp, hP L hL hq, hne⟩
  have hbi : (A'.biUnion F).card = 12 * A'.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF12, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    12 * A'.card = (A'.biUnion F).card := hbi.symm
    _ ≤ S'.offDiag.card := Finset.card_le_card hsub
    _ = S'.card * S'.card - S'.card := Finset.offDiag_card S'

-- Minimum-cardinality core extraction, generalized from @NonEstSpes's `min_degree_core`
-- (proof of Erdos101.erdos_101.R6.H1, itself adapted from @DPS0340's PR #42371).
private lemma min_degree_core {ι : Type*} {U : Finset ℝ²} {A : Finset ι}
    (P : ι → Finset ℝ²)
    (hPU : ∀ L ∈ A, P L ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) (hAcard : δ * (U.card : ℝ) ^ 2 ≤ A.card) :
    ∃ S' ⊆ U, ∃ A' ⊆ A,
      (δ / 2) * (U.card : ℝ) ^ 2 ≤ A'.card ∧
      (∀ L ∈ A', P L ⊆ S') ∧
      (∀ p ∈ S', (δ / 2) * (U.card : ℝ) ≤ (A'.filter (fun L => p ∈ P L)).card) := by
  let η : ℝ := δ / 2
  have hη : 0 < η := by dsimp [η]; positivity
  let Aind (X : Finset ℝ²) : Finset ι :=
    A.filter (fun L => P L ⊆ X)
  let valid (X : Finset ℝ²) : Prop :=
    η * (U.card : ℝ) ^ 2 ≤ (Aind X).card - η * (U.card : ℝ) * (X.card : ℝ)
  have hAindU : Aind U = A := by
    ext L
    simp only [Aind, Finset.mem_filter, and_iff_left_iff_imp]
    exact hPU L
  have hvalidU : valid U := by
    dsimp [valid, η]
    rw [hAindU]
    nlinarith
  let C := U.powerset.filter valid
  have hCne : C.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self U, hvalidU⟩⟩
  obtain ⟨S', hS'C, hS'min⟩ := Finset.exists_min_image C Finset.card hCne
  obtain ⟨hS'pow, hS'valid⟩ := Finset.mem_filter.mp hS'C
  have hS'sub : S' ⊆ U := Finset.mem_powerset.mp hS'pow
  refine ⟨S', hS'sub, Aind S', Finset.filter_subset _ A, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ η * (U.card : ℝ) * (S'.card : ℝ) := by positivity
    dsimp [valid, η] at hS'valid hnn ⊢
    linarith
  · intro L hL
    exact (Finset.mem_filter.mp hL).2
  · intro p hpS'
    by_contra hlt
    push_neg at hlt
    let X := S'.erase p
    have hXsub : X ⊆ U := (Finset.erase_subset p S').trans hS'sub
    have hXcard_nat : X.card + 1 = S'.card := by
      have hpos : 0 < S'.card := Finset.card_pos.mpr ⟨p, hpS'⟩
      rw [Finset.card_erase_of_mem hpS']
      omega
    have hXcard_real : (X.card : ℝ) + 1 = (S'.card : ℝ) := by exact_mod_cast hXcard_nat
    have hsubA : Aind S' ⊆ Aind X ∪ (Aind S').filter (fun L => p ∈ P L) := by
      intro L hL
      by_cases hpP : p ∈ P L
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hpP⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1, ?_⟩)
        intro q hq
        have hqS' : q ∈ S' := (Finset.mem_filter.mp hL).2 hq
        have hqp : q ≠ p := fun heq => hpP (heq ▸ hq)
        exact Finset.mem_erase.mpr ⟨hqp, hqS'⟩
    have hcard_le : (Aind S').card ≤ (Aind X).card + ((Aind S').filter (fun L => p ∈ P L)).card :=
      (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
    have hcard_real : ((Aind S').card : ℝ) ≤
        ((Aind X).card : ℝ) + (((Aind S').filter (fun L => p ∈ P L)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hvalidX : valid X := by
      dsimp [valid, η] at hS'valid ⊢
      nlinarith
    have hXC : X ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXsub, hvalidX⟩
    have hle : S'.card ≤ X.card := hS'min X hXC
    omega

theorem od_h1_holds : OMA.R_Erdos101_erdos_101_R1_H2_R7.H1 := by
  intro δ hδ
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro S _ hdense
  set A := ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²)) with hAdef
  have hAmem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L hL => (Finset.mem_filter.mp hL).2
  have hAset : (A : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (S : Set ℝ²) := by
    ext L
    constructor
    · intro h
      exact hAmem L (Finset.mem_coe.mp h)
    · intro h
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (lines_subset_image 4 S h), h⟩)
  have hAcard : δ * (S.card : ℝ) ^ 2 ≤ A.card := by
    rw [← Set.ncard_coe_finset A, hAset]
    exact hdense
  obtain ⟨S', hS'S, A', hA'A, hA'card, hcover, hdeg⟩ :=
    min_degree_core (fun L => S.filter (fun p => p ∈ L))
      (fun L _ => Finset.filter_subset _ _) hδ hAcard
  have hle : (S'.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hS'S
  refine ⟨S', hS'S, ?_, ?_⟩
  · have h12 : 12 * A'.card ≤ S'.card * S'.card - S'.card :=
      pair_bound (fun L hL => hAmem L (hA'A hL)) hcover
    have h12n : 12 * A'.card ≤ S'.card * S.card := by
      calc 12 * A'.card ≤ S'.card * S'.card - S'.card := h12
        _ ≤ S'.card * S'.card := Nat.sub_le _ _
        _ ≤ S'.card * S.card := Nat.mul_le_mul_left _ (Finset.card_le_card hS'S)
    have h12r : (12 : ℝ) * A'.card ≤ (S'.card : ℝ) * S.card := by exact_mod_cast h12n
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]; simp
    · have hn : (0 : ℝ) < S.card := by exact_mod_cast hpos
      have h6 : 6 * δ * (S.card : ℝ) * S.card ≤ (S'.card : ℝ) * S.card := by nlinarith
      have h7 : 6 * δ * (S.card : ℝ) ≤ S'.card := le_of_mul_le_mul_right h6 hn
      nlinarith
  · intro p hp
    have hfin : {L | L ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧ p ∈ L}.Finite :=
      (Finset.finite_toSet _).subset (fun L hL => lines_subset_image 4 S' hL.1)
    have hsub : ((A'.filter (fun L => p ∈ S.filter (fun x => x ∈ L)) : Finset _) :
        Set (AffineSubspace ℝ ℝ²)) ⊆ {L | L ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧ p ∈ L} := by
      intro L hL
      have hL' := Finset.mem_filter.mp (Finset.mem_coe.mp hL)
      exact ⟨four_line_restrict (hAmem L (hA'A hL'.1)) (hcover L hL'.1) hS'S,
        (Finset.mem_filter.mp hL'.2).2⟩
    have h1 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at h1
    have h1r : ((A'.filter (fun L => p ∈ S.filter (fun x => x ∈ L))).card : ℝ) ≤
        ({L | L ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧ p ∈ L} : Set (AffineSubspace ℝ ℝ²)).ncard := by
      exact_mod_cast h1
    have h2 := hdeg p hp
    have h3 : δ / 2 * (S'.card : ℝ) ≤ δ / 2 * S.card :=
      mul_le_mul_of_nonneg_left hle (half_pos hδ).le
    linarith

end ODLeaf_Erdos101_erdos_101_R1_H2_R7_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R7.H1 := ODLeaf_Erdos101_erdos_101_R1_H2_R7_H1.od_h1_holds

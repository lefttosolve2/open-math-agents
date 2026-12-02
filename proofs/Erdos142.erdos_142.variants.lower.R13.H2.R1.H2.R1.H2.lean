import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R13.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R13.H2.R1.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1_H2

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

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1.H2
  intro C M
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1:ℝ) < 2)
  have hK : (0:ℝ) < ((M + 6 : ℕ) : ℝ) ^ C := by positivity
  have h2 := h1.eventually (gt_mem_nhds (show (0:ℝ) < 1 / ((M + 6 : ℕ) : ℝ) ^ C by positivity))
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp h2
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (L0 + 1), fun j hj => ?_⟩
  have hL : L0 + 1 ≤ Nat.log 2 j := by
    first
      | exact Nat.le_log_of_pow_le (by norm_num) hj
      | exact (Nat.pow_le_iff_le_log (by norm_num) (by have := Nat.one_le_two_pow (n := L0 + 1); omega)).mp hj
  have hj0 : j ≠ 0 := by
    have := Nat.one_le_two_pow (n := L0 + 1)
    omega
  have hpow : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 hj0
  have hlt : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  refine ⟨M + 3 * Nat.log 2 j + 3, by omega, ?_, ?_⟩
  · have h3 : j ^ 3 < (2 ^ (Nat.log 2 j + 1)) ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
    have h4 : (2 ^ (Nat.log 2 j + 1)) ^ 3 = 2 ^ (3 * Nat.log 2 j + 3) := by
      rw [← pow_mul]
      ring_nf
    have h5 : 2 ^ (3 * Nat.log 2 j + 3) ≤ 2 ^ (M + 3 * Nat.log 2 j + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hLpos : 1 ≤ Nat.log 2 j := by omega
    have hb : M + 3 * Nat.log 2 j + 3 ≤ (M + 6) * Nat.log 2 j := by nlinarith
    have h6 := hL0 (Nat.log 2 j) (by omega)
    have h6' : ((Nat.log 2 j : ℕ) : ℝ) ^ C < 1 / ((M + 6 : ℕ) : ℝ) ^ C * (2:ℝ) ^ (Nat.log 2 j) :=
      (div_lt_iff₀ (by positivity)).mp h6
    have h7a := mul_lt_mul_of_pos_left h6' hK
    have e : ((M + 6 : ℕ) : ℝ) ^ C * (1 / ((M + 6 : ℕ) : ℝ) ^ C * (2:ℝ) ^ (Nat.log 2 j)) =
        (2:ℝ) ^ (Nat.log 2 j) := by field_simp
    have h8 : ((M + 3 * Nat.log 2 j + 3 : ℕ) : ℝ) ^ C ≤
        ((M + 6 : ℕ) : ℝ) ^ C * ((Nat.log 2 j : ℕ) : ℝ) ^ C := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast hb
    have h9r : ((M + 3 * Nat.log 2 j + 3 : ℕ) : ℝ) ^ C < (2:ℝ) ^ (Nat.log 2 j) := by linarith
    have h9 : (M + 3 * Nat.log 2 j + 3) ^ C < 2 ^ (Nat.log 2 j) := by exact_mod_cast h9r
    omega

end ODStep_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1.H2 := ODStep_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1_H2.leaf

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1_H2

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

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H2
  intro q a hq hq3 hoc
  have hpq := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hoc, mul_one] at hpq
  obtain ⟨k, hk⟩ : ∃ k, 1 + q = 2 ^ k := ⟨_, hpq.symm⟩
  have hk3 : 3 ≤ k := by
    by_contra h
    push_neg at h
    interval_cases k <;> norm_num at hk <;> omega
  have hkodd : k % 2 = 1 := by
    by_contra h
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    have h4 : (2:ℕ) ^ k % 3 = 1 := by
      rw [hj, pow_mul, Nat.pow_mod] <;> norm_num
    have h3 : 3 ∣ q := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3
    omega
  have h8 : 2 ^ k % 8 = 0 := by
    have : 2 ^ k = 8 * 2 ^ (k - 3) := by
      rw [show (8:ℕ) = 2 ^ 3 by norm_num, ← pow_add]
      congr 1
      omega
    omega
  have h3m : 2 ^ k % 3 = 2 := by
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    rw [hj, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] <;> norm_num
  have h24 : q % 24 = 7 := by omega
  refine ⟨by omega, h24, ?_⟩
  intro hdvd
  have h1q : 1 < q := by omega
  have hred : 2 ^ a % q = 2 ^ (a % k) % q := by
    conv_lhs => rw [← Nat.div_add_mod a k, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod (2 ^ k), ← hk, Nat.add_mod_right, Nat.mod_eq_of_lt h1q, one_pow,
      Nat.mod_eq_of_lt h1q, one_mul, Nat.mod_mod]
  have hlt : 2 ^ (a % k) + 1 < q := by
    have hm : a % k < k := Nat.mod_lt _ (by omega)
    have h5 : 2 ^ (a % k) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h4 : 4 ≤ 2 ^ (k - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hd2 : q ∣ 2 ^ (a % k) + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    rw [Nat.add_mod, ← hred, ← Nat.add_mod]
    exact hdvd
  have := Nat.le_of_dvd (by positivity) hd2
  omega

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1.H2 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H1_R1_H2.leaf

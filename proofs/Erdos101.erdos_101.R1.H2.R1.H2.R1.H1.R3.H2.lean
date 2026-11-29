import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H2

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

/-! Opus-D (@dogaozden): axis-parallel lines. `od_vline0` follows the `vertical_line_eq` argument
of the merged proof `Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R1.H1`. -/

private lemma od_vline0 (p q : ℝ²) (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 0 = p 0} := by
  have h1 : q 1 - p 1 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact (sub_eq_zero.mp h).symm
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 0 = p 0
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h0]
  · intro hu0
    refine ⟨(u 1 - p 1) / (q 1 - p 1), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h0' : q 0 = p 0 := h0.symm
      change (u 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0 = u 0
      rw [h0', sub_self, mul_zero, zero_add]; exact hu0.symm
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = u 1
      rw [div_mul_cancel₀ _ h1]; ring

private lemma od_vline1 (p q : ℝ²) (hpq : p ≠ q) (h0 : p 1 = q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 1 = p 1} := by
  have h1 : q 0 - p 0 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp h).symm
    · exact h0
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 1 = p 1
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h0]
  · intro hu0
    refine ⟨(u 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = u 0
      rw [div_mul_cancel₀ _ h1]; ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have h0' : q 1 = p 1 := h0.symm
      change (u 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = u 1
      rw [h0', sub_self, mul_zero, zero_add]; exact hu0.symm

private lemma od_axis_count (f : ℝ² → ℝ)
    (hv : ∀ p q : ℝ², p ≠ q → f p = f q → (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | f u = f p})
    (S : Finset ℝ²) (T₁ : Finset (S × S × S))
    (hinj : (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hT : ∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (T₁.filter (fun e => f (e.1 : ℝ²) = f (e.2.1 : ℝ²))).card ≤ S.card := by
  have hne : ∀ e ∈ T₁, ((e.1 : S) : ℝ²) ≠ ((e.2.1 : S) : ℝ²) :=
    fun e he h => (hT e he).1 (Subtype.ext h)
  have hdisj : ((T₁.filter (fun e => f (e.1 : ℝ²) = f (e.2.1 : ℝ²)) : Finset (S × S × S)) :
      Set (S × S × S)).PairwiseDisjoint
      (fun e => S.filter (fun p => p ∈ line[ℝ, ((e.1 : S) : ℝ²), ((e.2.1 : S) : ℝ²)])) := by
    intro e he e' he' hee
    have m := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    have m' := Finset.mem_filter.mp (Finset.mem_coe.mp he')
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    apply hee
    apply hinj m.1 m'.1
    apply SetLike.coe_injective
    have hz1 : z ∈ (line[ℝ, ((e.1 : S) : ℝ²), ((e.2.1 : S) : ℝ²)] : Set ℝ²) :=
      (Finset.mem_filter.mp hz).2
    have hz2 : z ∈ (line[ℝ, ((e'.1 : S) : ℝ²), ((e'.2.1 : S) : ℝ²)] : Set ℝ²) :=
      (Finset.mem_filter.mp hz').2
    rw [hv _ _ (hne e m.1) m.2] at hz1
    rw [hv _ _ (hne e' m'.1) m'.2] at hz2
    show (line[ℝ, ((e.1 : S) : ℝ²), ((e.2.1 : S) : ℝ²)] : Set ℝ²) =
      (line[ℝ, ((e'.1 : S) : ℝ²), ((e'.2.1 : S) : ℝ²)] : Set ℝ²)
    rw [hv _ _ (hne e m.1) m.2, hv _ _ (hne e' m'.1) m'.2]
    simp only [Set.mem_setOf_eq] at hz1 hz2
    rw [← hz1, ← hz2]
  have hsub : (T₁.filter (fun e => f (e.1 : ℝ²) = f (e.2.1 : ℝ²))).biUnion
      (fun e => S.filter (fun p => p ∈ line[ℝ, ((e.1 : S) : ℝ²), ((e.2.1 : S) : ℝ²)])) ⊆ S := by
    intro z hz
    obtain ⟨e, _, hm⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp hm).1
  have hcard := Finset.card_biUnion hdisj
  rw [Finset.sum_congr rfl (fun e he => od_card_P (hT e (Finset.mem_filter.mp he).1).2),
    Finset.sum_const, smul_eq_mul] at hcard
  have := Finset.card_le_card hsub
  omega

private lemma od_line_eq4 {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  rcases hL.1 with ⟨x, _, y, _, _, rfl⟩
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma od_level3 (f : ℝ² → ℝ)
    (hv : ∀ p q : ℝ², p ≠ q → f p = f q → (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | f u = f p})
    (S W : Finset ℝ²) (hWS : W ⊆ S) (q : ℝ²) (hqS : q ∈ S)
    (hW : ∀ p ∈ W, p ≠ q ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (W.filter (fun p => f p = f q)).card ≤ 3 := by
  rcases (W.filter (fun p => f p = f q)).eq_empty_or_nonempty with h | ⟨p0, hp0⟩
  · rw [h]; simp
  · obtain ⟨hp0W, hp01⟩ := Finset.mem_filter.mp hp0
    obtain ⟨hp0q, hL0⟩ := hW p0 hp0W
    have hsub : W.filter (fun p => f p = f q) ⊆
        (S.filter (fun x => x ∈ line[ℝ, q, p0])).erase q := by
      intro p hp
      obtain ⟨hpW, hp1⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_erase.mpr ⟨(hW p hpW).1, Finset.mem_filter.mpr ⟨hWS hpW, ?_⟩⟩
      show p ∈ (line[ℝ, q, p0] : Set ℝ²)
      rw [hv q p0 (Ne.symm hp0q) hp01.symm]
      exact hp1
    have hqm : q ∈ S.filter (fun x => x ∈ line[ℝ, q, p0]) :=
      Finset.mem_filter.mpr ⟨hqS, left_mem_affineSpan_pair ℝ q p0⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = 3 := by rw [Finset.card_erase_of_mem hqm, od_card_P hL0]

private lemma od_focal9 (f : ℝ² → ℝ)
    (hv : ∀ p q : ℝ², p ≠ q → f p = f q → (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | f u = f p})
    (S W : Finset ℝ²) (hWS : W ⊆ S) (q1 q2 q3 : ℝ²) (hq1 : q1 ∈ S) (hq2 : q2 ∈ S) (hq3 : q3 ∈ S)
    (hW : ∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
        line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (W.filter (fun p => f p = f q1 ∨ f p = f q2 ∨ f p = f q3)).card ≤ 9 := by
  have hne : ∀ p ∈ W, p ≠ q1 ∧ p ≠ q2 ∧ p ≠ q3 := by
    intro p hp
    obtain ⟨h12, h23, h31, -, -, -⟩ := hW p hp
    refine ⟨fun h => h12 (by rw [h]; exact left_mem_affineSpan_pair ℝ q1 q2),
      fun h => h23 (by rw [h]; exact left_mem_affineSpan_pair ℝ q2 q3),
      fun h => h31 (by rw [h]; exact left_mem_affineSpan_pair ℝ q3 q1)⟩
  have hsub : W.filter (fun p => f p = f q1 ∨ f p = f q2 ∨ f p = f q3) ⊆
      W.filter (fun p => f p = f q1) ∪ W.filter (fun p => f p = f q2) ∪
        W.filter (fun p => f p = f q3) := by
    intro p hp
    obtain ⟨hpW, h | h | h⟩ := Finset.mem_filter.mp hp
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpW, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpW, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpW, h⟩)
  have c1 := od_level3 f hv S W hWS q1 hq1 (fun p hp => ⟨(hne p hp).1, (hW p hp).2.2.2.1⟩)
  have c2 := od_level3 f hv S W hWS q2 hq2 (fun p hp => ⟨(hne p hp).2.1, (hW p hp).2.2.2.2.1⟩)
  have c3 := od_level3 f hv S W hWS q3 hq3 (fun p hp => ⟨(hne p hp).2.2, (hW p hp).2.2.2.2.2⟩)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 9 := by omega

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H2
  intro S T hinj hT
  have hkey : ∀ t ∈ T.filter (fun t => ((t.1 : S) : ℝ²) 1 = ((t.2.1 : S) : ℝ²) 1 ∨
      ((t.1 : S) : ℝ²) 1 = ((t.2.2 : S) : ℝ²) 1 ∨ ((t.2.1 : S) : ℝ²) 1 = ((t.2.2 : S) : ℝ²) 1),
      (line[ℝ, ((t.1 : S) : ℝ²), ((t.2.1 : S) : ℝ²)] : Set ℝ²) =
        {u : ℝ² | u 1 = ((t.1 : S) : ℝ²) 1} := by
    intro t ht
    obtain ⟨htT, hor⟩ := Finset.mem_filter.mp ht
    obtain ⟨hab0, hac0, hbc0, hcol⟩ := hT t htT
    have hab : ((t.1 : S) : ℝ²) ≠ ((t.2.1 : S) : ℝ²) := fun h => hab0 (by rw [h])
    have hac : ((t.1 : S) : ℝ²) ≠ ((t.2.2 : S) : ℝ²) := fun h => hac0 (by rw [h])
    have hbc : ((t.2.1 : S) : ℝ²) ≠ ((t.2.2 : S) : ℝ²) := fun h => hbc0 (by rw [h])
    have ha : ((t.1 : S) : ℝ²) ∈ ({((t.1 : S) : ℝ²), ((t.2.1 : S) : ℝ²), ((t.2.2 : S) : ℝ²)} :
      Set ℝ²) := by simp
    have hb : ((t.2.1 : S) : ℝ²) ∈ ({((t.1 : S) : ℝ²), ((t.2.1 : S) : ℝ²), ((t.2.2 : S) : ℝ²)} :
      Set ℝ²) := by simp
    have hc : ((t.2.2 : S) : ℝ²) ∈ ({((t.1 : S) : ℝ²), ((t.2.1 : S) : ℝ²), ((t.2.2 : S) : ℝ²)} :
      Set ℝ²) := by simp
    have h1 : ((t.1 : S) : ℝ²) 1 = ((t.2.1 : S) : ℝ²) 1 := by
      rcases hor with h | h | h
      · exact h
      · have hbm : ((t.2.1 : S) : ℝ²) ∈ (line[ℝ, ((t.1 : S) : ℝ²), ((t.2.2 : S) : ℝ²)] : Set ℝ²) :=
          hcol.mem_affineSpan_of_mem_of_ne ha hc hb hac
        rw [od_vline1 _ _ hac h] at hbm
        simp only [Set.mem_setOf_eq] at hbm
        exact hbm.symm
      · have ham : ((t.1 : S) : ℝ²) ∈ (line[ℝ, ((t.2.1 : S) : ℝ²), ((t.2.2 : S) : ℝ²)] : Set ℝ²) :=
          hcol.mem_affineSpan_of_mem_of_ne hb hc ha hbc
        rw [od_vline1 _ _ hbc h] at ham
        simp only [Set.mem_setOf_eq] at ham
        exact ham
    exact od_vline1 _ _ hab h1
  calc _ ≤ (Finset.univ : Finset S).card := by
        apply Finset.card_le_card_of_injOn (fun t => t.1)
        · intro t _
          exact Finset.mem_coe.mpr (Finset.mem_univ _)
        · intro t ht t' ht' h
          have m := Finset.mem_coe.mp ht
          have m' := Finset.mem_coe.mp ht'
          apply hinj (Finset.mem_filter.mp m).1 (Finset.mem_filter.mp m').1
          apply SetLike.coe_injective
          show (line[ℝ, ((t.1 : S) : ℝ²), ((t.2.1 : S) : ℝ²)] : Set ℝ²) =
            (line[ℝ, ((t'.1 : S) : ℝ²), ((t'.2.1 : S) : ℝ²)] : Set ℝ²)
          rw [hkey t m, hkey t' m']
          simp only at h
          rw [h]
    _ = S.card := by rw [Finset.card_univ, Fintype.card_coe]

end ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H2 := ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H2.leaf

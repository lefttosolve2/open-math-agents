import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H2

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

/-! Opus-D (@dogaozden): three-point sets meeting an axis-parallel four-point line. -/

private lemma od_dline (p q : ℝ²) (hpq : p ≠ q) (h0 : p 0 - p 1 = q 0 - q 1) :
    (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | u 0 - u 1 = p 0 - p 1} := by
  have hd1 : q 1 - p 1 = q 0 - p 0 := by linarith
  have h1 : q 0 - p 0 ≠ 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i
    · exact (sub_eq_zero.mp h).symm
    · have h' : q 1 - p 1 = 0 := by rw [hd1, h]
      exact (sub_eq_zero.mp h').symm
  ext u
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    change (AffineMap.lineMap p q t) 0 - (AffineMap.lineMap p q t) 1 = p 0 - p 1
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-t) * hd1
  · intro hu0
    have hu : u 0 - u 1 = p 0 - p 1 := hu0
    refine ⟨(u 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = u 0
      rw [div_mul_cancel₀ _ h1]; ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change (u 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = u 1
      rw [hd1, div_mul_cancel₀ _ h1]; linarith

private lemma od_axis_triples (f : ℝ² → ℝ)
    (hv : ∀ p q : ℝ², p ≠ q → f p = f q → (line[ℝ, p, q] : Set ℝ²) = {u : ℝ² | f u = f p})
    (T : Finset ℝ²) :
    ((T.powersetCard 3).filter (fun s : Finset ℝ² => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = f y ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 * T.card ^ 2 := by
  have hY : ∀ x ∈ T, (T.filter (fun y => y ≠ x ∧ f x = f y ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 3 := by
    intro x hxT
    rcases (T.filter (fun y => y ≠ x ∧ f x = f y ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).eq_empty_or_nonempty with h | ⟨y0, hy0⟩
    · rw [h]; simp
    · obtain ⟨_, hy0x, hf0, hL0⟩ := Finset.mem_filter.mp hy0
      have hsub : T.filter (fun y => y ≠ x ∧ f x = f y ∧
          line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ⊆
          (T.filter (fun p => p ∈ line[ℝ, x, y0])).erase x := by
        intro y hy
        obtain ⟨hyT, hyx, hfy, _⟩ := Finset.mem_filter.mp hy
        refine Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨hyT, ?_⟩⟩
        have e0 := hv x y0 (Ne.symm hy0x) hf0
        show y ∈ (line[ℝ, x, y0] : Set ℝ²)
        rw [e0]
        exact hfy.symm
      have hxm : x ∈ T.filter (fun p => p ∈ line[ℝ, x, y0]) :=
        Finset.mem_filter.mpr ⟨hxT, left_mem_affineSpan_pair ℝ x y0⟩
      calc _ ≤ ((T.filter (fun p => p ∈ line[ℝ, x, y0])).erase x).card := Finset.card_le_card hsub
        _ = 3 := by rw [Finset.card_erase_of_mem hxm, od_card_P hL0]
  have hcover : (T.powersetCard 3).filter (fun s : Finset ℝ² => ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
      f x = f y ∧ line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ⊆
      T.biUnion (fun x => (T.filter (fun y => y ≠ x ∧ f x = f y ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).biUnion
        (fun y => T.image (fun w => ({x, y, w} : Finset ℝ²)))) := by
    intro s hs
    obtain ⟨hsP, x, hx, y, hy, hxy, hf, hL⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsT, hs3⟩ := Finset.mem_powersetCard.mp hsP
    have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
    have hc : ((s.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hs3]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
    have hwm : w ∈ s := by
      have h' : w ∈ (s.erase x).erase y := by rw [hw]; exact Finset.mem_singleton_self w
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h')
    have hseq : s = {x, y, w} := by
      rw [← hw, Finset.insert_erase hy', Finset.insert_erase hx]
    rw [hseq]
    refine Finset.mem_biUnion.mpr ⟨x, hsT hx, Finset.mem_biUnion.mpr ⟨y, ?_,
      Finset.mem_image.mpr ⟨w, hsT hwm, rfl⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨hsT hy, Ne.symm hxy, hf, hL⟩
  calc _ ≤ _ := Finset.card_le_card hcover
    _ ≤ ∑ x ∈ T, ((T.filter (fun y => y ≠ x ∧ f x = f y ∧
          line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).biUnion
          (fun y => T.image (fun w => ({x, y, w} : Finset ℝ²)))).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ T, 3 * T.card := by
        apply Finset.sum_le_sum
        intro x hx
        calc _ ≤ ∑ y ∈ T.filter (fun y => y ≠ x ∧ f x = f y ∧
                line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)),
                (T.image (fun w => ({x, y, w} : Finset ℝ²))).card := Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ T.filter (fun y => y ≠ x ∧ f x = f y ∧
                line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²)), T.card :=
              Finset.sum_le_sum (fun y _ => Finset.card_image_le)
          _ = (T.filter (fun y => y ≠ x ∧ f x = f y ∧
                line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card * T.card := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 3 * T.card := Nat.mul_le_mul_right _ (hY x hx)
    _ = 3 * T.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
    _ ≤ 4 * T.card ^ 2 := Nat.mul_le_mul_right _ (by norm_num)

theorem leaf : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1.H2
  exact fun T => od_axis_triples (fun u => u 0 - u 1) od_dline T

end ODStep_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1.H2 := ODStep_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H2.leaf

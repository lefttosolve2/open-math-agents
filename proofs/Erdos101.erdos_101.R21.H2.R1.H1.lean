import OMAReductions.R_Erdos101_erdos_101_R21_H2_R1

-- Step Erdos101.erdos_101.R21.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R21.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R21_H2_R1_H1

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

/-! Opus-D (@dogaozden): projective two-center chart helpers. -/

private lemma od_cap4 {S A : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (hA : A ⊆ S)
    (hcol : Collinear ℝ (A : Set ℝ²)) : A.card ≤ 4 := by
  by_contra h
  push_neg at h
  obtain ⟨B, hBA, hB⟩ : ∃ B ⊆ A, B.card = 5 := by
    first
      | exact Finset.exists_subset_card_eq (by omega)
      | exact Finset.exists_smaller_set A 5 (by omega)
  exact hS (B : Set ℝ²) (Finset.coe_subset.mpr (hBA.trans hA)) B.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hB) (hcol.subset (Finset.coe_subset.mpr hBA))

private lemma od_zero_collinear (α β γ : ℝ) (h : α ≠ 0 ∨ β ≠ 0) (A : Set ℝ²)
    (hA : ∀ w ∈ A, α * w 0 + β * w 1 + γ = 0) : Collinear ℝ A := by
  rcases Set.eq_empty_or_nonempty A with hE | ⟨p₀, hp₀⟩
  · rw [hE]
    first
      | exact collinear_empty ℝ ℝ²
      | exact collinear_empty ℝ _
  have hpos : 0 < α ^ 2 + β ^ 2 := by
    rcases h with h | h
    · have := lt_of_le_of_ne (sq_nonneg α) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg β]
    · have := lt_of_le_of_ne (sq_nonneg β) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg α]
  have hD : α ^ 2 + β ^ 2 ≠ 0 := ne_of_gt hpos
  rw [collinear_iff_of_mem hp₀]
  refine ⟨(-β) • EuclideanSpace.single 0 1 + α • EuclideanSpace.single 1 1, fun p hp => ?_⟩
  have key : α * (p 0 - p₀ 0) + β * (p 1 - p₀ 1) = 0 := by
    linear_combination hA p hp - hA p₀ hp₀
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (α * (p 1 - p₀ 1) - β * (p 0 - p₀ 0)) / (α ^ 2 + β ^ 2) :=
    ⟨_, rfl⟩
  have e0 : r * (-β) = p 0 - p₀ 0 := by
    rw [hr, div_mul_eq_mul_div, div_eq_iff hD]
    linear_combination (-α) * key
  have e1 : r * α = p 1 - p₀ 1 := by
    rw [hr, div_mul_eq_mul_div, div_eq_iff hD]
    linear_combination (-β) * key
  refine ⟨r, ?_⟩
  ext i
  fin_cases i
  · simp [EuclideanSpace.single_apply]
    linarith [e0]
  · simp [EuclideanSpace.single_apply]
    linarith [e1]

private lemma od_pt_ext {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · first | exact h0 | simpa using h0
  · first | exact h1 | simpa using h1

private lemma od_line_coord {p q w : ℝ²} (hw : w ∈ line[ℝ, p, q]) :
    ∃ r : ℝ, w 0 = p 0 + r * (q 0 - p 0) ∧ w 1 = p 1 + r * (q 1 - p 1) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r • (q -ᵥ p) = w -ᵥ p := by
    first
      | exact (vadd_left_mem_affineSpan_pair).mp (by rw [vsub_vadd]; exact hw)
      | (rw [← vsub_vadd w p, vadd_left_mem_affineSpan_pair] at hw; exact hw)
      | (rw [AffineSubspace.mem_affineSpan_pair] at hw
         obtain ⟨r, rfl⟩ := hw
         exact ⟨r, by simp [AffineMap.lineMap_apply]⟩)
  refine ⟨r, ?_, ?_⟩
  · have h0 := congrArg (fun z : ℝ² => z 0) hr
    first
      | (simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0; linarith)
      | (simp at h0; linarith)
  · have h1 := congrArg (fun z : ℝ² => z 1) hr
    first
      | (simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h1; linarith)
      | (simp at h1; linarith)

private lemma od_divmul (a c r : ℝ) (hc : c ≠ 0) : a / c * (r * c) = r * a := by
  rw [div_mul_eq_mul_div, div_eq_iff hc]
  ring

theorem leaf : OMA.R_Erdos101_erdos_101_R21_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R21_H2_R1.H1
  intro S T u v hS huS hvS huv hTS hT
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℝ, d0 = v 0 - u 0 := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d1 : ℝ, d1 = v 1 - u 1 := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = d0 ^ 2 + d1 ^ 2 := ⟨_, rfl⟩
  have hd : d0 ≠ 0 ∨ d1 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact huv (od_pt_ext (by linarith [hcon.1]) (by linarith [hcon.2]))
  have hDpos : 0 < D := by
    rw [hDdef]
    rcases hd with h | h
    · have := lt_of_le_of_ne (sq_nonneg d0) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg d1]
    · have := lt_of_le_of_ne (sq_nonneg d1) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg d0]
  have hD0 : D ≠ 0 := ne_of_gt hDpos
  obtain ⟨A, hA⟩ : ∃ A : ℝ² → ℝ, ∀ w, A w = d0 * (w 0 - u 0) + d1 * (w 1 - u 1) :=
    ⟨_, fun w => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ² → ℝ, ∀ w, C w = d0 * (w 1 - u 1) - d1 * (w 0 - u 0) :=
    ⟨_, fun w => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ² → ℝ × ℝ, ∀ w, f w = (A w / C w, (A w - D) / C w) :=
    ⟨_, fun w => rfl⟩
  have hCu : C u = 0 := by rw [hC]; ring
  -- injectivity of the chart off the line uv
  have hinj : ∀ w w', C w ≠ 0 → C w' ≠ 0 → f w = f w' → w = w' := by
    intro w w' hw hw' hww
    rw [hf, hf, Prod.mk.injEq] at hww
    obtain ⟨h1, h2⟩ := hww
    rw [div_eq_div_iff hw hw'] at h1 h2
    have h3 : D * (C w - C w') = 0 := by linear_combination h2 - h1
    have hCC : C w = C w' := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hD0
      · linarith
    have hAA : A w = A w' := by
      rw [← hCC] at h1
      exact mul_right_cancel₀ hw h1
    rw [hA, hA] at hAA
    rw [hC, hC] at hCC
    apply od_pt_ext
    · have h5 : D * (w 0 - w' 0) = 0 := by
        linear_combination d0 * hAA - d1 * hCC + (w 0 - w' 0) * hDdef
      rcases mul_eq_zero.mp h5 with h | h
      · exact absurd h hD0
      · linarith
    · have h5 : D * (w 1 - w' 1) = 0 := by
        linear_combination d1 * hAA + d0 * hCC + (w 1 - w' 1) * hDdef
      rcases mul_eq_zero.mp h5 with h | h
      · exact absurd h hD0
      · linarith
  have hx : ∀ w, C w ≠ 0 → ∀ a : ℝ, (f w).1 = a ↔ A w = a * C w := by
    intro w hw a
    rw [hf]
    exact div_eq_iff hw
  have hy : ∀ w, C w ≠ 0 → ∀ b : ℝ, (f w).2 = b ↔ A w - D = b * C w := by
    intro w hw b
    rw [hf]
    exact div_eq_iff hw
  have hl : ∀ w, C w ≠ 0 → ∀ m k : ℝ,
      (f w).2 = m * (f w).1 + k ↔ A w - D = m * A w + k * C w := by
    intro w hw m k
    have e : (m * (A w / C w) + k) * C w = m * A w + k * C w := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hw]
    rw [hf]
    show (A w - D) / C w = m * (A w / C w) + k ↔ _
    rw [div_eq_iff hw, e]
  obtain ⟨S', hS'⟩ : ∃ S' : Finset ℝ², S' = S.filter (fun w => C w ≠ 0) := ⟨_, rfl⟩
  have hmS' : ∀ w, w ∈ S' ↔ w ∈ S ∧ C w ≠ 0 := by
    intro w
    rw [hS', Finset.mem_filter]
  obtain ⟨S0, hS0⟩ : ∃ S0 : Finset ℝ², S0 = S.filter (fun w => C w = 0) := ⟨_, rfl⟩
  have hmS0 : ∀ w, w ∈ S0 ↔ w ∈ S ∧ C w = 0 := by
    intro w
    rw [hS0, Finset.mem_filter]
  have hS0card : S0.card ≤ 4 := by
    apply od_cap4 hS
    · intro w hw
      exact ((hmS0 w).mp hw).1
    · apply od_zero_collinear (-d1) d0 (d1 * u 0 - d0 * u 1)
      · rcases hd with h | h
        · right; exact h
        · left; exact neg_ne_zero.mpr h
      · intro w hw
        have hCw := ((hmS0 w).mp (Finset.mem_coe.mp hw)).2
        rw [hC] at hCw
        linear_combination hCw
  have hinjS' : Set.InjOn f (S' : Set ℝ²) := by
    intro w hw w' hw' h
    exact hinj w w' ((hmS' w).mp (Finset.mem_coe.mp hw)).2
      ((hmS' w').mp (Finset.mem_coe.mp hw')).2 h
  have hPcard : (S'.image f).card = S'.card := Finset.card_image_of_injOn hinjS'
  have hScov : S.card ≤ S'.card + 4 := by
    have hsub : S ⊆ S0 ∪ S' := by
      intro w hw
      by_cases h : C w = 0
      · exact Finset.mem_union_left _ ((hmS0 w).mpr ⟨hw, h⟩)
      · exact Finset.mem_union_right _ ((hmS' w).mpr ⟨hw, h⟩)
    have := Finset.card_le_card hsub
    have := Finset.card_union_le S0 S'
    omega
  -- caps
  have hvc : ∀ a : ℝ, (S'.filter (fun w => (f w).1 = a)).card ≤ 3 := by
    intro a
    have huX : u ∉ S'.filter (fun w => (f w).1 = a) := by
      intro h
      exact ((hmS' u).mp (Finset.mem_filter.mp h).1).2 hCu
    have h4 : (insert u (S'.filter (fun w => (f w).1 = a))).card ≤ 4 := by
      apply od_cap4 hS
      · intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with hw | hw
        · rw [hw]; exact huS
        · exact ((hmS' w).mp (Finset.mem_filter.mp hw).1).1
      · apply od_zero_collinear (d0 + a * d1) (d1 - a * d0)
          (-(d0 * u 0 + d1 * u 1) + a * (d0 * u 1 - d1 * u 0))
        · by_contra hcon
          push_neg at hcon
          have h0 : D * (1 + a ^ 2) = 0 := by
            linear_combination (d0 + a * d1) * hcon.1 + (d1 - a * d0) * hcon.2 +
              (1 + a ^ 2) * hDdef
          have : 0 < D * (1 + a ^ 2) := mul_pos hDpos (by positivity)
          linarith
        · intro w hw
          rw [Finset.coe_insert, Set.mem_insert_iff] at hw
          rcases hw with hw | hw
          · rw [hw]; ring
          · obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
            have heq := (hx w ((hmS' w).mp hw1).2 a).mp hw2
            rw [hA, hC] at heq
            linear_combination heq
    have hc : (insert u (S'.filter (fun w => (f w).1 = a))).card =
        (S'.filter (fun w => (f w).1 = a)).card + 1 := by
      first
        | exact Finset.card_insert_of_not_mem huX
        | exact Finset.card_insert_of_notMem huX
    omega
  have hhc : ∀ b : ℝ, (S'.filter (fun w => (f w).2 = b)).card ≤ 3 := by
    intro b
    have hvX : v ∉ S'.filter (fun w => (f w).2 = b) := by
      intro h
      have hCv : C v = 0 := by rw [hC, ← hd0, ← hd1]; ring
      exact ((hmS' v).mp (Finset.mem_filter.mp h).1).2 hCv
    have h4 : (insert v (S'.filter (fun w => (f w).2 = b))).card ≤ 4 := by
      apply od_cap4 hS
      · intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with hw | hw
        · rw [hw]; exact hvS
        · exact ((hmS' w).mp (Finset.mem_filter.mp hw).1).1
      · apply od_zero_collinear (d0 + b * d1) (d1 - b * d0)
          (-(d0 * u 0 + d1 * u 1) + b * (d0 * u 1 - d1 * u 0) - D)
        · by_contra hcon
          push_neg at hcon
          have h0 : D * (1 + b ^ 2) = 0 := by
            linear_combination (d0 + b * d1) * hcon.1 + (d1 - b * d0) * hcon.2 +
              (1 + b ^ 2) * hDdef
          have : 0 < D * (1 + b ^ 2) := mul_pos hDpos (by positivity)
          linarith
        · intro w hw
          rw [Finset.coe_insert, Set.mem_insert_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            linear_combination (-(d0 + b * d1)) * hd0 + (-(d1 - b * d0)) * hd1 - hDdef
          · obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
            have heq := (hy w ((hmS' w).mp hw1).2 b).mp hw2
            rw [hA, hC] at heq
            linear_combination heq
    have hc : (insert v (S'.filter (fun w => (f w).2 = b))).card =
        (S'.filter (fun w => (f w).2 = b)).card + 1 := by
      first
        | exact Finset.card_insert_of_not_mem hvX
        | exact Finset.card_insert_of_notMem hvX
    omega
  have hgc : ∀ m k : ℝ, (S'.filter (fun w => (f w).2 = m * (f w).1 + k)).card ≤ 4 := by
    intro m k
    by_cases hmk : (1 - m) * d0 + k * d1 = 0 ∧ (1 - m) * d1 - k * d0 = 0
    · have h0 : D * ((1 - m) ^ 2 + k ^ 2) = 0 := by
        linear_combination ((1 - m) * d0 + k * d1) * hmk.1 + ((1 - m) * d1 - k * d0) * hmk.2 +
          ((1 - m) ^ 2 + k ^ 2) * hDdef
      have hQ : (1 - m) ^ 2 + k ^ 2 = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hD0
        · exact h
      have hm2 : (1 - m) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - m), sq_nonneg k]
      have hk2 : k ^ 2 = 0 := by nlinarith [sq_nonneg (1 - m), sq_nonneg k]
      have hm : 1 - m = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hm2
      have hk : k = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hk2
      by_contra hcon
      push_neg at hcon
      obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (show 0 < (S'.filter (fun w => (f w).2 = m * (f w).1 + k)).card by omega)
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
      have heq := (hl w ((hmS' w).mp hw1).2 m k).mp hw2
      have hm1 : m = 1 := by linarith
      rw [hm1, hk] at heq
      apply hD0
      linarith
    · have hαβ : (1 - m) * d0 + k * d1 ≠ 0 ∨ (1 - m) * d1 - k * d0 ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hmk hcon
      apply od_cap4 hS
      · intro w hw
        exact ((hmS' w).mp (Finset.mem_filter.mp hw).1).1
      · apply od_zero_collinear ((1 - m) * d0 + k * d1) ((1 - m) * d1 - k * d0)
          (-(1 - m) * (d0 * u 0 + d1 * u 1) + k * (d0 * u 1 - d1 * u 0) - D) hαβ
        intro w hw
        obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
        have heq := (hl w ((hmS' w).mp hw1).2 m k).mp hw2
        rw [hA, hC] at heq
        linear_combination heq
  have hPl : ∀ l : ℝ × ℝ,
      ((S'.image f).filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4 := by
    intro l
    have hsub : (S'.image f).filter (fun p => p.2 = l.1 * p.1 + l.2) ⊆
        (S'.filter (fun w => (f w).2 = l.1 * (f w).1 + l.2)).image f := by
      intro q hq
      obtain ⟨hqP, hqa⟩ := Finset.mem_filter.mp hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hqP
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hqa⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (hgc l.1 l.2))
  -- the line set
  obtain ⟨L, hLdef⟩ : ∃ L : Finset (ℝ × ℝ), L =
      (((S'.image f) ×ˢ (S'.image f)).image (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
        ((pq.2.2 - pq.1.2) / (pq.2.1 - pq.1.1),
          pq.1.2 - (pq.2.2 - pq.1.2) / (pq.2.1 - pq.1.1) * pq.1.1))).filter
        (fun l => ((S'.image f).filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) :=
    ⟨_, rfl⟩
  obtain ⟨L4f, hL4f⟩ := od_lines_finset S
  have hlines : (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card := by
    rw [← hL4f, Set.ncard_coe_finset]
    have hsplit : L4f.card ≤ (L4f.filter (fun ℓ => ∃ z ∈ S0, z ∈ ℓ)).card +
        (L4f.filter (fun ℓ => ¬ ∃ z ∈ S0, z ∈ ℓ)).card := by
      calc L4f.card ≤ (L4f.filter (fun ℓ => ∃ z ∈ S0, z ∈ ℓ) ∪
            L4f.filter (fun ℓ => ¬ ∃ z ∈ S0, z ∈ ℓ)).card := by
            apply Finset.card_le_card
            intro ℓ hℓ
            by_cases h : ∃ z ∈ S0, z ∈ ℓ
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hℓ, h⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ, h⟩)
        _ ≤ _ := Finset.card_union_le _ _
    have hbad : (L4f.filter (fun ℓ => ∃ z ∈ S0, z ∈ ℓ)).card ≤ 4 * S.card := by
      have hsub : L4f.filter (fun ℓ => ∃ z ∈ S0, z ∈ ℓ) ⊆
          S0.biUnion (fun z => S.image (fun w => line[ℝ, z, w])) := by
        intro ℓ hℓ
        obtain ⟨hℓL, z, hz, hzℓ⟩ := Finset.mem_filter.mp hℓ
        have hℓ4 : ℓ ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
          rw [← hL4f]; exact Finset.mem_coe.mpr hℓL
        have hc4 := od_card_P hℓ4
        obtain ⟨w, hw, hwz⟩ := Finset.exists_mem_ne
          (by omega : 1 < (S.filter (fun p => p ∈ ℓ)).card) z
        obtain ⟨hwS, hwℓ⟩ := Finset.mem_filter.mp hw
        rcases hℓ4.1 with ⟨x1, _, y1, _, _, hℓeq⟩
        subst hℓeq
        exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨w, hwS,
          affineSpan_pair_eq_of_mem_of_mem_of_ne hzℓ hwℓ (Ne.symm hwz)⟩⟩
      calc (L4f.filter (fun ℓ => ∃ z ∈ S0, z ∈ ℓ)).card
          ≤ (S0.biUnion (fun z => S.image (fun w => line[ℝ, z, w]))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ z ∈ S0, (S.image (fun w => line[ℝ, z, w])).card := Finset.card_biUnion_le
        _ ≤ ∑ z ∈ S0, S.card := Finset.sum_le_sum (fun z _ => Finset.card_image_le)
        _ = S0.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 4 * S.card := Nat.mul_le_mul_right _ hS0card
    have hgood : (L4f.filter (fun ℓ => ¬ ∃ z ∈ S0, z ∈ ℓ)).card ≤ L.card := by
      -- every good line: its points avoid line uv
      have hoff : ∀ ℓ ∈ L4f.filter (fun ℓ => ¬ ∃ z ∈ S0, z ∈ ℓ), ∀ w ∈ S, w ∈ ℓ → C w ≠ 0 := by
        intro ℓ hℓ w hwS hwℓ hCw
        exact (Finset.mem_filter.mp hℓ).2 ⟨w, (hmS0 w).mpr ⟨hwS, hCw⟩, hwℓ⟩
      have hex : ∀ ℓ ∈ L4f.filter (fun ℓ => ¬ ∃ z ∈ S0, z ∈ ℓ), ∃ l ∈ L,
          ∀ w ∈ S, w ∈ ℓ → (f w).2 = l.1 * (f w).1 + l.2 := by
        intro ℓ hℓ
        have hℓL := (Finset.mem_filter.mp hℓ).1
        have hℓ4 : ℓ ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
          rw [← hL4f]; exact Finset.mem_coe.mpr hℓL
        have hc4 := od_card_P hℓ4
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => p ∈ ℓ)).card)
        obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne
          (by omega : 1 < (S.filter (fun p => p ∈ ℓ)).card) p
        obtain ⟨hpS, hpℓ⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqS, hqℓ⟩ := Finset.mem_filter.mp hq
        have hCp := hoff ℓ hℓ p hpS hpℓ
        have hCq := hoff ℓ hℓ q hqS hqℓ
        have hℓpq : line[ℝ, p, q] = ℓ := by
          rcases hℓ4.1 with ⟨x1, _, y1, _, _, hℓeq⟩
          subst hℓeq
          exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpℓ hqℓ (Ne.symm hqp)
        have hne' : (f q).1 - (f p).1 ≠ 0 := by
          intro h0
          have hfa : (f q).1 = (f p).1 := by linarith
          have hAp := (hx p hCp ((f p).1)).mp rfl
          have hAq := (hx q hCq ((f p).1)).mp hfa
          rw [hA, hC] at hAp hAq
          have hcol : Collinear ℝ ({p, q, u} : Set ℝ²) := by
            apply od_zero_collinear (d0 + (f p).1 * d1) (d1 - (f p).1 * d0)
              (-(d0 * u 0 + d1 * u 1) + (f p).1 * (d0 * u 1 - d1 * u 0))
            · by_contra hcon
              push_neg at hcon
              have h0 : D * (1 + (f p).1 ^ 2) = 0 := by
                linear_combination (d0 + (f p).1 * d1) * hcon.1 +
                  (d1 - (f p).1 * d0) * hcon.2 + (1 + (f p).1 ^ 2) * hDdef
              have : 0 < D * (1 + (f p).1 ^ 2) := mul_pos hDpos (by positivity)
              linarith
            · intro w hw
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with hw | hw | hw
              · rw [hw]; linear_combination hAp
              · rw [hw]; linear_combination hAq
              · rw [hw]; ring
          have huℓ : u ∈ ℓ := by
            rw [← hℓpq]
            exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (Ne.symm hqp)
          exact (Finset.mem_filter.mp hℓ).2 ⟨u, (hmS0 u).mpr ⟨huS, hCu⟩, huℓ⟩
        obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = ((f q).2 - (f p).2) / ((f q).1 - (f p).1) := ⟨_, rfl⟩
        obtain ⟨k, hkdef⟩ : ∃ k : ℝ, k = (f p).2 - m * (f p).1 := ⟨_, rfl⟩
        have hmq : m * ((f q).1 - (f p).1) = (f q).2 - (f p).2 := by
          rw [hmdef, div_mul_eq_mul_div, div_eq_iff hne']
        have hGp := (hl p hCp m k).mp (by rw [hkdef]; ring)
        have hGq := (hl q hCq m k).mp (by rw [hkdef]; linarith)
        rw [hA, hC] at hGp hGq
        have hon : ∀ w ∈ S, w ∈ ℓ → (f w).2 = m * (f w).1 + k := by
          intro w hwS hwℓ
          have hCw := hoff ℓ hℓ w hwS hwℓ
          rw [hl w hCw m k]
          rw [← hℓpq] at hwℓ
          obtain ⟨r, hw0, hw1⟩ := od_line_coord hwℓ
          rw [hA, hC, hw0, hw1]
          linear_combination (1 - r) * hGp + r * hGq
        refine ⟨(m, k), ?_, hon⟩
        rw [hLdef]
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(f p, f q), Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨p, (hmS' p).mpr ⟨hpS, hCp⟩, rfl⟩,
            Finset.mem_image.mpr ⟨q, (hmS' q).mpr ⟨hqS, hCq⟩, rfl⟩⟩, ?_⟩, ?_⟩
        · rw [hmdef, hkdef, hmdef]
        · apply le_antisymm (hPl (m, k))
          have hsub : (S.filter (fun p => p ∈ ℓ)).image f ⊆
              (S'.image f).filter (fun p => p.2 = (m, k).1 * p.1 + (m, k).2) := by
            intro z hz
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
            obtain ⟨hwS, hwℓ⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨w, (hmS' w).mpr ⟨hwS, hoff ℓ hℓ w hwS hwℓ⟩, rfl⟩, hon w hwS hwℓ⟩
          have hic : ((S.filter (fun p => p ∈ ℓ)).image f).card = 4 := by
            rw [Finset.card_image_of_injOn, hc4]
            intro w hw w' hw' h
            obtain ⟨hwS, hwℓ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
            obtain ⟨hwS', hwℓ'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw')
            exact hinj w w' (hoff ℓ hℓ w hwS hwℓ) (hoff ℓ hℓ w' hwS' hwℓ') h
          rw [← hic]
          exact Finset.card_le_card hsub
      choose! g hgL hgon using hex
      apply Finset.card_le_card_of_injOn g
      · intro ℓ hℓ
        exact hgL ℓ hℓ
      · intro ℓ1 h1 ℓ2 h2 h12
        have h1' : ℓ1 ∈ L4f.filter (fun ℓ => ¬ ∃ z ∈ S0, z ∈ ℓ) := h1
        have h2' : ℓ2 ∈ L4f.filter (fun ℓ => ¬ ∃ z ∈ S0, z ∈ ℓ) := h2
        have hL1 : ℓ1 ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
          rw [← hL4f]; exact Finset.mem_coe.mpr (Finset.mem_filter.mp h1').1
        have hL2 : ℓ2 ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
          rw [← hL4f]; exact Finset.mem_coe.mpr (Finset.mem_filter.mp h2').1
        -- images of the points of a good line fill the four P-points of its chart line
        have hfill : ∀ ℓ ∈ L4f.filter (fun ℓ => ¬ ∃ z ∈ S0, z ∈ ℓ),
            ℓ ∈ linesWithPointsFor 4 (S : Set ℝ²) →
            (S.filter (fun p => p ∈ ℓ)).image f =
              (S'.image f).filter (fun p => p.2 = (g ℓ).1 * p.1 + (g ℓ).2) := by
          intro ℓ hℓ hℓ4
          have hc4 := od_card_P hℓ4
          have hsub : (S.filter (fun p => p ∈ ℓ)).image f ⊆
              (S'.image f).filter (fun p => p.2 = (g ℓ).1 * p.1 + (g ℓ).2) := by
            intro z hz
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
            obtain ⟨hwS, hwℓ⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
              ⟨w, (hmS' w).mpr ⟨hwS, hoff ℓ hℓ w hwS hwℓ⟩, rfl⟩, hgon ℓ hℓ w hwS hwℓ⟩
          have hic : ((S.filter (fun p => p ∈ ℓ)).image f).card = 4 := by
            rw [Finset.card_image_of_injOn, hc4]
            intro w hw w' hw' h
            obtain ⟨hwS, hwℓ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
            obtain ⟨hwS', hwℓ'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw')
            exact hinj w w' (hoff ℓ hℓ w hwS hwℓ) (hoff ℓ hℓ w' hwS' hwℓ') h
          have hgl0 := hgL ℓ hℓ
          rw [hLdef] at hgl0
          have hgl := (Finset.mem_filter.mp hgl0).2
          apply Finset.eq_of_subset_of_card_le hsub
          rw [hic]
          exact le_of_eq hgl
        have e1 := hfill ℓ1 h1' hL1
        have e2 := hfill ℓ2 h2' hL2
        rw [h12, ← e2] at e1
        have hc4 := od_card_P hL1
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun p => p ∈ ℓ1)).card)
        obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne
          (by omega : 1 < (S.filter (fun p => p ∈ ℓ1)).card) p
        have htrans : ∀ w ∈ S.filter (fun p => p ∈ ℓ1), w ∈ ℓ2 := by
          intro w hw
          have hfw : f w ∈ (S.filter (fun p => p ∈ ℓ2)).image f := by
            rw [← e1]; exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
          obtain ⟨w', hw', hww'⟩ := Finset.mem_image.mp hfw
          obtain ⟨hwS, hwℓ⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwS', hwℓ'⟩ := Finset.mem_filter.mp hw'
          have := hinj w' w (hoff ℓ2 h2' w' hwS' hwℓ') (hoff ℓ1 h1' w hwS hwℓ) hww'
          rw [← this]
          exact hwℓ'
        exact od_line_eq_of_two hL1 hL2 (Ne.symm hqp) (Finset.mem_filter.mp hp).2
          (Finset.mem_filter.mp hq).2 (htrans p hp) (htrans q hq)
    omega
  refine ⟨S'.image f, (T.filter (fun w => C w ≠ 0)).image f, L, ?_, ?_, ?_, ?_, hlines,
    ?_, ?_, hPl, ?_, ?_⟩
  · rw [hPcard, hS']
    exact Finset.card_filter_le _ _
  · rw [hPcard]
    exact hScov
  · apply Finset.image_subset_image
    intro w hw
    obtain ⟨hwT, hCw⟩ := Finset.mem_filter.mp hw
    exact (hmS' w).mpr ⟨hTS hwT, hCw⟩
  · have hTc : ((T.filter (fun w => C w ≠ 0)).image f).card =
        (T.filter (fun w => C w ≠ 0)).card := by
      apply Finset.card_image_of_injOn
      intro w hw w' hw' h
      exact hinj w w' (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
        (Finset.mem_filter.mp (Finset.mem_coe.mp hw')).2 h
    rw [hTc]
    have hsub : T ⊆ S0 ∪ T.filter (fun w => C w ≠ 0) := by
      intro w hw
      by_cases h : C w = 0
      · exact Finset.mem_union_left _ ((hmS0 w).mpr ⟨hTS hw, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h⟩)
    have := Finset.card_le_card hsub
    have := Finset.card_union_le S0 (T.filter (fun w => C w ≠ 0))
    omega
  · intro a
    have hsub : (S'.image f).filter (fun p => p.1 = a) ⊆
        (S'.filter (fun w => (f w).1 = a)).image f := by
      intro q hq
      obtain ⟨hqP, hqa⟩ := Finset.mem_filter.mp hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hqP
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hqa⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (hvc a))
  · intro b
    have hsub : (S'.image f).filter (fun p => p.2 = b) ⊆
        (S'.filter (fun w => (f w).2 = b)).image f := by
      intro q hq
      obtain ⟨hqP, hqa⟩ := Finset.mem_filter.mp hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hqP
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hqa⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (hhc b))
  · intro l hl'
    rw [hLdef] at hl'
    exact (Finset.mem_filter.mp hl').2
  · intro p hp
    obtain ⟨x, hxm, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hxT, hCx⟩ := Finset.mem_filter.mp hxm
    obtain ⟨hxu, hxv, hux4, hvx4, -⟩ := hT x hxT
    constructor
    · apply le_antisymm
      · have hsub : (S'.image f).filter (fun q => q.1 = (f x).1) ⊆
            (S'.filter (fun w => (f w).1 = (f x).1)).image f := by
          intro q hq
          obtain ⟨hqP, hqa⟩ := Finset.mem_filter.mp hq
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hqP
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hqa⟩, rfl⟩
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (hvc _))
      · have hc4 := od_card_P hux4
        have huin : u ∈ S.filter (fun p => p ∈ line[ℝ, u, x]) :=
          Finset.mem_filter.mpr ⟨huS, left_mem_affineSpan_pair ℝ u x⟩
        have hY : ((S.filter (fun p => p ∈ line[ℝ, u, x])).erase u).card = 3 := by
          rw [Finset.card_erase_of_mem huin, hc4]
        have hYp : ∀ y ∈ (S.filter (fun p => p ∈ line[ℝ, u, x])).erase u,
            y ∈ S ∧ C y ≠ 0 ∧ (f y).1 = (f x).1 := by
          intro y hyY
          obtain ⟨hyu, hyF⟩ := Finset.mem_erase.mp hyY
          obtain ⟨hyS, hyl⟩ := Finset.mem_filter.mp hyF
          obtain ⟨r, hy0, hy1⟩ := od_line_coord hyl
          have hCy : C y = r * C x := by rw [hC, hC, hy0, hy1]; ring
          have hAy : A y = r * A x := by rw [hA, hA, hy0, hy1]; ring
          have hr : r ≠ 0 := by
            rintro rfl
            apply hyu
            apply od_pt_ext
            · rw [hy0]; ring
            · rw [hy1]; ring
          have hCy0 : C y ≠ 0 := by rw [hCy]; exact mul_ne_zero hr hCx
          refine ⟨hyS, hCy0, ?_⟩
          rw [hx y hCy0, hAy, hCy, hf]
          exact (od_divmul (A x) (C x) r hCx).symm
        have hsub : ((S.filter (fun p => p ∈ line[ℝ, u, x])).erase u).image f ⊆
            (S'.image f).filter (fun q => q.1 = (f x).1) := by
          intro z hz
          obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hyS, hCy0, hfy⟩ := hYp y hyY
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, (hmS' y).mpr ⟨hyS, hCy0⟩, rfl⟩, hfy⟩
        have hic : (((S.filter (fun p => p ∈ line[ℝ, u, x])).erase u).image f).card = 3 := by
          rw [Finset.card_image_of_injOn, hY]
          intro w hw w' hw' h
          exact hinj w w' (hYp w hw).2.1 (hYp w' hw').2.1 h
        rw [← hic]
        exact Finset.card_le_card hsub
    · apply le_antisymm
      · have hsub : (S'.image f).filter (fun q => q.2 = (f x).2) ⊆
            (S'.filter (fun w => (f w).2 = (f x).2)).image f := by
          intro q hq
          obtain ⟨hqP, hqa⟩ := Finset.mem_filter.mp hq
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hqP
          exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hqa⟩, rfl⟩
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (hhc _))
      · have hc4 := od_card_P hvx4
        have hvin : v ∈ S.filter (fun p => p ∈ line[ℝ, v, x]) :=
          Finset.mem_filter.mpr ⟨hvS, left_mem_affineSpan_pair ℝ v x⟩
        have hY : ((S.filter (fun p => p ∈ line[ℝ, v, x])).erase v).card = 3 := by
          rw [Finset.card_erase_of_mem hvin, hc4]
        have hYp : ∀ y ∈ (S.filter (fun p => p ∈ line[ℝ, v, x])).erase v,
            y ∈ S ∧ C y ≠ 0 ∧ (f y).2 = (f x).2 := by
          intro y hyY
          obtain ⟨hyv, hyF⟩ := Finset.mem_erase.mp hyY
          obtain ⟨hyS, hyl⟩ := Finset.mem_filter.mp hyF
          obtain ⟨r, hy0, hy1⟩ := od_line_coord hyl
          have hCy : C y = r * C x := by
            rw [hC, hC, hy0, hy1]
            linear_combination (d1 - r * d1) * hd0 + (r * d0 - d0) * hd1
          have hAy : A y - D = r * (A x - D) := by
            rw [hA, hA, hy0, hy1]
            linear_combination (r * d0 - d0) * hd0 + (r * d1 - d1) * hd1 - (1 - r) * hDdef
          have hr : r ≠ 0 := by
            rintro rfl
            apply hyv
            apply od_pt_ext
            · rw [hy0]; ring
            · rw [hy1]; ring
          have hCy0 : C y ≠ 0 := by rw [hCy]; exact mul_ne_zero hr hCx
          refine ⟨hyS, hCy0, ?_⟩
          rw [hy y hCy0, hAy, hCy, hf]
          exact (od_divmul (A x - D) (C x) r hCx).symm
        have hsub : ((S.filter (fun p => p ∈ line[ℝ, v, x])).erase v).image f ⊆
            (S'.image f).filter (fun q => q.2 = (f x).2) := by
          intro z hz
          obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hyS, hCy0, hfy⟩ := hYp y hyY
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, (hmS' y).mpr ⟨hyS, hCy0⟩, rfl⟩, hfy⟩
        have hic : (((S.filter (fun p => p ∈ line[ℝ, v, x])).erase v).image f).card = 3 := by
          rw [Finset.card_image_of_injOn, hY]
          intro w hw w' hw' h
          exact hinj w w' (hYp w hw).2.1 (hYp w' hw').2.1 h
        rw [← hic]
        exact Finset.card_le_card hsub

end ODStep_Erdos101_erdos_101_R21_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21_H2_R1.H1 := ODStep_Erdos101_erdos_101_R21_H2_R1_H1.leaf

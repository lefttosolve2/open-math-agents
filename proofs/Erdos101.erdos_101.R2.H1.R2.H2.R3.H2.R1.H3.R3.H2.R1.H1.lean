import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3_H2_R1
open Finset
/-! Partition `A` into the three affine order types of `(P L 0, P L 1, P L 2)` by pigeonhole, then minimize `|X|` among subsets `X ⊆ B` maintaining potential `|X| - (ρ / 6) * |S| * ∑ i, |P(X, i)| ≥ (ρ / 6) * |S| ^ 2`. -/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3_H2_R1.H1 := by
  classical
  intro ρ hρ S V hVS hdisj A P hAcard hA
  have hdisj_pt : ∀ L ∈ A, ∀ i j : Fin 4, i ≠ j → P L i ≠ P L j := by
    intro L hL i j hij hEq
    exact disjoint_left.1 (hdisj i j hij) ((hA L hL).2 i).1
      (by rw [hEq]; exact ((hA L hL).2 j).1)
  have hparam_ex : ∀ L ∈ A,
      ∃ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 ∧ t ≠ 0 ∧ t ≠ 1 := by
    intro L hL
    have h01 : P L 0 ≠ P L 1 := hdisj_pt L hL 0 1 (by decide)
    have h02 : P L 0 ≠ P L 2 := hdisj_pt L hL 0 2 (by decide)
    have h12 : P L 1 ≠ P L 2 := hdisj_pt L hL 1 2 (by decide)
    have hline : line[ℝ, P L 0, P L 1] = L := by
      have hp0 := ((hA L hL).2 0).2.1
      have hp1 := ((hA L hL).2 1).2.1
      obtain ⟨⟨_, _, _, _, _, rfl⟩, _⟩ := (hA L hL).1
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp0 hp1 h01
    have hp2 : P L 2 ∈ line[ℝ, P L 0, P L 1] := by
      rw [hline]
      exact ((hA L hL).2 2).2.1
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hp2
    have hcomb : P L 2 = (1 - t) • P L 0 + t • P L 1 := by
      rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      module
    refine ⟨t, hcomb, ?_, ?_⟩
    · intro ht0
      apply h02
      symm
      rw [hcomb, ht0]
      simp
    · intro ht1
      apply h12
      symm
      rw [hcomb, ht1]
      simp
  have hparam_uniq : ∀ L ∈ A, ∀ t₁ t₂ : ℝ,
      P L 2 = (1 - t₁) • P L 0 + t₁ • P L 1 →
      P L 2 = (1 - t₂) • P L 0 + t₂ • P L 1 → t₁ = t₂ := by
    intro L hL t₁ t₂ ht₁ ht₂
    have hne : P L 1 - P L 0 ≠ 0 := sub_ne_zero.2 (hdisj_pt L hL 0 1 (by decide)).symm
    have hdiff : (t₁ - t₂) • (P L 1 - P L 0) = 0 := by
      calc (t₁ - t₂) • (P L 1 - P L 0)
          = ((1 - t₁) • P L 0 + t₁ • P L 1) - ((1 - t₂) • P L 0 + t₂ • P L 1) := by module
        _ = P L 2 - P L 2 := by rw [← ht₁, ← ht₂]
        _ = 0 := sub_self _
    exact sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_right hne)
  let B0 := A.filter (fun L => ∃ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 ∧ t < 0)
  let B1 := A.filter (fun L => ∃ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 ∧ 0 < t ∧ t < 1)
  let B2 := A.filter (fun L => ∃ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 ∧ 1 < t)
  have hcover : A ⊆ B0 ∪ (B1 ∪ B2) := by
    intro L hL
    obtain ⟨t, ht, ht0, ht1⟩ := hparam_ex L hL
    rcases lt_or_gt_of_ne ht0 with hlt0 | hgt0
    · exact mem_union_left _ (mem_filter.2 ⟨hL, t, ht, hlt0⟩)
    · rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
      · exact mem_union_right _
          (mem_union_left _ (mem_filter.2 ⟨hL, t, ht, hgt0, hlt1⟩))
      · exact mem_union_right _
          (mem_union_right _ (mem_filter.2 ⟨hL, t, ht, hgt1⟩))
  have hsum_card : A.card ≤ B0.card + B1.card + B2.card := by
    calc A.card ≤ (B0 ∪ (B1 ∪ B2)).card := card_le_card hcover
      _ ≤ B0.card + (B1 ∪ B2).card := card_union_le _ _
      _ ≤ B0.card + (B1.card + B2.card) := Nat.add_le_add_left (card_union_le _ _) _
      _ = B0.card + B1.card + B2.card := by omega
  have hsum_cardR : (A.card : ℝ) ≤ (B0.card : ℝ) + (B1.card : ℝ) + (B2.card : ℝ) :=
    mod_cast hsum_card
  have hpig : ∃ s : Fin 3, ∃ B ⊆ A, (ρ / 3) * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ) ∧
      ∀ L ∈ B, ∀ t : ℝ, P L 2 = (1 - t) • P L 0 + t • P L 1 →
        (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t) := by
    by_cases h0 : (ρ / 3) * (S.card : ℝ) ^ 2 ≤ (B0.card : ℝ)
    · refine ⟨0, B0, filter_subset _ _, h0, fun L hL t ht => ?_⟩
      obtain ⟨hLA, t', ht', hlt⟩ := mem_filter.1 hL
      rw [hparam_uniq L hLA t t' ht ht']
      exact Or.inl ⟨rfl, hlt⟩
    · by_cases h1 : (ρ / 3) * (S.card : ℝ) ^ 2 ≤ (B1.card : ℝ)
      · refine ⟨1, B1, filter_subset _ _, h1, fun L hL t ht => ?_⟩
        obtain ⟨hLA, t', ht', hgt, hlt⟩ := mem_filter.1 hL
        rw [hparam_uniq L hLA t t' ht ht']
        exact Or.inr (Or.inl ⟨rfl, hgt, hlt⟩)
      · refine ⟨2, B2, filter_subset _ _, by linarith, fun L hL t ht => ?_⟩
        obtain ⟨hLA, t', ht', hgt⟩ := mem_filter.1 hL
        rw [hparam_uniq L hLA t t' ht ht']
        exact Or.inr (Or.inr ⟨rfl, hgt⟩)
  obtain ⟨s, B, hBA, hBcard, hBord⟩ := hpig
  let imgSum : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) → ℕ :=
    fun X => ∑ i : Fin 4, (X.image (fun L => P L i)).card
  let Φ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ :=
    fun X => (X.card : ℝ) - (ρ / 6) * (S.card : ℝ) * (imgSum X : ℝ)
  have hBimg : imgSum B ≤ S.card := by
    have hpart : ∀ i : Fin 4, (B.image (fun L => P L i)).card ≤ (V i).card := by
      intro i
      refine card_le_card fun p hp => ?_
      obtain ⟨L, hLB, rfl⟩ := mem_image.1 hp
      exact ((hA L (hBA hLB)).2 i).1
    have hpw : Set.PairwiseDisjoint ((univ : Finset (Fin 4)) : Set (Fin 4)) V :=
      fun i _ j _ hij => hdisj i j hij
    have hVsum : ∑ i : Fin 4, (V i).card ≤ S.card := by
      rw [← card_biUnion hpw]
      refine card_le_card fun p hp => ?_
      obtain ⟨i, _, hi⟩ := mem_biUnion.1 hp
      exact hVS i hi
    exact (sum_le_sum fun i _ => hpart i).trans hVsum
  have hΦB : (ρ / 6) * (S.card : ℝ) ^ 2 ≤ Φ B := by
    have hBimgR : (imgSum B : ℝ) ≤ (S.card : ℝ) := mod_cast hBimg
    have hmul : (ρ / 6) * (S.card : ℝ) * (imgSum B : ℝ) ≤ (ρ / 6) * (S.card : ℝ) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hBimgR (by positivity)
    dsimp only [Φ]
    linarith
  let C : Finset (Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    B.powerset.filter (fun X => (ρ / 6) * (S.card : ℝ) ^ 2 ≤ Φ X)
  have hBC : B ∈ C := mem_filter.2 ⟨mem_powerset.2 (Finset.Subset.refl B), hΦB⟩
  obtain ⟨A₀, hA₀C, hA₀min⟩ := exists_min_image C card ⟨B, hBC⟩
  have hA₀B : A₀ ⊆ B := mem_powerset.1 (mem_filter.1 hA₀C).1
  have hΦA₀ : (ρ / 6) * (S.card : ℝ) ^ 2 ≤ Φ A₀ := (mem_filter.1 hA₀C).2
  have hA₀card : (ρ / 6) * (S.card : ℝ) ^ 2 ≤ (A₀.card : ℝ) := by
    have hnn : (0 : ℝ) ≤ (ρ / 6) * (S.card : ℝ) * (imgSum A₀ : ℝ) :=
      mul_nonneg (mul_nonneg (div_nonneg hρ.le (by norm_num)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    change (ρ / 6) * (S.card : ℝ) ^ 2 ≤ (A₀.card : ℝ) - (ρ / 6) * (S.card : ℝ) * (imgSum A₀ : ℝ) at hΦA₀
    linarith
  refine ⟨s, A₀, hA₀B.trans hBA, hA₀card, ?_, fun L hL => hBord L (hA₀B hL)⟩
  intro L hL i
  by_contra hlt
  have hdeg : ((A₀.filter (fun M => P M i = P L i)).card : ℝ) < (ρ / 6) * (S.card : ℝ) :=
    lt_of_not_ge hlt
  let X' := A₀.filter (fun M => P M i ≠ P L i)
  have hX'sub : X' ⊆ A₀ := filter_subset _ _
  have hL_not : L ∉ X' := fun h => (mem_filter.1 h).2 rfl
  have hX'lt : X'.card < A₀.card :=
    card_lt_card
      (Finset.ssubset_iff_subset_ne.2 ⟨hX'sub, fun hEq => hL_not (by rw [hEq]; exact hL)⟩)
  have hpart : (A₀.filter (fun M => P M i = P L i)).card + X'.card = A₀.card :=
    card_filter_add_card_filter_not (s := A₀) (fun M => P M i = P L i)
  have hpartR : ((A₀.filter (fun M => P M i = P L i)).card : ℝ) + (X'.card : ℝ) =
      (A₀.card : ℝ) :=
    mod_cast hpart
  have hstrict : (X'.image (fun M => P M i)).card < (A₀.image (fun M => P M i)).card := by
    have hsub_er : X'.image (fun M => P M i) ⊆ (A₀.image (fun M => P M i)).erase (P L i) := by
      intro y hy
      obtain ⟨M, hMX', rfl⟩ := mem_image.1 hy
      have hM := mem_filter.1 hMX'
      exact mem_erase.2 ⟨hM.2, mem_image_of_mem (fun M => P M i) hM.1⟩
    have hmem : P L i ∈ A₀.image (fun M => P M i) :=
      mem_image_of_mem (fun M => P M i) hL
    have hpos : 0 < (A₀.image (fun M => P M i)).card := card_pos.2 ⟨P L i, hmem⟩
    have hle : (X'.image (fun M => P M i)).card ≤ (A₀.image (fun M => P M i)).card - 1 := by
      rw [← card_erase_of_mem hmem]
      exact card_le_card hsub_er
    omega
  have himg_lt : imgSum X' < imgSum A₀ :=
    sum_lt_sum (fun j _ => card_le_card (image_subset_image hX'sub))
      ⟨i, mem_univ i, hstrict⟩
  have himg_drop : imgSum X' + 1 ≤ imgSum A₀ := himg_lt
  have himg_dropR : (imgSum X' : ℝ) + 1 ≤ (imgSum A₀ : ℝ) := mod_cast himg_drop
  have hmul_drop : (ρ / 6) * (S.card : ℝ) * ((imgSum X' : ℝ) + 1) ≤
      (ρ / 6) * (S.card : ℝ) * (imgSum A₀ : ℝ) :=
    mul_le_mul_of_nonneg_left himg_dropR (by positivity)
  have hΦX' : (ρ / 6) * (S.card : ℝ) ^ 2 ≤ Φ X' := by
    dsimp only [Φ] at hΦA₀ ⊢
    linarith
  have hX'C : X' ∈ C :=
    mem_filter.2 ⟨mem_powerset.2 (hX'sub.trans hA₀B), hΦX'⟩
  have hle_min : A₀.card ≤ X'.card := hA₀min X' hX'C
  omega

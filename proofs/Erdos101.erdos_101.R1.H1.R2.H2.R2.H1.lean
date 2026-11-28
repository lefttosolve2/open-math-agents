import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2

-- Problem: Erdos101.erdos_101.R1.H1.R2.H2.R2.H1
-- Credit: @mijuny

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2.H1 := by
  intro η hη
  refine ⟨Nat.ceil (2 / η) + 1, ?_⟩
  intro S W0 W1 W2 W3 hS _hW0 _hW1 _hW2 _hW3 _h01 _h02 _h03 _h12 _h13 _h23 _hnc
    hW0c _hW1c _hW2c _hW3c B _hBdense hBrb hBdeg
  constructor
  · let Bad : Finset ℝ := (S ×ˢ S).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset Bad
    refine ⟨t, fun p hp q hq hpq heq => ?_⟩
    by_cases hy : p 1 = q 1
    · apply hpq
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]
        rw [hy] at heq
        linarith
      · exact hy
    · have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
      have ht_eq : t = (q 0 - p 0) / (p 1 - q 1) := by
        rw [eq_div_iff hne]
        linarith
      apply ht
      rw [ht_eq]
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
  · let E : ℝ² → Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
      fun p => (B.filter (fun L => p ∈ L)).offDiag
    let Vpairs := (B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)
    have hsub : W0.biUnion E ⊆ Vpairs := by
      intro P hP
      obtain ⟨p, hpW0, hPE⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hPE
      obtain ⟨h1B, hp1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2B, hp2⟩ := Finset.mem_filter.mp h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1B, h2B⟩, hne, p, hpW0, hp1, hp2⟩
    have hdisj : (W0 : Set ℝ²).PairwiseDisjoint E := by
      intro p hp q hq hpq
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro P hPp hPq
      have h1p := (Finset.mem_offDiag.mp hPp).1
      have h1q := (Finset.mem_offDiag.mp hPq).1
      have hL1B : P.1 ∈ B := (Finset.mem_filter.mp h1p).1
      have hpL1 : p ∈ P.1 := (Finset.mem_filter.mp h1p).2
      have hqL1 : q ∈ P.1 := (Finset.mem_filter.mp h1q).2
      have hcard1 : (W0.filter (fun r => r ∈ P.1)).card = 1 := (hBrb P.1 hL1B).2.1
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard1
      have hpr : p = r := by
        have hmem : p ∈ W0.filter (fun x => x ∈ P.1) := Finset.mem_filter.mpr ⟨hp, hpL1⟩
        rw [hr] at hmem
        exact Finset.mem_singleton.mp hmem
      have hqr : q = r := by
        have hmem : q ∈ W0.filter (fun x => x ∈ P.1) := Finset.mem_filter.mpr ⟨hq, hqL1⟩
        rw [hr] at hmem
        exact Finset.mem_singleton.mp hmem
      exact hpq (hpr.trans hqr.symm)
    have hcard_ge : (∑ p ∈ W0, (E p).card) ≤ Vpairs.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hcard_ge_R : (∑ p ∈ W0, ((E p).card : ℝ)) ≤ (Vpairs.card : ℝ) := by
      exact_mod_cast hcard_ge
    have hS_ge : 2 / η ≤ (S.card : ℝ) := by
      have h1 : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (2 / η) ≤ S.card := le_trans (Nat.le_succ _) hS
      exact h1.trans (by exact_mod_cast h2)
    have h2_le : (2 : ℝ) ≤ η * (S.card : ℝ) := by
      have := (div_le_iff₀ hη).mp hS_ge
      linarith
    have hterm : ∀ p ∈ W0, (η ^ 2 / 2) * (S.card : ℝ) ^ 2 ≤ ((E p).card : ℝ) := by
      intro p hp
      set dp := (B.filter (fun L => p ∈ L)).card
      have hdp_ge : η * (S.card : ℝ) ≤ (dp : ℝ) := hBdeg p (by simp [hp])
      have hEcard : (E p).card = dp * dp - dp := Finset.offDiag_card (B.filter (fun L => p ∈ L))
      have hdp_le_sq : dp ≤ dp * dp := Nat.le_mul_self dp
      have hEcard_R : ((E p).card : ℝ) = (dp : ℝ) * (dp : ℝ) - (dp : ℝ) := by
        rw [hEcard, Nat.cast_sub hdp_le_sq, Nat.cast_mul]
      rw [hEcard_R]
      nlinarith
    have hsum_ge : (W0.card : ℝ) * ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) ≤
        ∑ p ∈ W0, ((E p).card : ℝ) := by
      calc (W0.card : ℝ) * ((η ^ 2 / 2) * (S.card : ℝ) ^ 2)
          = ∑ _p ∈ W0, ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) := by simp [Finset.sum_const]
        _ ≤ ∑ p ∈ W0, ((E p).card : ℝ) := Finset.sum_le_sum hterm
    have hfin : (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
        (W0.card : ℝ) * ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) := by
      have hfac_nn : 0 ≤ (η ^ 2 / 2) * (S.card : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hW0c hfac_nn
      calc (η ^ 3 / 2) * (S.card : ℝ) ^ 3
          = (η * (S.card : ℝ)) * ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) := by ring
        _ ≤ (W0.card : ℝ) * ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) := hmul
    exact hfin.trans (hsum_ge.trans hcard_ge_R)

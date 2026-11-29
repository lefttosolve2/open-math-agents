import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2
-- Credit: @Oceanswave

open EuclideanGeometry

private lemma affineSpan_pair_eq_of_mem {a b p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  apply le_antisymm
  · rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  · have hpq_dir : p -ᵥ q ∈ (line[ℝ, a, b]).direction := AffineSubspace.vsub_mem_direction hp hq
    rw [direction_affineSpan, vectorSpan_pair ℝ a b, Submodule.mem_span_singleton] at hpq_dir
    obtain ⟨c, hc⟩ := hpq_dir
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc
      exact hpq (vsub_eq_zero_iff_eq.mp hc.symm)
    have hdir_le : (line[ℝ, a, b]).direction ≤ (line[ℝ, p, q]).direction := by
      rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair ℝ a b, vectorSpan_pair ℝ p q,
        Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      refine ⟨c⁻¹, ?_⟩
      rw [← hc, inv_smul_smul₀ hc0]
    intro x hx
    have hxp : x -ᵥ p ∈ (line[ℝ, p, q]).direction :=
      hdir_le (AffineSubspace.vsub_mem_direction hx hp)
    have hpmem : p ∈ line[ℝ, p, q] := left_mem_affineSpan_pair ℝ p q
    have hv := AffineSubspace.vadd_mem_of_mem_direction hxp hpmem
    rwa [vsub_vadd] at hv

private lemma card_offDiag_filter {α : Type*} [DecidableEq α] (T : Finset α) :
    ((T ×ˢ T).filter (fun v => v.1 ≠ v.2)).card = T.card * T.card - T.card := by
  have hdiag : ((T ×ˢ T).filter (fun v => v.1 = v.2)).card = T.card := by
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := (Finset.mem_filter.mp hv₁).2
      have h2 := (Finset.mem_filter.mp hv₂).2
      exact Prod.ext heq (h1.symm.trans (heq.trans h2))
    · intro x hx
      exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := T ×ˢ T) (p := fun v => v.1 = v.2)
  rw [Finset.card_product, hdiag] at hsum
  exact Nat.eq_sub_of_add_eq' hsum

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2.H1 := by
  classical
  intro S A hA
  let SL : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun p => p ∈ L)
  let PL : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (SL L ×ˢ SL L).filter (fun v => v.1 ≠ v.2)
  have hSL_card : ∀ L ∈ A, (SL L).card = 4 := by
    intro L hL
    have h4 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := (hA L hL).2
    have hset : ((SL L : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p
      simp [SL, Set.mem_inter_iff, and_comm]
    rw [← Set.ncard_coe_finset, hset, h4]
  have hPL_card : ∀ L ∈ A, (PL L).card = 12 := by
    intro L hL
    dsimp only [PL]
    rw [card_offDiag_filter, hSL_card L hL]
  have hdisj : Set.PairwiseDisjoint (A : Set (AffineSubspace ℝ ℝ²)) PL := by
    intro L₁ hL₁ L₂ hL₂ hne
    show Disjoint (PL L₁) (PL L₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨hv1p, hvne⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨hv2p, _⟩ := Finset.mem_filter.mp hv₂
    have hp1 : v.1 ∈ L₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hv1p).1).2
    have hq1 : v.2 ∈ L₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hv1p).2).2
    have hp2 : v.1 ∈ L₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hv2p).1).2
    have hq2 : v.2 ∈ L₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hv2p).2).2
    obtain ⟨a₁, _, b₁, _, _, rfl⟩ := (hA L₁ hL₁).1
    obtain ⟨a₂, _, b₂, _, _, rfl⟩ := (hA L₂ hL₂).1
    have he1 := affineSpan_pair_eq_of_mem hvne hp1 hq1
    have he2 := affineSpan_pair_eq_of_mem hvne hp2 hq2
    exact hne (he1.symm.trans he2)
  have hsub : A.biUnion PL ⊆ (S ×ˢ S).filter (fun v => v.1 ≠ v.2) := by
    intro v hv
    obtain ⟨L, _, hvL⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hvp, hvne⟩ := Finset.mem_filter.mp hvL
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hvp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩, hvne⟩
  calc 12 * A.card
      = ∑ _L ∈ A, 12 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ L ∈ A, (PL L).card := Finset.sum_congr rfl fun L hL => (hPL_card L hL).symm
    _ = (A.biUnion PL).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((S ×ˢ S).filter (fun v => v.1 ≠ v.2)).card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := card_offDiag_filter S

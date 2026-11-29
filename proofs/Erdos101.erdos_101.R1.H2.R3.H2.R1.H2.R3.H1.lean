import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R3
-- Credit: @rossallandahl
-- H1 := ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),   (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →   (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card

open EuclideanGeometry

-- Each counted line passes through some b in B and, having four points of T, through a point t of T
-- other than b. The line is the one through b and t, so the lines inject into B x T.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R3.H1 := by
  classical
  intro T B L4 hL4
  have key : ∀ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ L4 ∧ ∃ b ∈ B, b ∈ L) → F.card ≤ B.card * T.card := by
    intro F hF
    have hex : ∀ L ∈ F, ∃ bt : ℝ² × ℝ², bt ∈ B ×ˢ T ∧ bt.1 ≠ bt.2 ∧ bt.1 ∈ L ∧ bt.2 ∈ L := by
      intro L hL
      obtain ⟨hLL, b, hb, hbL⟩ := hF L hL
      have h4 := (hL4 L hLL).2
      have hc : (T.filter (fun x => x ∈ L)).card = 4 := by
        rw [← h4, ← Set.ncard_coe_finset]
        congr 1
        ext x
        simp [and_comm]
      obtain ⟨t, ht, hne⟩ :=
        Finset.exists_mem_ne (by omega : 1 < (T.filter (fun x => x ∈ L)).card) b
      obtain ⟨htT, htL⟩ := Finset.mem_filter.mp ht
      exact ⟨(b, t), Finset.mem_product.mpr ⟨hb, htT⟩, fun h => hne h.symm, hbL, htL⟩
    choose! g hg using hex
    have e1 : ∀ L ∈ F, affineSpan ℝ {(g L).1, (g L).2} = L := by
      intro L hL
      have h := hg L hL
      obtain ⟨⟨a, -, c, -, -, hac⟩, -⟩ := hL4 L (hF L hL).1
      subst hac
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne h.2.2.1 h.2.2.2 h.2.1
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn g (fun L hL => (hg L hL).1)
    intro L hL L' hL' hgg
    calc L = affineSpan ℝ {(g L).1, (g L).2} := (e1 L (Finset.mem_coe.mp hL)).symm
      _ = affineSpan ℝ {(g L').1, (g L').2} := by rw [hgg]
      _ = L' := e1 L' (Finset.mem_coe.mp hL')
  exact key _ (fun L hL => Finset.mem_filter.mp hL)

import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3

/-! At most |B| * |T| four-point lines of T meet a point set B. -/

open EuclideanGeometry
open scoped Classical

private lemma affineSpan_pair_eq_of_mem {p q a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ line[ℝ, p, q]) (hb : b ∈ line[ℝ, p, q]) (hab : a ≠ b) :
    line[ℝ, a, b] = line[ℝ, p, q] := by
  have hle1 : line[ℝ, a, b] ≤ line[ℝ, p, q] := affineSpan_le.mpr (Set.pair_subset ha hb)
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb
  have hst : t - s ≠ 0 := by
    intro h0
    have hteq : t = s := sub_eq_zero.mp h0
    rw [hteq, hs] at ht
    exact hab ht
  have hp_mem : p ∈ line[ℝ, a, b] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨-s / (t - s), ?_⟩
    rw [← hs, ← ht]
    simp only [AffineMap.lineMap_apply_module]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hst]
    ring
  have hq_mem : q ∈ line[ℝ, a, b] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(1 - s) / (t - s), ?_⟩
    rw [← hs, ← ht]
    simp only [AffineMap.lineMap_apply_module]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hst]
    ring
  have hle2 : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_le.mpr (Set.pair_subset hp_mem hq_mem)
  exact le_antisymm hle1 hle2

private lemma card_filter_eq_four_of_mem_lines4 {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hnc : ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard = 4 := hL.2
  have hset : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp [and_comm]
  rw [← hnc, ← hset, Set.ncard_coe_finset]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R3.H1 := by
  intro T B L4 hL4
  set F := L4.filter (fun L => ∃ b ∈ B, b ∈ L)
  have hex : ∀ L ∈ F, ∃ bt : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      bt ∈ B ×ˢ T ∧ bt.1 ∈ L ∧ bt.2 ∈ L ∧ bt.1 ≠ bt.2 := by
    intro L hL
    obtain ⟨hLL4, b, hbB, hbL⟩ := Finset.mem_filter.mp hL
    have h4 := card_filter_eq_four_of_mem_lines4 (hL4 L hLL4)
    have hne : ((T.filter (fun t => t ∈ L)).erase b).Nonempty := by
      rw [← Finset.card_pos]
      have hle := Finset.pred_card_le_card_erase (s := T.filter (fun t => t ∈ L)) (a := b)
      omega
    obtain ⟨t, ht⟩ := hne
    obtain ⟨htb, htF⟩ := Finset.mem_erase.mp ht
    obtain ⟨htT, htL⟩ := Finset.mem_filter.mp htF
    exact ⟨(b, t), Finset.mem_product.mpr ⟨hbB, htT⟩, hbL, htL, htb.symm⟩
  choose f hf_mem hfb hft hfne using hex
  have hcard : F.card ≤ (B ×ˢ T).card := by
    refine Finset.card_le_card_of_injOn (fun L => if h : L ∈ F then f L h else (0, 0)) ?_ ?_
    · intro L hL
      have hLF : L ∈ F := Finset.mem_coe.mp hL
      dsimp only
      rw [dif_pos hLF]
      exact Finset.mem_coe.mpr (hf_mem L hLF)
    · intro L₁ hL₁ L₂ hL₂ heq
      have hL₁F : L₁ ∈ F := Finset.mem_coe.mp hL₁
      have hL₂F : L₂ ∈ F := Finset.mem_coe.mp hL₂
      dsimp only at heq
      rw [dif_pos hL₁F, dif_pos hL₂F] at heq
      obtain ⟨p₁, _, q₁, _, _, hEq₁⟩ := (hL4 L₁ (Finset.mem_filter.mp hL₁F).1).1
      obtain ⟨p₂, _, q₂, _, _, hEq₂⟩ := (hL4 L₂ (Finset.mem_filter.mp hL₂F).1).1
      have h1 : line[ℝ, (f L₁ hL₁F).1, (f L₁ hL₁F).2] = L₁ :=
        (affineSpan_pair_eq_of_mem (hEq₁ ▸ hfb L₁ hL₁F) (hEq₁ ▸ hft L₁ hL₁F) (hfne L₁ hL₁F)).trans hEq₁
      have h2 : line[ℝ, (f L₂ hL₂F).1, (f L₂ hL₂F).2] = L₂ :=
        (affineSpan_pair_eq_of_mem (hEq₂ ▸ hfb L₂ hL₂F) (hEq₂ ▸ hft L₂ hL₂F) (hfne L₂ hL₂F)).trans hEq₂
      rw [← h1, ← h2, heq]
  simpa [Finset.card_product] using hcard

import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4

/-!
# Bipartite anchor-line grid extraction via random 2-coloring

For every four-point line `L` of `U`, the eight witness subspaces in `LB` (two
distinct members of `LB` through each of the four points of `U ∩ L`) are pairwise
distinct: any member of `LB` containing two distinct points of `U ∩ L` must contain
`L` itself, contradicting the two-point cap `|U ∩ M| ≤ 2`. Consequently, under all
`2^|LB|` two-colorings of `LB`, at least `1/16` of colorings separate both witness
subspaces at all four points of `L` simultaneously. Averaging over all two-colorings
yields disjoint `M0, M1 ⊆ LB` whose intersection grid `W` retains at least `1/16`
of the four-point lines of `U`.
-/

open EuclideanGeometry
open scoped Classical

namespace Erdos101R3H2R3H1Proof

private lemma four_lines_finite (U : Finset ℝ²) :
    (linesWithPointsFor 4 (U : Set ℝ²)).Finite := by
  apply (U.finite_toSet.image2 (fun p q => line[ℝ, p, q]) U.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (U.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((U.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ U := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma line_mem_four_of_subset {U W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hWU : W ⊆ U) (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hkeep : U.filter (fun p => p ∈ L) ⊆ W) :
    L ∈ linesWithPointsFor 4 (W : Set ℝ²) := by
  have hfilt : W.filter (fun p => p ∈ L) = U.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hpW, hpL⟩ => ⟨hWU hpW, hpL⟩, fun h => ⟨hkeep (Finset.mem_filter.mpr h), h.2⟩⟩
  have hcard4 : (W.filter (fun p => p ∈ L)).card = 4 := by rw [hfilt]; exact four_points hL
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (W.filter (fun p => p ∈ L)).card)
  have hpW := Finset.mem_filter.mp hp
  have hqW := Finset.mem_filter.mp hq
  refine ⟨⟨p, hpW.1, q, hqW.1, hpq, line_through hL hpW.2 hqW.2 hpq⟩, ?_⟩
  have he : (L : Set ℝ²) ∩ (W : Set ℝ²) = ((W.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [he, Set.ncard_coe_finset]
  exact hcard4

private lemma card_separating_colorings
    (LB : Finset (AffineSubspace ℝ ℝ²))
    (g : Fin 4 × Fin 2 → AffineSubspace ℝ ℝ²)
    (hg_mem : ∀ z, g z ∈ LB) (hg_inj : Function.Injective g) :
    8 ≤ LB.card ∧
    16 * 2 ^ (LB.card - 8) ≤
      (Finset.univ.filter (fun f : LB → Bool =>
        ∀ i : Fin 4, f ⟨g (i, 0), hg_mem (i, 0)⟩ ≠ f ⟨g (i, 1), hg_mem (i, 1)⟩)).card := by
  let S8 : Finset (AffineSubspace ℝ ℝ²) := Finset.univ.image g
  have hS8_sub : S8 ⊆ LB := by
    intro M hM
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hM
    exact hg_mem z
  have hS8_card : S8.card = 8 := by
    rw [Finset.card_image_of_injective _ hg_inj]
    decide
  have hLB8 : 8 ≤ LB.card := hS8_card ▸ Finset.card_le_card hS8_sub
  let R : Finset (AffineSubspace ℝ ℝ²) := LB \ S8
  have hRcard : R.card = LB.card - 8 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS8_sub, hS8_card]
  have hpre : ∀ M ∈ S8, ∃ z : Fin 4 × Fin 2, g z = M := by
    intro M hM
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hM
    exact ⟨z, hz⟩
  let φ : (Fin 4 → Bool) × (R → Bool) → (LB → Bool) := fun ⟨c, r⟩ ⟨M, hM⟩ =>
    if hMS : M ∈ S8 then
      let z := (hpre M hMS).choose
      if z.2 = 0 then c z.1 else !(c z.1)
    else
      r ⟨M, Finset.mem_sdiff.mpr ⟨hM, hMS⟩⟩
  have hφ_g : ∀ c r (i : Fin 4) (b : Fin 2),
      φ (c, r) ⟨g (i, b), hg_mem (i, b)⟩ = if b = 0 then c i else !(c i) := by
    intro c r i b
    have hmem : g (i, b) ∈ S8 := Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, rfl⟩
    simp only [φ, dif_pos hmem]
    have hch : (hpre (g (i, b)) hmem).choose = (i, b) :=
      hg_inj (hpre (g (i, b)) hmem).choose_spec
    rw [hch]
  have hφ_inj : Function.Injective φ := by
    rintro ⟨c1, r1⟩ ⟨c2, r2⟩ heq
    have hc : c1 = c2 := by
      funext i
      have h1 := congrFun heq ⟨g (i, 0), hg_mem (i, 0)⟩
      rw [hφ_g, hφ_g] at h1
      simpa using h1
    have hr : r1 = r2 := by
      funext ⟨M, hMR⟩
      have hMLB : M ∈ LB := (Finset.mem_sdiff.mp hMR).1
      have hNotS8 : M ∉ S8 := (Finset.mem_sdiff.mp hMR).2
      have h1 := congrFun heq ⟨M, hMLB⟩
      simp only [φ, dif_neg hNotS8] at h1
      exact h1
    exact Prod.ext hc hr
  have hφ_mem : ∀ x : (Fin 4 → Bool) × (R → Bool),
      φ x ∈ Finset.univ.filter (fun f : LB → Bool =>
        ∀ i : Fin 4, f ⟨g (i, 0), hg_mem (i, 0)⟩ ≠ f ⟨g (i, 1), hg_mem (i, 1)⟩) := by
    rintro ⟨c, r⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    rw [hφ_g c r i 0, hφ_g c r i 1]
    simp
  have hle : Fintype.card ((Fin 4 → Bool) × (R → Bool)) ≤
      (Finset.univ.filter (fun f : LB → Bool =>
        ∀ i : Fin 4, f ⟨g (i, 0), hg_mem (i, 0)⟩ ≠ f ⟨g (i, 1), hg_mem (i, 1)⟩)).card := by
    have himg : Finset.univ.image φ ⊆ Finset.univ.filter (fun f : LB → Bool =>
        ∀ i : Fin 4, f ⟨g (i, 0), hg_mem (i, 0)⟩ ≠ f ⟨g (i, 1), hg_mem (i, 1)⟩) := by
      intro f hf
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
      exact hφ_mem x
    calc Fintype.card ((Fin 4 → Bool) × (R → Bool))
        = (Finset.univ : Finset ((Fin 4 → Bool) × (R → Bool))).card := rfl
      _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ _ := Finset.card_le_card himg
  have hcard : Fintype.card ((Fin 4 → Bool) × (R → Bool)) = 16 * 2 ^ (LB.card - 8) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hRcard]
    norm_num
  exact ⟨hLB8, hcard ▸ hle⟩

end Erdos101R3H2R3H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4.H1 := by
  intro U LB hcap hcov
  let A := (Erdos101R3H2R3H1Proof.four_lines_finite U).toFinset
  have hA_mem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun L hL => (Set.Finite.mem_toFinset _).mp hL
  have hA_card : A.card = (linesWithPointsFor 4 (U : Set ℝ²)).ncard :=
    (Set.ncard_eq_toFinset_card _ (Erdos101R3H2R3H1Proof.four_lines_finite U)).symm
  by_cases hAempty : A = ∅
  · refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _, ?_⟩
    rw [← hA_card, hAempty, Finset.card_empty]
    omega
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
  -- Choose two distinct witness subspaces in LB for every point p ∈ U.
  let w0 (p : ℝ²) : AffineSubspace ℝ ℝ² :=
    if hp : p ∈ U then (hcov p hp).choose else ⊥
  let w1 (p : ℝ²) : AffineSubspace ℝ ℝ² :=
    if hp : p ∈ U then (hcov p hp).choose_spec.2.choose else ⊥
  have hw_spec : ∀ p ∈ U,
      w0 p ∈ LB ∧ w1 p ∈ LB ∧ w0 p ≠ w1 p ∧ p ∈ w0 p ∧ p ∈ w1 p := by
    intro p hp
    have h1 := (hcov p hp).choose_spec
    have h2 := h1.2.choose_spec
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [w0, dif_pos hp]; exact h1.1
    · simp only [w1, dif_pos hp]; exact h2.1
    · simp only [w0, w1, dif_pos hp]; exact h2.2.1
    · simp only [w0, dif_pos hp]; exact h2.2.2.1
    · simp only [w1, dif_pos hp]; exact h2.2.2.2
  -- For any L ∈ A, the 8 witness subspaces for the 4 points of U ∩ L are pairwise distinct.
  have hgood_line : ∀ L ∈ A,
      8 ≤ LB.card ∧
      16 * 2 ^ (LB.card - 8) ≤
        (Finset.univ.filter (fun f : LB → Bool =>
          ∀ p ∈ U.filter (fun q => q ∈ L),
            ∃ h0 : w0 p ∈ LB, ∃ h1 : w1 p ∈ LB, f ⟨w0 p, h0⟩ ≠ f ⟨w1 p, h1⟩)).card := by
    intro L hL
    have hL4 := hA_mem L hL
    let eP : U.filter (fun q => q ∈ L) ≃ Fin 4 :=
      Finset.equivFinOfCardEq (Erdos101R3H2R3H1Proof.four_points hL4)
    let g : Fin 4 × Fin 2 → AffineSubspace ℝ ℝ² := fun ⟨i, b⟩ =>
      if b = 0 then w0 (eP.symm i).1 else w1 (eP.symm i).1
    have hg_mem : ∀ z, g z ∈ LB := by
      rintro ⟨i, b⟩
      have hpU : (eP.symm i).1 ∈ U := (Finset.mem_filter.mp (eP.symm i).2).1
      dsimp only [g]
      split_ifs
      · exact (hw_spec _ hpU).1
      · exact (hw_spec _ hpU).2.1
    have hg_pt_mem : ∀ i b, (eP.symm i).1 ∈ g (i, b) := by
      intro i b
      have hpU : (eP.symm i).1 ∈ U := (Finset.mem_filter.mp (eP.symm i).2).1
      dsimp only [g]
      split_ifs
      · exact (hw_spec _ hpU).2.2.2.1
      · exact (hw_spec _ hpU).2.2.2.2
    have hg_inj : Function.Injective g := by
      rintro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
      by_cases hi : i1 = i2
      · subst hi
        have hpU : (eP.symm i1).1 ∈ U := (Finset.mem_filter.mp (eP.symm i1).2).1
        have hne := (hw_spec _ hpU).2.2.1
        fin_cases b1 <;> fin_cases b2
        · rfl
        · exfalso; exact hne (by simpa [g] using heq)
        · exfalso; exact hne (by simpa [g] using heq.symm)
        · rfl
      · exfalso
        have hp1 : (eP.symm i1).1 ∈ U.filter (fun q => q ∈ L) := (eP.symm i1).2
        have hp2 : (eP.symm i2).1 ∈ U.filter (fun q => q ∈ L) := (eP.symm i2).2
        have hpne : (eP.symm i1).1 ≠ (eP.symm i2).1 := fun h =>
          hi (eP.symm.injective (Subtype.ext h))
        let M := g (i1, b1)
        have hM1 : (eP.symm i1).1 ∈ M := hg_pt_mem i1 b1
        have hM2 : (eP.symm i2).1 ∈ M := by
          dsimp only [M]
          rw [heq]
          exact hg_pt_mem i2 b2
        have hL_le_M : L ≤ M := by
          rw [← Erdos101R3H2R3H1Proof.line_through hL4
                (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2 hpne]
          exact affineSpan_pair_le_of_mem_of_mem hM1 hM2
        have hsub : U.filter (fun q => q ∈ L) ⊆ U.filter (fun q => q ∈ M) := by
          intro q hq
          obtain ⟨hqU, hqL⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hqU, hL_le_M hqL⟩
        have h4 := Erdos101R3H2R3H1Proof.four_points hL4
        have h2 := hcap M (hg_mem (i1, b1))
        have hle := Finset.card_le_card hsub
        omega
    obtain ⟨hLB8, hcard_ge⟩ := Erdos101R3H2R3H1Proof.card_separating_colorings LB g hg_mem hg_inj
    refine ⟨hLB8, hcard_ge.trans (Finset.card_le_card ?_)⟩
    intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, fun p hp => ?_⟩
    let i := eP ⟨p, hp⟩
    have hpi : (eP.symm i).1 = p := congrArg Subtype.val (eP.symm_apply_apply ⟨p, hp⟩)
    have h0 := hg_mem (i, 0)
    have h1 := hg_mem (i, 1)
    have hsep := hf.2 i
    have hg0 : g (i, 0) = w0 p := by simp [g, hpi]
    have hg1 : g (i, 1) = w1 p := by simp [g, hpi]
    refine ⟨hg0 ▸ h0, hg1 ▸ h1, ?_⟩
    intro heq
    apply hsep
    convert heq using 2 <;> exact Subtype.ext (by simp [hg0, hg1])
  -- Average over all 2-colorings f : LB → Bool.
  let good : (LB → Bool) → AffineSubspace ℝ ℝ² → Prop := fun f L =>
    ∀ p ∈ U.filter (fun q => q ∈ L),
      ∃ h0 : w0 p ∈ LB, ∃ h1 : w1 p ∈ LB, f ⟨w0 p, h0⟩ ≠ f ⟨w1 p, h1⟩
  let F : Finset (LB → Bool) := Finset.univ
  have hFne : F.Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨L0, hL0⟩ := hAne
  have hLB8 : 8 ≤ LB.card := (hgood_line L0 hL0).1
  have hswap : (∑ f ∈ F, (A.filter (fun L => good f L)).card) =
      ∑ L ∈ A, (F.filter (fun f => good f L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun f L => good f L)
  have hsum_ge : A.card * (16 * 2 ^ (LB.card - 8)) ≤
      ∑ f ∈ F, (A.filter (fun L => good f L)).card := by
    rw [hswap]
    calc A.card * (16 * 2 ^ (LB.card - 8))
        = ∑ _L ∈ A, (16 * 2 ^ (LB.card - 8)) := by simp
      _ ≤ ∑ L ∈ A, (F.filter (fun f => good f L)).card :=
          Finset.sum_le_sum fun L hL => (hgood_line L hL).2
  obtain ⟨f, _, hf_max⟩ := Finset.exists_max_image F (fun f => (A.filter (fun L => good f L)).card) hFne
  have hsum_le : (∑ g ∈ F, (A.filter (fun L => good g L)).card) ≤
      F.card * (A.filter (fun L => good f L)).card := by
    calc (∑ g ∈ F, (A.filter (fun L => good g L)).card)
        ≤ ∑ _g ∈ F, (A.filter (fun L => good f L)).card := Finset.sum_le_sum fun g hg => hf_max g hg
      _ = F.card * (A.filter (fun L => good f L)).card := by simp
  have hFcard : F.card = 256 * 2 ^ (LB.card - 8) := by
    have h1 : F.card = 2 ^ LB.card := by simp [F]
    rw [h1]
    have hsplit : LB.card = 8 + (LB.card - 8) := by omega
    conv_lhs => rw [hsplit, pow_add]
    norm_num
  have hpow_pos : 0 < 2 ^ (LB.card - 8) := by positivity
  have hA_le_16 : A.card ≤ 16 * (A.filter (fun L => good f L)).card := by
    have h1 : A.card * (16 * 2 ^ (LB.card - 8)) ≤
        (256 * 2 ^ (LB.card - 8)) * (A.filter (fun L => good f L)).card := by
      rw [← hFcard]
      exact hsum_ge.trans hsum_le
    have h2 : (16 * 2 ^ (LB.card - 8)) * A.card ≤
        (16 * 2 ^ (LB.card - 8)) * (16 * (A.filter (fun L => good f L)).card) := by
      linarith
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  let M0 := LB.filter (fun M => ∃ h : M ∈ LB, f ⟨M, h⟩ = false)
  let M1 := LB.filter (fun M => ∃ h : M ∈ LB, f ⟨M, h⟩ = true)
  let W := U.filter (fun p => (∃ L0 ∈ M0, p ∈ L0) ∧ (∃ L1 ∈ M1, p ∈ L1))
  have hdisjM : Disjoint M0 M1 := by
    refine Finset.disjoint_left.mpr fun M h0 h1 => ?_
    obtain ⟨_, _, hf0⟩ := Finset.mem_filter.mp h0
    obtain ⟨_, _, hf1⟩ := Finset.mem_filter.mp h1
    have : false = true := hf0.symm.trans hf1
    exact Bool.false_ne_true this
  have hgood_sub : A.filter (fun L => good f L) ⊆ (Erdos101R3H2R3H1Proof.four_lines_finite W).toFinset := by
    intro L hL
    obtain ⟨hLA, hgoodL⟩ := Finset.mem_filter.mp hL
    rw [Set.Finite.mem_toFinset]
    refine Erdos101R3H2R3H1Proof.line_mem_four_of_subset (Finset.filter_subset _ U) (hA_mem L hLA) ?_
    intro p hp
    have hpU : p ∈ U := (Finset.mem_filter.mp hp).1
    obtain ⟨h0LB, h1LB, hne⟩ := hgoodL p hp
    have hw := hw_spec p hpU
    refine Finset.mem_filter.mpr ⟨hpU, ?_⟩
    cases hf0 : f ⟨w0 p, h0LB⟩ <;> cases hf1 : f ⟨w1 p, h1LB⟩
    · exfalso; exact hne (hf0.trans hf1.symm)
    · exact ⟨⟨w0 p, Finset.mem_filter.mpr ⟨h0LB, h0LB, hf0⟩, hw.2.2.2.1⟩,
             ⟨w1 p, Finset.mem_filter.mpr ⟨h1LB, h1LB, hf1⟩, hw.2.2.2.2⟩⟩
    · exact ⟨⟨w1 p, Finset.mem_filter.mpr ⟨h1LB, h1LB, hf1⟩, hw.2.2.2.2⟩,
             ⟨w0 p, Finset.mem_filter.mpr ⟨h0LB, h0LB, hf0⟩, hw.2.2.2.1⟩⟩
    · exfalso; exact hne (hf0.trans hf1.symm)
  refine ⟨M0, M1, Finset.filter_subset _ LB, Finset.filter_subset _ LB, hdisjM, ?_⟩
  rw [← hA_card, Set.ncard_eq_toFinset_card _ (Erdos101R3H2R3H1Proof.four_lines_finite W)]
  exact hA_le_16.trans (Nat.mul_le_mul_left 16 (Finset.card_le_card hgood_sub))

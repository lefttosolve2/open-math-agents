import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1

/-!
Step `Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R1.H1`:
at most `128 * n ^ 2` quadruples `(u₁, u₂, v₁, v₂) ∈ (U × U) × (V × V)` have
`u₁ 0 = v₁ 0` or `u₂ 0 = v₂ 0` and lines `u₁v₁ ≠ u₂v₂` meeting at some `z ∈ W`,
when `U, V, W` have size `≤ n` and `U ∪ V ∪ W` has `NonCollinearFor 5`.
-/

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R1
-- Credit: @HerbertResearcher

open EuclideanGeometry

private lemma mem_line_iff_exists_smul {a b p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ line[ℝ, a, b] ↔ ∃ r : ℝ, p = r • (b -ᵥ a) +ᵥ a := by
  have ha : a ∈ affineSpan ℝ ({a} : Set (EuclideanSpace ℝ (Fin 2))) :=
    mem_affineSpan ℝ (Set.mem_singleton a)
  have hiff := AffineSubspace.mem_affineSpan_insert_iff (k := ℝ) ha b p
  have hcoe : affineSpan ℝ (insert b (affineSpan ℝ ({a} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))) = affineSpan ℝ {a, b} := by
    apply le_antisymm
    · refine affineSpan_le.mpr ?_
      rintro x (hx | hx)
      · rw [hx]
        exact mem_affineSpan ℝ (Set.mem_insert_of_mem a (Set.mem_singleton b))
      · exact (affineSpan_mono ℝ (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))) hx
    · rw [Set.pair_comm]
      refine affineSpan_mono ℝ ?_
      rintro x (hx | hx)
      · rw [hx]
        exact Set.mem_insert b _
      · rw [hx]
        exact Set.mem_insert_of_mem b ha
  rw [hcoe] at hiff
  constructor
  · intro hp
    rcases hiff.mp hp with ⟨r, p0, hp0, rfl⟩
    rw [AffineSubspace.mem_affineSpan_singleton] at hp0
    exact ⟨r, by subst hp0; rfl⟩
  · rintro ⟨r, rfl⟩
    exact hiff.mpr ⟨r, a, ha, rfl⟩

private lemma coord_zero_of_mem_line {a b p : EuclideanSpace ℝ (Fin 2)} (hab : a 0 = b 0)
    (hp : p ∈ line[ℝ, a, b]) : p 0 = a 0 := by
  rcases mem_line_iff_exists_smul.mp hp with ⟨r, rfl⟩
  simp [hab]

private lemma mem_line_swap {a b z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ a)
    (hmem : z ∈ line[ℝ, a, b]) :
    b ∈ line[ℝ, a, z] := by
  rcases mem_line_iff_exists_smul.mp hmem with ⟨r, rfl⟩
  have hr : r ≠ 0 := by
    intro h0
    apply hz
    simp [h0]
  refine mem_line_iff_exists_smul.mpr ⟨r⁻¹, ?_⟩
  simp only [vadd_eq_add, vsub_eq_sub, add_sub_cancel_right]
  rw [smul_smul, inv_mul_cancel₀ hr, one_smul, sub_add_cancel]

private lemma card_filter_collinear_le_four {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {P : EuclideanSpace ℝ (Fin 2) → Prop} [DecidablePred P]
    (hcol : Collinear ℝ {p : EuclideanSpace ℝ (Fin 2) | P p}) :
    (S.filter P).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (S.filter P).card := by omega
  rcases Finset.exists_subset_card_eq h5 with ⟨A, hAT, hAcard⟩
  have hAS : (A : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    exact (Finset.mem_filter.mp (hAT hx)).1
  have hAP : (A : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {p : EuclideanSpace ℝ (Fin 2) | P p} := by
    intro x hx
    exact (Finset.mem_filter.mp (hAT hx)).2
  have hAcol : Collinear ℝ (A : Set (EuclideanSpace ℝ (Fin 2))) := hcol.subset hAP
  have hAncard : (A : Set (EuclideanSpace ℝ (Fin 2))).ncard = 5 := by
    rw [Set.ncard_coe_finset, hAcard]
  exact hnc (A : Set (EuclideanSpace ℝ (Fin 2))) hAS A.finite_toSet hAncard hAcol

private lemma collinear_vertical (x₀ : ℝ) :
    Collinear ℝ {p : EuclideanSpace ℝ (Fin 2) | p 0 = x₀} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[x₀, 0], !₂[0, 1], fun p hp => ⟨p 1, ?_⟩⟩
  have hp0 : p 0 = x₀ := hp
  ext i
  fin_cases i
  · simp [hp0]
  · simp

private lemma collinear_line (a b : EuclideanSpace ℝ (Fin 2)) :
    Collinear ℝ (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  exact ⟨a, b -ᵥ a, fun p hp => mem_line_iff_exists_smul.mp hp⟩

private lemma card_vertical_le_four {S T : Finset (EuclideanSpace ℝ (Fin 2))} (hST : S ⊆ T)
    (hnc : NonCollinearFor 5 (T : Set (EuclideanSpace ℝ (Fin 2)))) (x₀ : ℝ)
    [DecidablePred (fun p : EuclideanSpace ℝ (Fin 2) => p 0 = x₀)] :
    (S.filter (fun p => p 0 = x₀)).card ≤ 4 :=
  card_filter_collinear_le_four (hnc.subset (Finset.coe_subset.mpr hST)) (collinear_vertical x₀)

private lemma card_line_le_four {S T : Finset (EuclideanSpace ℝ (Fin 2))} (hST : S ⊆ T)
    (hnc : NonCollinearFor 5 (T : Set (EuclideanSpace ℝ (Fin 2))))
    (a b : EuclideanSpace ℝ (Fin 2))
    [DecidablePred (fun p : EuclideanSpace ℝ (Fin 2) => p ∈ line[ℝ, a, b])] :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 :=
  card_filter_collinear_le_four (hnc.subset (Finset.coe_subset.mpr hST)) (collinear_line a b)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro n U V W hU hV _ _ hnc
  classical
  let T := U ∪ V ∪ W
  have hUT : U ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
  have hVT : V ⊆ T := Finset.subset_union_right.trans Finset.subset_union_left
  have hWT : W ⊆ T := Finset.subset_union_right
  let Q1 := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 0 = q.2.1 0 ∧ ∃ z ∈ W, z ≠ q.1.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  let Q2 := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.2 0 = q.2.2 0 ∧ ∃ z ∈ W, z ≠ q.1.1 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  have hQ_sub : ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
      (q.1.1 0 = q.2.1 0 ∨ q.1.2 0 = q.2.2 0) ∧
      q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
      line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
      ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
        z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2]) ⊆ Q1 ∪ Q2 := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_union, Q1, Q2] at hq ⊢
    rcases hq with ⟨hqmem, hcoord | hcoord, _, _, _, z, hzW, hzu1, _, hzu2, _, hz1, hz2⟩
    · exact Or.inl ⟨hqmem, hcoord, z, hzW, hzu2, hz1, hz2⟩
    · exact Or.inr ⟨hqmem, hcoord, z, hzW, hzu1, hz1, hz2⟩
  have hQ1_card : Q1.card ≤ 64 * n ^ 2 := by
    have hsub1 : Q1 ⊆ (U ×ˢ U).biUnion (fun u =>
        ((V.filter (fun v₁ => v₁ 0 = u.1 0)) ×ˢ
          ((W.filter (fun z => z 0 = u.1 0 ∧ z ≠ u.2)).biUnion
            (fun z => V.filter (fun v₂ => v₂ ∈ line[ℝ, u.2, z])))).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.ext_iff.mp h).2⟩) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Q1] at hq
      rcases hq with ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hcoord, z, hzW, hzu2, hz1, hz2⟩
      refine Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_product.mpr ⟨hu1, hu2⟩, ?_⟩
      refine Finset.mem_map.mpr ⟨q.2, ?_, rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hv1, hcoord.symm⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hzW, coord_zero_of_mem_line hcoord hz1, hzu2⟩
      · exact Finset.mem_filter.mpr ⟨hv2, mem_line_swap hzu2 hz2⟩
    calc Q1.card
        ≤ ∑ u ∈ U ×ˢ U,
            ((V.filter (fun v₁ => v₁ 0 = u.1 0)) ×ˢ
              ((W.filter (fun z => z 0 = u.1 0 ∧ z ≠ u.2)).biUnion
                (fun z => V.filter (fun v₂ => v₂ ∈ line[ℝ, u.2, z])))).card := by
            refine (Finset.card_le_card hsub1).trans ?_
            refine Finset.card_biUnion_le.trans ?_
            apply Finset.sum_le_sum
            intro u _
            rw [Finset.card_map]
      _ ≤ ∑ _u ∈ U ×ˢ U, 64 := by
            apply Finset.sum_le_sum
            intro u _
            rw [Finset.card_product]
            have h1 : (V.filter (fun v₁ => v₁ 0 = u.1 0)).card ≤ 4 :=
              card_vertical_le_four hVT hnc (u.1 0)
            have hW1 : (W.filter (fun z => z 0 = u.1 0 ∧ z ≠ u.2)).card ≤ 4 := by
              have hsubW : W.filter (fun z => z 0 = u.1 0 ∧ z ≠ u.2) ⊆
                  W.filter (fun z => z 0 = u.1 0) := by
                intro z hz
                simp only [Finset.mem_filter] at hz ⊢
                exact ⟨hz.1, hz.2.1⟩
              exact (Finset.card_le_card hsubW).trans (card_vertical_le_four hWT hnc (u.1 0))
            have h2 : ((W.filter (fun z => z 0 = u.1 0 ∧ z ≠ u.2)).biUnion
                (fun z => V.filter (fun v₂ => v₂ ∈ line[ℝ, u.2, z]))).card ≤ 16 := by
              refine Finset.card_biUnion_le.trans ?_
              calc ∑ z ∈ W.filter (fun z => z 0 = u.1 0 ∧ z ≠ u.2),
                      (V.filter (fun v₂ => v₂ ∈ line[ℝ, u.2, z])).card
                  ≤ ∑ _z ∈ W.filter (fun z => z 0 = u.1 0 ∧ z ≠ u.2), 4 :=
                    Finset.sum_le_sum fun z _ => card_line_le_four hVT hnc u.2 z
                _ = (W.filter (fun z => z 0 = u.1 0 ∧ z ≠ u.2)).card * 4 := by simp
                _ ≤ 4 * 4 := Nat.mul_le_mul_right 4 hW1
                _ = 16 := by norm_num
            convert (Nat.mul_le_mul h1 h2).trans (by norm_num : 4 * 16 ≤ 64)
      _ = (U ×ˢ U).card * 64 := by simp
      _ ≤ n ^ 2 * 64 := by
            apply Nat.mul_le_mul_right
            rw [Finset.card_product, sq]
            exact Nat.mul_le_mul hU hU
      _ = 64 * n ^ 2 := by ring
  have hQ2_card : Q2.card ≤ 64 * n ^ 2 := by
    have hsub2 : Q2 ⊆ (U ×ˢ U).biUnion (fun u =>
        (((W.filter (fun z => z 0 = u.2 0 ∧ z ≠ u.1)).biUnion
            (fun z => V.filter (fun v₁ => v₁ ∈ line[ℝ, u.1, z]))) ×ˢ
          (V.filter (fun v₂ => v₂ 0 = u.2 0))).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.ext_iff.mp h).2⟩) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Q2] at hq
      rcases hq with ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hcoord, z, hzW, hzu1, hz1, hz2⟩
      refine Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_product.mpr ⟨hu1, hu2⟩, ?_⟩
      refine Finset.mem_map.mpr ⟨q.2, ?_, rfl⟩
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr ⟨hv2, hcoord.symm⟩⟩
      refine Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hzW, coord_zero_of_mem_line hcoord hz2, hzu1⟩
      · exact Finset.mem_filter.mpr ⟨hv1, mem_line_swap hzu1 hz1⟩
    calc Q2.card
        ≤ ∑ u ∈ U ×ˢ U,
            (((W.filter (fun z => z 0 = u.2 0 ∧ z ≠ u.1)).biUnion
                (fun z => V.filter (fun v₁ => v₁ ∈ line[ℝ, u.1, z]))) ×ˢ
              (V.filter (fun v₂ => v₂ 0 = u.2 0))).card := by
            refine (Finset.card_le_card hsub2).trans ?_
            refine Finset.card_biUnion_le.trans ?_
            apply Finset.sum_le_sum
            intro u _
            rw [Finset.card_map]
      _ ≤ ∑ _u ∈ U ×ˢ U, 64 := by
            apply Finset.sum_le_sum
            intro u _
            rw [Finset.card_product]
            have h2 : (V.filter (fun v₂ => v₂ 0 = u.2 0)).card ≤ 4 :=
              card_vertical_le_four hVT hnc (u.2 0)
            have hW2 : (W.filter (fun z => z 0 = u.2 0 ∧ z ≠ u.1)).card ≤ 4 := by
              have hsubW : W.filter (fun z => z 0 = u.2 0 ∧ z ≠ u.1) ⊆
                  W.filter (fun z => z 0 = u.2 0) := by
                intro z hz
                simp only [Finset.mem_filter] at hz ⊢
                exact ⟨hz.1, hz.2.1⟩
              exact (Finset.card_le_card hsubW).trans (card_vertical_le_four hWT hnc (u.2 0))
            have h1 : ((W.filter (fun z => z 0 = u.2 0 ∧ z ≠ u.1)).biUnion
                (fun z => V.filter (fun v₁ => v₁ ∈ line[ℝ, u.1, z]))).card ≤ 16 := by
              refine Finset.card_biUnion_le.trans ?_
              calc ∑ z ∈ W.filter (fun z => z 0 = u.2 0 ∧ z ≠ u.1),
                      (V.filter (fun v₁ => v₁ ∈ line[ℝ, u.1, z])).card
                  ≤ ∑ _z ∈ W.filter (fun z => z 0 = u.2 0 ∧ z ≠ u.1), 4 :=
                    Finset.sum_le_sum fun z _ => card_line_le_four hVT hnc u.1 z
                _ = (W.filter (fun z => z 0 = u.2 0 ∧ z ≠ u.1)).card * 4 := by simp
                _ ≤ 4 * 4 := Nat.mul_le_mul_right 4 hW2
                _ = 16 := by norm_num
            convert (Nat.mul_le_mul h1 h2).trans (by norm_num : 4 * 16 ≤ 64)
      _ = (U ×ˢ U).card * 64 := by simp
      _ ≤ n ^ 2 * 64 := by
            apply Nat.mul_le_mul_right
            rw [Finset.card_product, sq]
            exact Nat.mul_le_mul hU hU
      _ = 64 * n ^ 2 := by ring
  calc _ ≤ (Q1 ∪ Q2).card := Finset.card_le_card hQ_sub
    _ ≤ Q1.card + Q2.card := Finset.card_union_le Q1 Q2
    _ ≤ 64 * n ^ 2 + 64 * n ^ 2 := Nat.add_le_add hQ1_card hQ2_card
    _ = 128 * n ^ 2 := by ring

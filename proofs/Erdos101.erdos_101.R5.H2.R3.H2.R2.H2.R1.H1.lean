import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R2_H2_R1

/-! A cubic estimate relative to an external size bound for sets of three-point lines. -/
-- Credit: @NathanNT
-- Adapted from the four-point-line removal argument in LTS Wiki #39488.
-- Each three-point line here contributes at most one collinear triangle.
-- The source credits PR #40754 for the triangle-removal argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R3.H2.R1.H1.lean#L11-L69 (via LTS Wiki)
open EuclideanGeometry
open scoped Classical
namespace ConverseTriangles
private lemma eq_of_mem_line_of_ne {a b x y : ℝ²}
    (hx : x ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hy : y ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hxy : x ≠ y) :
    affineSpan ℝ ({x, y} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) := by
  apply le_antisymm
  · refine affineSpan_le.mpr ?_
    intro p hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hy
  · obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hu hv
    have huv : v - u ≠ 0 := by
      intro h0
      have heq : u = v := by linarith
      apply hxy
      rw [← hu, ← hv, heq]
    have hyx : y - x = (v - u) • (b - a) := by
      rw [← hv, ← hu, sub_smul]
      abel
    have hba : (v - u)⁻¹ • (y - x) = b - a := by
      rw [hyx, smul_smul, inv_mul_cancel₀ huv, one_smul]
    refine affineSpan_le.mpr ?_
    intro p hp
    rcases hp with rfl | rfl
    · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-u * (v - u)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, mul_smul, hba, ← hu, neg_smul]
      abel
    · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(1 - u) * (v - u)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, mul_smul, hba, ← hu, sub_smul, one_smul]
      abel

private lemma collinear_mem_affineSpan_of_ne {x y z : ℝ²}
    (hcol : Collinear ℝ ({x, y, z} : Set ℝ²)) (hxy : x ≠ y) :
    z ∈ affineSpan ℝ ({x, y} : Set ℝ²) := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  obtain ⟨rx, hrx⟩ := hv x (by simp)
  obtain ⟨ry, hry⟩ := hv y (by simp)
  obtain ⟨rz, hrz⟩ := hv z (by simp)
  rw [vadd_eq_add] at hrx hry hrz
  have hryx : ry - rx ≠ 0 := by
    intro h0
    have heq : rx = ry := by linarith
    apply hxy
    rw [hrx, hry, heq]
  have hyx : y - x = (ry - rx) • v := by
    rw [hrx, hry, sub_smul]
    abel
  have hv_eq : (ry - rx)⁻¹ • (y - x) = v := by
    rw [hyx, smul_smul, inv_mul_cancel₀ hryx, one_smul]
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(rz - rx) * (ry - rx)⁻¹, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, mul_smul, hv_eq, hrx, hrz, sub_smul]
  abel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R3.H2.R1.H1.lean#L70-L253 (via LTS Wiki)
theorem noncollinear_triangles_of_three_point_lines
    (T : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)) (ε : ℝ)
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 3 (T : Set ℝ²))
    (hbig : ε * (T.card : ℝ) ^ 2 ≤ (F.card : ℝ)) :
    SimpleGraph.triangleRemovalBound ε * (T.card : ℝ) ^ 3 - (F.card : ℝ) ≤
      (((T.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → affineSpan ℝ ({x, y} : Set ℝ²) ∈ F)).card : ℝ) := by
  classical
  have hL_span : ∀ L ∈ F, ∃ a b : ℝ², affineSpan ℝ ({a, b} : Set ℝ²) = L := by
    intro L hL
    have hL' := hF L hL
    dsimp only [linesWithPointsFor] at hL'
    rcases hL'.1 with ⟨a, _, b, _, _, hEq⟩
    exact ⟨a, b, hEq⟩
  have hL_eq : ∀ L ∈ F, ∀ x y : ℝ², x ∈ L → y ∈ L → x ≠ y →
      affineSpan ℝ ({x, y} : Set ℝ²) = L := by
    intro L hL x y hx hy hxy
    obtain ⟨a, b, rfl⟩ := hL_span L hL
    exact eq_of_mem_line_of_ne hx hy hxy
  have hcard_sub : ∀ L ∈ F, (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).card = 3 := by
    intro L hL
    have hL' := hF L hL
    dsimp only [linesWithPointsFor] at hL'
    have hncard : ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = 3 := hL'.2
    have hfilt : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext p
      simp [and_comm]
    have hcardT : (T.filter (fun p => p ∈ L)).card = 3 := by
      rw [← Set.ncard_coe_finset, hfilt, hncard]
    have himg : (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).image Subtype.val =
        T.filter (fun p => p ∈ L) := by
      ext p
      simp
      tauto
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hcardT]
  let G : SimpleGraph ↥T :=
    { Adj := fun u v => u ≠ v ∧ ∃ L ∈ F, (u : ℝ²) ∈ L ∧ (v : ℝ²) ∈ L
      symm := ⟨fun _ _ ⟨hne, L, hL, hu, hv⟩ => ⟨hne.symm, L, hL, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hex_tri : ∀ L : AffineSubspace ℝ ℝ², L ∈ F →
      ∃ t : Finset ↥T, t ⊆ Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L) ∧ t.card = 3 := by
    intro L hL
    exact Finset.exists_subset_card_eq (by rw [hcard_sub L hL])
  let tri : AffineSubspace ℝ ℝ² → Finset ↥T :=
    fun L => if hL : L ∈ F then (hex_tri L hL).choose else ∅
  have htri_sub : ∀ L ∈ F, tri L ⊆ Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L) := by
    intro L hL
    dsimp only [tri]
    rw [dif_pos hL]
    exact (hex_tri L hL).choose_spec.1
  have htri_card : ∀ L ∈ F, (tri L).card = 3 := by
    intro L hL
    dsimp only [tri]
    rw [dif_pos hL]
    exact (hex_tri L hL).choose_spec.2
  have htri_inj : Set.InjOn tri (F : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ hEq
    have hcard1 : 1 < (tri L₁).card := by rw [htri_card L₁ hL₁]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard1
    have hu1 : (u : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hu)).2
    have hv1 : (v : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hv)).2
    have hu2 : (u : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ (hEq ▸ hu))).2
    have hv2 : (v : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ (hEq ▸ hv))).2
    have hne : (u : ℝ²) ≠ (v : ℝ²) := Subtype.coe_ne_coe.mpr huv
    exact (hL_eq L₁ hL₁ _ _ hu1 hv1 hne).symm.trans (hL_eq L₂ hL₂ _ _ hu2 hv2 hne)
  let tris : Finset (Finset ↥T) := F.image tri
  have htris_sub : tris ⊆ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
    rw [SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨?_, htri_card L hL⟩
    intro u hu v hv huv
    exact ⟨huv, L, hL,
      (Finset.mem_filter.mp (htri_sub L hL hu)).2,
      (Finset.mem_filter.mp (htri_sub L hL hv)).2⟩
  have htris_pd : (tris : Set (Finset ↥T)).Pairwise
      (fun x y => ((x : Set ↥T) ∩ (y : Set ↥T)).Subsingleton) := by
    intro x hx y hy hxy
    obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hLne : L₁ ≠ L₂ := fun h => hxy (congrArg tri h)
    intro u hu v hv
    by_contra huv
    have hne : (u : ℝ²) ≠ (v : ℝ²) := Subtype.coe_ne_coe.mpr huv
    have hu1 : (u : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hu.1)).2
    have hv1 : (v : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hv.1)).2
    have hu2 : (u : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ hu.2)).2
    have hv2 : (v : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ hv.2)).2
    exact hLne ((hL_eq L₁ hL₁ _ _ hu1 hv1 hne).symm.trans (hL_eq L₂ hL₂ _ _ hu2 hv2 hne))
  have htris_card : tris.card = F.card := Finset.card_image_of_injOn htri_inj
  have htris_big : ε * ((Fintype.card ↥T ^ 2 : ℕ) : ℝ) ≤ (tris.card : ℝ) := by
    rw [htris_card, Fintype.card_coe, Nat.cast_pow]
    exact hbig
  have hfar : G.FarFromTriangleFree ε :=
    SimpleGraph.farFromTriangleFree_of_disjoint_triangles tris htris_sub htris_pd htris_big
  have hcliques : SimpleGraph.triangleRemovalBound ε * (Fintype.card ↥T : ℝ) ^ 3 ≤
      ((G.cliqueFinset 3).card : ℝ) := hfar.le_card_cliqueFinset
  rw [Fintype.card_coe] at hcliques
  let colCliques : Finset (Finset ↥T) :=
    (G.cliqueFinset 3).filter (fun t => Collinear ℝ (Subtype.val '' (t : Set ↥T)))
  let propCliques : Finset (Finset ↥T) :=
    (G.cliqueFinset 3).filter (fun t => ¬ Collinear ℝ (Subtype.val '' (t : Set ↥T)))
  have hsplit : (G.cliqueFinset 3).card = colCliques.card + propCliques.card := by
    have hunion : G.cliqueFinset 3 = colCliques ∪ propCliques := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, colCliques, propCliques]
      tauto
    have hdisj : Disjoint colCliques propCliques :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcol_sub : colCliques ⊆
      F.biUnion (fun L => (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).powersetCard 3) := by
    intro t ht
    have ht_clq : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp ht).1
    have ht_col : Collinear ℝ (Subtype.val '' (t : Set ↥T)) := (Finset.mem_filter.mp ht).2
    have hcard1 : 1 < t.card := by rw [ht_clq.2]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard1
    have hadj : G.Adj u v := ht_clq.1 hu hv huv
    obtain ⟨_, L, hL, huL, hvL⟩ := hadj
    have hne : (u : ℝ²) ≠ (v : ℝ²) := Subtype.coe_ne_coe.mpr huv
    have hL_uv : affineSpan ℝ ({(u : ℝ²), (v : ℝ²)} : Set ℝ²) = L := hL_eq L hL _ _ huL hvL hne
    refine Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_powersetCard.mpr ⟨?_, ht_clq.2⟩⟩
    intro w hw
    have hcol3 : Collinear ℝ ({(u : ℝ²), (v : ℝ²), (w : ℝ²)} : Set ℝ²) := by
      obtain ⟨p₀, dir, hdir⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp ht_col
      refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨p₀, dir, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact hdir _ ⟨u, hu, rfl⟩
      · exact hdir _ ⟨v, hv, rfl⟩
      · exact hdir _ ⟨w, hw, rfl⟩
    have hwL : (w : ℝ²) ∈ L := by
      rw [← hL_uv]
      exact collinear_mem_affineSpan_of_ne hcol3 hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwL⟩
  have hcol_le : colCliques.card ≤ F.card := by
    calc colCliques.card
        ≤ (F.biUnion (fun L => (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).powersetCard 3)).card :=
          Finset.card_le_card hcol_sub
      _ ≤ ∑ L ∈ F, ((Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).powersetCard 3).card :=
          Finset.card_biUnion_le
      _ = ∑ _L ∈ F, 1 := by
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [Finset.card_powersetCard, hcard_sub L hL]
          norm_num
      _ = F.card := by simp
  let out : Finset (Finset ℝ²) :=
    (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → affineSpan ℝ ({x, y} : Set ℝ²) ∈ F)
  let lift : Finset ↥T → Finset ℝ² := fun t => t.image Subtype.val
  have hlift_inj : Function.Injective lift := by
    intro t₁ t₂ hEq
    ext u
    have hmem : (u : ℝ²) ∈ lift t₁ ↔ (u : ℝ²) ∈ lift t₂ := by rw [hEq]
    simpa [lift] using hmem
  have hprop_sub : propCliques.image lift ⊆ out := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    have ht_clq : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp ht).1
    have ht_ncol : ¬ Collinear ℝ (Subtype.val '' (t : Set ↥T)) := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
      exact u.2
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, ht_clq.2]
    · simpa [lift, Finset.coe_image] using ht_ncol
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have huv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
      obtain ⟨_, L, hL, huL, hvL⟩ := ht_clq.1 hu hv huv
      rw [hL_eq L hL _ _ huL hvL hxy]
      exact hL
  have hprop_le : propCliques.card ≤ out.card := by
    rw [← Finset.card_image_of_injective propCliques hlift_inj]
    exact Finset.card_le_card hprop_sub
  have hsplitR : ((G.cliqueFinset 3).card : ℝ) = (colCliques.card : ℝ) + (propCliques.card : ℝ) := by
    exact_mod_cast hsplit
  have hcolR : (colCliques.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcol_le
  have hpropR : (propCliques.card : ℝ) ≤ (out.card : ℝ) := by exact_mod_cast hprop_le
  change SimpleGraph.triangleRemovalBound ε * (T.card : ℝ) ^ 3 - (F.card : ℝ) ≤ (out.card : ℝ)
  linarith
end ConverseTriangles

open Finset

namespace RichSideTriples

-- Count each line only once, using the two points which determine it.
private lemma count_lines {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 3 (T : Set ℝ²)) :
    A.card ≤ T.card ^ 2 := by
  let f : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun p => line[ℝ, p.1, p.2]
  have sub : A ⊆ (T ×ˢ T).image f := by
    intro L hL
    obtain ⟨a,ha,b,hb,_,h⟩ := (hA L hL).1
    exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, h⟩
  simpa only [card_product, sq] using (card_le_card sub).trans card_image_le

private lemma transfer {ε N b g W c : ℝ} (he : 0 < ε) (hc : 0 < c)
    (hn : 0 < N) (hb : 0 ≤ b) (hbn : b ≤ N) (hg : g ≤ b^2) (hd : ε*N^2 ≤ g)
    (hN : 2 ≤ N * (c * ε^3)) (hw : c * b^3 - g ≤ W) :
    (c * ε^3 / 2) * N^3 ≤ W := by
  have eb : ε*N ≤ b := by
    apply (mul_le_mul_iff_left₀ hn).mp
    linarith only [hd,hg,mul_le_mul_of_nonneg_left hbn hb]
  have e3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) eb 3) hc.le
  have loss := mul_le_mul_of_nonneg_right hN (sq_nonneg N)
  have size := pow_le_pow_left₀ hb hbn 2
  linarith only [loss,e3,size,hg,hw]

end RichSideTriples

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R2_H2_R1.H1 := by
  intro ε he
  let c := SimpleGraph.triangleRemovalBound ε
  have hc : 0 < c := SimpleGraph.triangleRemovalBound_pos he
  obtain ⟨M,hM⟩ := exists_nat_gt (2 / (c * ε^3))
  refine ⟨c * ε^3 / 2, by positivity, M, ?_⟩
  intro n B G hm hb hG hd
  let P := (B.powersetCard 3).filter (fun u : Finset ℝ² =>
    ¬ Collinear ℝ (u : Set ℝ²) ∧ ∀ x ∈ u, ∀ y ∈ u, x ≠ y → line[ℝ,x,y] ∈ G)
  have hn : 2 / (c * ε^3) < (n : ℝ) := hM.trans_le (by exact_mod_cast hm)
  have hbn : (B.card : ℝ) ≤ n := by exact_mod_cast hb
  have hgg : (G.card : ℝ) ≤ (B.card : ℝ)^2 := by
    exact_mod_cast RichSideTriples.count_lines hG
  have dense : ε * (B.card : ℝ)^2 ≤ G.card :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbn 2) he.le).trans hd
  have ht3 : c * ε^3 / 2 * (n : ℝ)^3 ≤ P.card :=
    RichSideTriples.transfer he hc (lt_trans (by positivity) hn) (Nat.cast_nonneg _)
      hbn hgg hd ((div_lt_iff₀ (by positivity)).mp hn).le
      (ConverseTriangles.noncollinear_triangles_of_three_point_lines B G ε hG dense)
  -- Pick a labeling of each unordered triple. Its range recovers that triple.
  have label : ∀ u ∈ P, ∃ t : Fin 3 → ℝ², u = {t 2,t 0,t 1} ∧ Function.Injective t := by
    intro u hu
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp
      (mem_powersetCard.mp (mem_filter.mp hu).1).2
    refine ⟨![y,z,x], rfl, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy,hxz,hyz,Ne.symm hxy,Ne.symm hxz,Ne.symm hyz]
  choose! t ht' using label
  have hinj : Set.InjOn t (P : Set (Finset ℝ²)) := by
    intro u hu v hv he
    exact (ht' u hu).1.trans (by rw [he]; exact (ht' v hv).1.symm)
  refine ⟨P.image t, by rwa [card_image_of_injOn hinj], ?_⟩
  intro f hf
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
  obtain ⟨huB,hcol,hl⟩ := mem_filter.mp hu
  obtain ⟨eq,inj⟩ := ht' u hu
  have mem (i : Fin 3) : t u i ∈ u := by
    have sub : ∀ j, t u j ∈ ({t u 2,t u 0,t u 1} : Finset ℝ²) := by
      intro j
      fin_cases j <;> simp
    exact (show t u i ∈ u from (congrArg (fun v => t u i ∈ v) eq).mpr (sub i))
  refine ⟨fun i => (mem_powersetCard.mp huB).1 (mem i), ?_,
    fun i j h => hl _ (mem i) _ (mem j) (inj.ne h)⟩
  intro h
  apply hcol
  apply h.subset
  intro x hx
  rw [eq, coe_insert, coe_insert, coe_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨2,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

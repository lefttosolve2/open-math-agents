import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H2_R1

/-! Cubic many labeled triangles supported on four-point lines. -/
-- Credit: @NathanNT
-- Four-point-line removal bound and its geometric helpers from LTS Wiki #39488.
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
theorem noncollinear_triangles_of_four_point_lines
    (T : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)) (ε : ℝ)
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hbig : ε * (T.card : ℝ) ^ 2 ≤ (F.card : ℝ)) :
    SimpleGraph.triangleRemovalBound ε * (T.card : ℝ) ^ 3 - 4 * (F.card : ℝ) ≤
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
  have hcard_sub : ∀ L ∈ F, (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).card = 4 := by
    intro L hL
    have hL' := hF L hL
    dsimp only [linesWithPointsFor] at hL'
    have hncard : ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = 4 := hL'.2
    have hfilt : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext p
      simp [and_comm]
    have hcardT : (T.filter (fun p => p ∈ L)).card = 4 := by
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
    exact Finset.exists_subset_card_eq (by rw [hcard_sub L hL]; decide)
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
  have hcol_le : colCliques.card ≤ 4 * F.card := by
    calc colCliques.card
        ≤ (F.biUnion (fun L => (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).powersetCard 3)).card :=
          Finset.card_le_card hcol_sub
      _ ≤ ∑ L ∈ F, ((Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).powersetCard 3).card :=
          Finset.card_biUnion_le
      _ = ∑ _L ∈ F, 4 := by
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [Finset.card_powersetCard, hcard_sub L hL]
          norm_num
      _ = 4 * F.card := by simp [mul_comm]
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
  have hcolR : (colCliques.card : ℝ) ≤ 4 * (F.card : ℝ) := by exact_mod_cast hcol_le
  have hpropR : (propCliques.card : ℝ) ≤ (out.card : ℝ) := by exact_mod_cast hprop_le
  change SimpleGraph.triangleRemovalBound ε * (T.card : ℝ) ^ 3 - 4 * (F.card : ℝ) ≤ (out.card : ℝ)
  linarith
end ConverseTriangles

open Finset

namespace RichSideTriples

-- Count each line only once, using the two points which determine it.
private lemma count_lines {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    A.card ≤ T.card ^ 2 := by
  let f : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun p => line[ℝ, p.1, p.2]
  have sub : A ⊆ (T ×ˢ T).image f := by
    intro L hL
    obtain ⟨a,ha,b,hb,_,h⟩ := (hA L hL).1
    exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, h⟩
  simpa only [card_product, sq] using (card_le_card sub).trans card_image_le

private lemma absorb {u v w B s : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ u^2) (hb : 0 < B) (hs : 8 ≤ s*B) (ht : s ≤ u)
    (h : B*u^3 - 4*v ≤ w) : u^3 ≤ s*w := by
  have sp : 0 ≤ s := (nonneg_of_mul_nonneg_left (by linarith : 0 ≤ s*B) hb)
  have bu : 8 ≤ u*B := hs.trans (mul_le_mul_of_nonneg_right ht hb.le)
  have h2 : B*u^3 ≤ 2*w := by
    linarith only [mul_le_mul_of_nonneg_right bu (sq_nonneg u), h, hv]
  linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg hu 3),
    mul_le_mul_of_nonneg_left h2 sp, pow_nonneg hu 3]

end RichSideTriples


-- Adapted from the dense rich-line estimate of @NathanNT, PR #273449.
-- This version labels noncollinear triples and retains a real density.
private lemma richTriangleLabels (ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, ∀ T : Finset ℝ², M ≤ T.card →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ε * (T.card : ℝ)^2 ≤ A.card →
    ∃ G : Finset (Fin 3 → ℝ²), η * (T.card : ℝ)^3 ≤ G.card ∧
      ∀ t ∈ G, (∀ i, t i ∈ T) ∧ ¬ Collinear ℝ (Set.range t) ∧
        ∀ i j, i ≠ j → ∃ L ∈ linesWithPointsFor 4 (T : Set ℝ²), t i ∈ L ∧ t j ∈ L := by
  let B := SimpleGraph.triangleRemovalBound ε
  have bp : 0 < B := SimpleGraph.triangleRemovalBound_pos he
  obtain ⟨s,hs⟩ := exists_nat_gt (8 / B)
  have sp : (0 : ℝ) < s := lt_trans (by positivity) hs
  refine ⟨1/(s:ℝ), by positivity, s, ?_⟩
  intro T ht A hA dense
  let P := (T.powersetCard 3).filter (fun u : Finset ℝ² =>
    ¬ Collinear ℝ (u : Set ℝ²) ∧ ∀ x ∈ u, ∀ y ∈ u, x ≠ y → line[ℝ,x,y] ∈ A)
  have ht3 : 1 / (s : ℝ) * (T.card : ℝ)^3 ≤ P.card := by
    have h := ConverseTriangles.noncollinear_triangles_of_four_point_lines T A ε hA dense
    have hc : (A.card : ℝ) ≤ (T.card : ℝ)^2 := by
      exact_mod_cast RichSideTriples.count_lines hA
    have bound : (T.card : ℝ)^3 ≤ s * (P.card : ℝ) :=
      RichSideTriples.absorb (Nat.cast_nonneg _) hc bp ((div_lt_iff₀ bp).mp hs).le
        (by exact_mod_cast ht) h
    rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ sp, mul_comm (P.card : ℝ)]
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
  obtain ⟨hm,hc,hl⟩ := mem_filter.mp hu
  obtain ⟨eq,inj⟩ := ht' u hu
  have mem (i : Fin 3) : t u i ∈ u := by
    have sub : ∀ j, t u j ∈ ({t u 2,t u 0,t u 1} : Finset ℝ²) := by
      intro j
      fin_cases j <;> simp
    exact (show t u i ∈ u from (congrArg (fun v => t u i ∈ v) eq).mpr (sub i))
  refine ⟨fun i => (mem_powersetCard.mp hm).1 (mem i), ?_, ?_⟩
  · intro h
    apply hc
    apply h.subset
    intro x hx
    rw [eq, coe_insert, coe_insert, coe_singleton] at hx
    rcases hx with rfl|rfl|hx
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1, (show x = t u 1 from hx).symm⟩
  · intro i j h
    exact ⟨_, hA _ (hl _ (mem i) _ (mem j) (inj.ne h)),
      left_mem_affineSpan_pair _ _ _, right_mem_affineSpan_pair _ _ _⟩

open OMA.R_Erdos101_erdos_101_R7

-- Four x-coordinates in disjoint consecutive intervals distinguish the two
-- outer endpoints. The no-five-collinear assumption rules out extra points.
private lemma chordExact (W : Finset ℝ²) (hw : NonCollinearFor 5 (W : Set ℝ²))
    (p q r s : ℝ²) (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W) (hs : s ∈ W)
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) (hrs : r 0 < s 0)
    (hqL : q ∈ line[ℝ,p,s]) (hrL : r ∈ line[ℝ,p,s]) :
    line[ℝ,p,s] ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
    ∀ z ∈ W, z ∈ line[ℝ,p,s] → z = p ∨ z = q ∨ z = r ∨ z = s := by
  let U : Finset ℝ² := {p,q,r,s}
  have distinct : ∀ a b : ℝ², a 0 < b 0 → a ≠ b := by rintro _ _ h rfl; exact lt_irrefl _ h
  have ps := distinct p s (hpq.trans (hqr.trans hrs))
  have card : U.card = 4 := by
    simp [U, distinct p q hpq, distinct q r hqr, distinct r s hrs, ps,
      distinct p r (hpq.trans hqr), distinct q s (hqr.trans hrs)]
  have sub : (U : Set ℝ²) ⊆ (line[ℝ,p,s] : Set ℝ²) ∩ (W : Set ℝ²) := by
    intro z hz
    simp only [U, mem_coe, mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨left_mem_affineSpan_pair _ _ _,hp⟩
    · exact ⟨hqL,hq⟩
    · exact ⟨hrL,hr⟩
    · exact ⟨right_mem_affineSpan_pair _ _ _,hs⟩
  have cover : (line[ℝ,p,s] : Set ℝ²) ∩ (W : Set ℝ²) ⊆ U := by
    rintro z ⟨hz,hwz⟩
    by_contra hn
    have inW : (↑(insert z U) : Set ℝ²) ⊆ (W : Set ℝ²) := by
      intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact hwz
      · exact (sub h).2
    have hn' : z ∉ U := hn
    have nc := hw _ inW (insert z U).finite_toSet
      (by rw [Set.ncard_coe_finset, card_insert_of_notMem hn', card])
    have lineCol : Collinear ℝ (line[ℝ,p,s] : Set ℝ²) := by
      rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ p s)]
      refine ⟨s -ᵥ p, fun x hx => ?_⟩
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
    apply nc
    apply lineCol.subset
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact hz
    · exact (sub h).1
  refine ⟨⟨⟨p,hp,s,hs,ps,rfl⟩, ?_⟩, ?_⟩
  · rw [Set.Subset.antisymm cover sub, Set.ncard_coe_finset, card]
  · intro z hz hl
    have h : z ∈ U := cover ⟨hl,hz⟩
    simpa [U] using h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro ε he
  obtain ⟨η,hη,M,good⟩ := richTriangleLabels ε he
  refine ⟨η,hη,M,?_⟩
  intro W X f hw hn hx a b c hab hbc hmany
  let P (x : ℝ) : ℝ² := !₂[x, f x]
  let sec (u : ℝ × ℝ) := line[ℝ, P u.1, P u.2]
  let D := (X ×ˢ X).filter (fun ab => ab.1 < a ∧ c ≤ ab.2 ∧
    ∃ y ∈ X, a ≤ y ∧ y < b ∧ ∃ z ∈ X, b ≤ z ∧ z < c ∧
      ∀ t ∈ ({y, z} : Finset ℝ), (ab.2 - ab.1) * (f t - f ab.1) =
        (f ab.2 - f ab.1) * (t - ab.1))
  have data (u : ℝ × ℝ) (hu : u ∈ D) :
      sec u ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      ∀ v ∈ D, sec v = sec u → v = u := by
    obtain ⟨hm,h1,h2,y,hy,hy1,hy2,z,hz,hz1,hz2,det⟩ := mem_filter.mp hu
    obtain ⟨hl,hr⟩ := mem_product.mp hm
    have us : P u.1 ≠ P u.2 := by
      intro h
      have ht : u.1 = u.2 := congrArg (fun p : ℝ² => p 0) h
      linarith
    have onL (t : ℝ) (ht : t ∈ ({y,z} : Finset ℝ)) : P t ∈ sec u := by
      apply (mem_line_iff_collinear_triple us).mpr
      rw [collinear_triple_iff_det_zero]
      exact sub_eq_zero.mpr (det t ht)
    obtain ⟨rich, cover⟩ := chordExact W hn (P u.1) (P y) (P z) (P u.2)
      (hx _ hl) (hx _ hy) (hx _ hz) (hx _ hr) (h1.trans_le hy1)
      (hy2.trans_le hz1) (hz2.trans_le h2) (onL _ (by simp)) (onL _ (by simp))
    refine ⟨rich,?_⟩
    intro v hv h
    obtain ⟨vm,v1,v2,_⟩ := mem_filter.mp hv
    obtain ⟨vl,vr⟩ := mem_product.mp vm
    have proj {x y : ℝ} (h : P x = P y) : x = y := congrArg (fun p : ℝ² => p 0) h
    apply Prod.ext
    · have hL : P v.1 ∈ sec u := by rw [← h]; exact left_mem_affineSpan_pair _ _ _
      rcases cover _ (hx _ vl) hL with he|he|he|he
      · exact proj he
      all_goals have := proj he; linarith
    · have hL : P v.2 ∈ sec u := by rw [← h]; exact right_mem_affineSpan_pair _ _ _
      rcases cover _ (hx _ vr) hL with he|he|he|he
      all_goals have := proj he; first | exact this | linarith
  have hinj : Set.InjOn sec D := fun _ hx _ hy h => (data _ hy).2 _ hx h
  apply good W hw (D.image sec)
  · intro L hL
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hL
    exact (data u hu).1
  · rw [card_image_of_injOn hinj]
    exact hmany

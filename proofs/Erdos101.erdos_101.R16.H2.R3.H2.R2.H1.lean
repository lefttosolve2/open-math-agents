import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3_H2_R2
import Mathlib

/-!
Dense neighborhoods on four-point lines yield quadratically many such lines.
Triangle removal gives cubically many noncollinear triangles, each of which
admits an ordering counted by the target.

The triangle count is adapted from the R19.H1 proof by @Hankyone,
with helpers credited there to @Masselorc and @barislabs.
-/

open EuclideanGeometry
open scoped Classical

namespace OMA.E101TriangleCount

lemma eq_of_mem_line_of_ne {a b x y : ℝ²}
    (hx : x ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hy : y ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hxy : x ≠ y) :
    affineSpan ℝ ({x, y} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy

lemma collinear_mem_affineSpan_of_ne {x y z : ℝ²}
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

end OMA.E101TriangleCount

open OMA.E101TriangleCount in
private theorem triangle_count :
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 3 ≤ (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) := by
  intro δ hδ
  have hb : 0 < SimpleGraph.triangleRemovalBound δ := SimpleGraph.triangleRemovalBound_pos hδ
  refine ⟨SimpleGraph.triangleRemovalBound δ / 2, by positivity,
    ⌈(8 * δ + 8) / SimpleGraph.triangleRemovalBound δ⌉₊ + 1, ?_⟩
  intro S hN hdense
  have hfin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
    apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
    rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
    exact ⟨p, hp, q, hq, he⟩
  have hcard : ⌈δ * (S.card : ℝ) ^ 2⌉₊ ≤ hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact Nat.ceil_le.mpr hdense
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hcard
  have hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L hL => hfin.mem_toFinset.mp (hFsub hL)
  have hbig : δ * (S.card : ℝ) ^ 2 ≤ (F.card : ℝ) := by
    rw [hFcard]
    exact Nat.le_ceil _
  have key := noncollinear_triangles_of_four_point_lines S F δ hF hbig
  have hsub : ((S.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → affineSpan ℝ ({x, y} : Set ℝ²) ∈ F)) ⊆
      ((S.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))) := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.1, fun x hx y hy hxy => hF _ (hs.2.2 x hx y hy hxy)⟩
  have hmono : (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → affineSpan ℝ ({x, y} : Set ℝ²) ∈ F)).card : ℝ) ≤
      (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hFlt : (F.card : ℝ) < δ * (S.card : ℝ) ^ 2 + 1 := by
    rw [hFcard]
    exact Nat.ceil_lt_add_one (by positivity)
  have hn1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    have : 1 ≤ S.card := le_trans (Nat.le_add_left 1 _) hN
    exact_mod_cast this
  have hn2 : (8 * δ + 8) / SimpleGraph.triangleRemovalBound δ ≤ (S.card : ℝ) := by
    have h1 : (8 * δ + 8) / SimpleGraph.triangleRemovalBound δ ≤
        (⌈(8 * δ + 8) / SimpleGraph.triangleRemovalBound δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(8 * δ + 8) / SimpleGraph.triangleRemovalBound δ⌉₊ : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast le_trans (Nat.le_add_right _ 1) hN
    exact h1.trans h2
  have hn3 : 8 * δ + 8 ≤ SimpleGraph.triangleRemovalBound δ * (S.card : ℝ) := by
    rw [div_le_iff₀ hb] at hn2
    linarith
  have hsq : (1 : ℝ) ≤ (S.card : ℝ) ^ 2 := by nlinarith
  have hloss : 4 * (F.card : ℝ) ≤ SimpleGraph.triangleRemovalBound δ / 2 * (S.card : ℝ) ^ 3 := by
    have h1 : 4 * (F.card : ℝ) ≤ (4 * δ + 4) * (S.card : ℝ) ^ 2 := by nlinarith
    have h2 : (4 * δ + 4) * (S.card : ℝ) ^ 2 ≤
        (SimpleGraph.triangleRemovalBound δ / 2 * (S.card : ℝ)) * (S.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    calc 4 * (F.card : ℝ) ≤ (4 * δ + 4) * (S.card : ℝ) ^ 2 := h1
      _ ≤ (SimpleGraph.triangleRemovalBound δ / 2 * (S.card : ℝ)) * (S.card : ℝ) ^ 2 := h2
      _ = SimpleGraph.triangleRemovalBound δ / 2 * (S.card : ℝ) ^ 3 := by ring
  linarith


private lemma filter_mem_line_card_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hnc : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hL.2
  have hcoe : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [← hcoe, Set.ncard_coe_finset] at hnc
  exact hnc


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R2.H1 := by
  intro t ht
  obtain ⟨d, hd, M, count⟩ := triangle_count (t ^ 2 / 16) (by positivity)
  refine ⟨d, hd, M, ?_⟩
  intro S hS _ dense
  have finiteLines : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
    apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
    rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
    exact ⟨p, hp, q, hq, he⟩
  let L4 : Finset (AffineSubspace ℝ ℝ²) := finiteLines.toFinset
  have hL4_card : (L4.card : ℝ) = ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
    have h := Set.ncard_eq_toFinset_card (linesWithPointsFor 4 (S : Set ℝ²)) finiteLines
    exact_mod_cast h.symm
  let E : Finset (ℝ² × ℝ²) :=
    (S ×ˢ S).filter (fun e => e.1 ≠ e.2 ∧ line[ℝ, e.1, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let N : ℝ² → Finset ℝ² := fun b =>
    S.filter (fun a => a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hsum_N : ∑ b ∈ S, (N b).card = E.card := by
    have h1 : E.card = ∑ b ∈ S, (E.filter (fun e => e.2 = b)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, E, Finset.mem_product]
        constructor
        · rintro ⟨⟨ha, hb⟩, hne, hL⟩; exact ⟨b, hb, ⟨⟨ha, hb⟩, hne, hL⟩, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      · intro b1 _ b2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro e he1 he2
        exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
    rw [h1]
    refine Finset.sum_congr rfl fun b hb => ?_
    have heq : E.filter (fun e => e.2 = b) = (N b).image (fun a => (a, b)) := by
      ext ⟨a, b'⟩
      simp only [Finset.mem_filter, E, Finset.mem_product, N, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, _⟩, hne, hL⟩, rfl⟩; exact ⟨a, ⟨ha, hne, hL⟩, rfl, rfl⟩
      · rintro ⟨x, ⟨hx, hne, hL⟩, rfl, rfl⟩; exact ⟨⟨⟨hx, hb⟩, hne, hL⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]

  let B := S.filter (fun b => t * (S.card : ℝ) < (N b).card)
  change t * (S.card : ℝ) < B.card at dense
  have lower : (t * S.card) * (t * S.card) ≤ (E.card : ℝ) := calc
    _ ≤ (B.card : ℝ) * (t * S.card) := mul_le_mul_of_nonneg_right dense.le (by positivity)
    _ = ∑ _b ∈ B, t * S.card := by simp
    _ ≤ ∑ b ∈ B, ((N b).card : ℝ) := Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2.le
    _ ≤ ∑ b ∈ S, ((N b).card : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by exact_mod_cast hsum_N
  let f := fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2]
  have upper : E.card ≤ 16 * L4.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := f)
    · exact fun e he => finiteLines.mem_toFinset.mpr (Finset.mem_filter.mp he).2.2
    intro L hL
    let P := S.filter (fun p => p ∈ L)
    have hP : P.card = 4 := filter_mem_line_card_eq_four (finiteLines.mem_toFinset.mp hL)
    have sub : E.filter (fun e => f e = L) ⊆ P ×ˢ P := by
      intro e he
      have heE : e ∈ E := (Finset.mem_filter.mp he).1
      have heL : f e = L := (Finset.mem_filter.mp he).2
      have hp : e ∈ S ×ˢ S := (Finset.mem_filter.mp heE).1
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, heL ▸ left_mem_affineSpan_pair ℝ e.1 e.2⟩,
        Finset.mem_filter.mpr ⟨hb, heL ▸ right_mem_affineSpan_pair ℝ e.1 e.2⟩⟩
    simpa [Finset.card_product, hP] using Finset.card_le_card sub
  have upperR : (E.card : ℝ) ≤ 16 * (L4.card : ℝ) := by exact_mod_cast upper
  rw [hL4_card] at upperR
  have many := count S hS (by nlinarith)
  apply many.trans
  apply Nat.cast_le.mpr
  let triples := (S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² =>
      let (a, b, c) := q
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c] ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c, a] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  change _ ≤ triples.card
  let forget := fun q : ℝ² × ℝ² × ℝ² => ({q.1, q.2.1, q.2.2} : Finset ℝ²)
  apply le_trans _ (Finset.card_image_le (s := triples) (f := forget))
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hs, nc, sides⟩ := Finset.mem_filter.mp hs
  obtain ⟨sub, hc⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
  have ha : a ∈ ({a,b,c} : Finset _) := by simp
  have hb : b ∈ ({a,b,c} : Finset _) := by simp
  have hc : c ∈ ({a,b,c} : Finset _) := by simp
  refine Finset.mem_image.mpr ⟨(a,b,c), Finset.mem_filter.mpr ⟨?_, hab, hbc, hac.symm, ?_,
    sides _ ha _ hb hab, sides _ hb _ hc hbc, sides _ hc _ ha hac.symm⟩, rfl⟩
  · exact Finset.mem_product.mpr ⟨sub ha, Finset.mem_product.mpr ⟨sub hb, sub hc⟩⟩
  · intro eq
    have onLine : a ∈ line[ℝ,b,c] := eq ▸ left_mem_affineSpan_pair ℝ a b
    exact nc (by simpa using collinear_insert_of_mem_affineSpan_pair onLine)

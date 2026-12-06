import OMAStatements.S_mo_203075
import Mathlib

/-!
# Proof for mo-203075: Inscribed ball in a full-dimensional convex hull

We prove the two claims for any set `V` in `EuclideanSpace ℝ (Fin d)` whose convex hull
has positive Lebesgue measure:
1. Since proper affine subspaces have measure zero, `affineSpan ℝ V = ⊤`, so `V`
   contains a subset forming an `AffineBasis` of the ambient space.
2. For any finite `AffineBasis b` with `range b ⊆ V`, the barycentric coordinates of its
   centroid all equal `(Fintype.card ι : ℝ)⁻¹`. By the operator norm bound on the linear
   parts of the coordinate maps, every point in the closed ball of radius `simplexRadius b`
   around the centroid has nonnegative barycentric coordinates summing to `1`, and thus
   lies in `convexHull ℝ (range b) ⊆ convexHull ℝ V`.
-/

namespace OMA.P_mo_203075

open Set MeasureTheory
open scoped BigOperators

private lemma affineSpan_eq_top_of_pos_volume {d : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))}
    (hvol : 0 < volume (convexHull ℝ V)) :
    affineSpan ℝ V = ⊤ := by
  have hsub : convexHull ℝ V ⊆ (affineSpan ℝ V : Set (EuclideanSpace ℝ (Fin d))) :=
    convexHull_min (subset_affineSpan ℝ V) (affineSpan ℝ V).convex
  have hvol_aff : 0 < volume (affineSpan ℝ V : Set (EuclideanSpace ℝ (Fin d))) :=
    hvol.trans_le (measure_mono hsub)
  have hne : (affineSpan ℝ V : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hvol_aff
    exact lt_irrefl _ hvol_aff
  obtain ⟨p, hp⟩ := hne
  have hdir : (affineSpan ℝ V).direction = ⊤ := by
    by_contra hne_dir
    have hzero : volume ((affineSpan ℝ V).direction : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
      MeasureTheory.Measure.addHaar_submodule volume (affineSpan ℝ V).direction hne_dir
    have hpre : (affineSpan ℝ V : Set (EuclideanSpace ℝ (Fin d))) =
        (fun x => (-p) + x) ⁻¹'
          ((affineSpan ℝ V).direction : Set (EuclideanSpace ℝ (Fin d))) := by
      ext x
      simp only [Set.mem_preimage, SetLike.mem_coe]
      constructor
      · intro hx
        have hv : x -ᵥ p ∈ (affineSpan ℝ V).direction :=
          AffineSubspace.vsub_mem_direction hx hp
        simpa [vsub_eq_sub, sub_eq_neg_add, add_comm] using hv
      · intro hv
        have hv' : x -ᵥ p ∈ (affineSpan ℝ V).direction := by
          simpa [vsub_eq_sub, sub_eq_neg_add, add_comm] using hv
        have hmem := AffineSubspace.vadd_mem_of_mem_direction hv' hp
        simpa [vsub_vadd] using hmem
    rw [hpre, measure_preimage_add] at hvol_aff
    rw [hzero] at hvol_aff
    exact lt_irrefl _ hvol_aff
  rw [eq_top_iff]
  intro x _
  have hx : x -ᵥ p ∈ (affineSpan ℝ V).direction := by
    rw [hdir]
    trivial
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hx hp
  simpa [vsub_vadd] using hmem

private lemma exists_basis_subset_of_affineSpan_eq_top {d : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin d))}
    (hspan : affineSpan ℝ V = ⊤) :
    ∃ s : Set (EuclideanSpace ℝ (Fin d)), s ⊆ V ∧
      ∃ b : AffineBasis s ℝ (EuclideanSpace ℝ (Fin d)), ⇑b = Subtype.val := by
  obtain ⟨s, hsV, hs_span, hs_indep⟩ :=
    exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin d)) V
  have htot : affineSpan ℝ (Set.range (Subtype.val : s → EuclideanSpace ℝ (Fin d))) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hs_span.trans hspan
  refine ⟨s, hsV, ⟨Subtype.val, hs_indep, htot⟩, rfl⟩

private lemma nonempty_of_affineBasis {d : ℕ} {ι : Type*}
    (b : AffineBasis ι ℝ (EuclideanSpace ℝ (Fin d))) :
    Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  have hle : affineSpan ℝ (Set.range b) ≤ ⊥ :=
    affineSpan_le.mpr (by rw [Set.range_eq_empty]; exact Set.empty_subset _)
  have hmem : (0 : EuclideanSpace ℝ (Fin d)) ∈
      (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
    hle (b.tot ▸ trivial)
  exact Set.notMem_empty _ hmem

private lemma coord_centroid {d : ℕ} {ι : Type*} [Fintype ι]
    (b : AffineBasis ι ℝ (EuclideanSpace ℝ (Fin d))) (i : ι) :
    b.coord i (Finset.univ.centroid ℝ b) = (Fintype.card ι : ℝ)⁻¹ := by
  have : Nonempty ι := nonempty_of_affineBasis b
  have hsum : ∑ j : ι, Finset.centroidWeights ℝ (Finset.univ : Finset ι) j = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ Finset.univ_nonempty
  have hc_lin : Finset.univ.centroid ℝ b =
      ∑ j : ι, Finset.centroidWeights ℝ (Finset.univ : Finset ι) j • b j := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hsum]
  have hmap (v : EuclideanSpace ℝ (Fin d)) :
      b.coord i v = (b.coord i).linear v + b.coord i 0 := by
    simpa [vadd_eq_add, add_zero] using (b.coord i).map_vadd 0 v
  rw [hc_lin, hmap, map_sum]
  simp only [map_smul, smul_eq_mul]
  calc
    (∑ j : ι, Finset.centroidWeights ℝ (Finset.univ : Finset ι) j * (b.coord i).linear (b j)) +
        b.coord i 0
        = (∑ j : ι, Finset.centroidWeights ℝ (Finset.univ : Finset ι) j *
            (b.coord i).linear (b j)) +
            ∑ j : ι, Finset.centroidWeights ℝ (Finset.univ : Finset ι) j * b.coord i 0 := by
          rw [← Finset.sum_mul, hsum, one_mul]
    _ = ∑ j : ι, Finset.centroidWeights ℝ (Finset.univ : Finset ι) j *
          ((b.coord i).linear (b j) + b.coord i 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
    _ = ∑ j : ι, Finset.centroidWeights ℝ (Finset.univ : Finset ι) j * b.coord i (b j) := by
          refine Finset.sum_congr rfl (fun j _ => by rw [← hmap (b j)])
    _ = (Fintype.card ι : ℝ)⁻¹ := by
          classical
          simp [Finset.centroidWeights_apply, b.coord_apply]

end OMA.P_mo_203075

theorem OMA.solution : type_of% @OMA.S_mo_203075.main := by
  intro d V hvol
  have hspan : affineSpan ℝ V = ⊤ := OMA.P_mo_203075.affineSpan_eq_top_of_pos_volume hvol
  refine ⟨OMA.P_mo_203075.exists_basis_subset_of_affineSpan_eq_top hspan, ?_⟩
  intro ι _ b hbV
  have : Nonempty ι := OMA.P_mo_203075.nonempty_of_affineBasis b
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_nonneg : 0 ≤ ∑ i : ι, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hden_pos :
      0 < (Fintype.card ι : ℝ) *
        (1 + ∑ i : ι, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖) := by
    positivity
  have hrad_pos : 0 < OMA.S_mo_203075.simplexRadius b := by
    unfold OMA.S_mo_203075.simplexRadius
    exact inv_pos.mpr hden_pos
  refine ⟨hrad_pos, ?_⟩
  intro x hx
  let c := Finset.univ.centroid ℝ b
  have hdist : ‖x - c‖ ≤ OMA.S_mo_203075.simplexRadius b := by
    simpa [c, dist_eq_norm] using Metric.mem_closedBall.mp hx
  have hcoord_nonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ b.coord i x := by
    intro i _
    let L := LinearMap.toContinuousLinearMap (b.coord i).linear
    have hdiff : b.coord i x - b.coord i c = L (x - c) := by
      have hv := (b.coord i).map_vadd c (x - c)
      have hv' : b.coord i x = (b.coord i).linear (x - c) + b.coord i c := by
        simpa [vadd_eq_add, sub_add_cancel] using hv
      change b.coord i x - b.coord i c = (b.coord i).linear (x - c)
      linarith
    have hnorm : |b.coord i x - b.coord i c| ≤ ‖L‖ * ‖x - c‖ := by
      rw [hdiff]
      exact L.le_opNorm (x - c)
    have hL_le :
        ‖L‖ ≤ 1 + ∑ j : ι, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖ := by
      have hsingle :
          ‖L‖ ≤ ∑ j : ι, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖ :=
        Finset.single_le_sum
          (f := fun j : ι => ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      linarith
    have hprod : ‖L‖ * ‖x - c‖ ≤ (Fintype.card ι : ℝ)⁻¹ := by
      calc
        ‖L‖ * ‖x - c‖
            ≤ ‖L‖ * OMA.S_mo_203075.simplexRadius b :=
              mul_le_mul_of_nonneg_left hdist (norm_nonneg L)
        _ ≤ (1 + ∑ j : ι, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖) *
              OMA.S_mo_203075.simplexRadius b :=
              mul_le_mul_of_nonneg_right hL_le hrad_pos.le
        _ = (Fintype.card ι : ℝ)⁻¹ := by
              unfold OMA.S_mo_203075.simplexRadius
              have h1 :
                  1 + ∑ j : ι, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖ ≠ 0 := by
                linarith
              field_simp [h1]
    have hc_val : b.coord i c = (Fintype.card ι : ℝ)⁻¹ := OMA.P_mo_203075.coord_centroid b i
    have hneg := (abs_le.mp hnorm).1
    linarith
  have hsum_pos : 0 < ∑ i ∈ (Finset.univ : Finset ι), b.coord i x := by
    rw [b.sum_coord_apply_eq_one x]
    norm_num
  have hcm : (Finset.univ : Finset ι).centerMass (fun i => b.coord i x) b = x := by
    rw [Finset.centerMass, b.sum_coord_apply_eq_one x, inv_one, one_smul]
    exact (Finset.affineCombination_eq_linear_combination Finset.univ b
      (fun i => b.coord i x) (b.sum_coord_apply_eq_one x)).symm.trans
      (b.affineCombination_coord_eq_self x)
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull Finset.univ hcoord_nonneg hsum_pos
    (fun i _ => hbV ⟨i, rfl⟩)

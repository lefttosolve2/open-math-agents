import OMAStatements.S_mo_203075
import Mathlib

open Set MeasureTheory OMA.S_mo_203075 in
theorem OMA.solution : type_of% @OMA.S_mo_203075.main := by
  intro d V hV
  constructor
  · have hspan : affineSpan ℝ V = ⊤ := by
      by_contra hne
      have h0 := Measure.addHaar_affineSubspace (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (affineSpan ℝ V) hne
      have hsub : convexHull ℝ V ⊆ (affineSpan ℝ V : Set (EuclideanSpace ℝ (Fin d))) :=
        convexHull_subset_affineSpan V
      have := measure_mono (μ := volume) hsub
      rw [h0] at this
      exact absurd (le_antisymm this zero_le) hV.ne'
    obtain ⟨t, hts, htspan, hind⟩ := exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin d)) V
    refine ⟨t, hts, ⟨(↑), hind, by rw [Subtype.range_coe, htspan, hspan]⟩, rfl⟩
  · intro ι _ b hb
    have hne : Nonempty ι := b.nonempty
    set N : ℝ := (Fintype.card ι : ℝ) with hN
    have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
    set L : ι → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
      fun i => LinearMap.toContinuousLinearMap (b.coord i).linear with hL
    set SN : ℝ := ∑ i, ‖L i‖ with hSN
    have hSNn : 0 ≤ SN := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have hr : simplexRadius b = (N * (1 + SN))⁻¹ := rfl
    have hrpos : 0 < simplexRadius b := by rw [hr]; positivity
    refine ⟨hrpos, ?_⟩
    intro x hx
    rw [Metric.mem_closedBall] at hx
    set c := Finset.univ.centroid ℝ b with hc
    have hcoord : ∀ i, 0 ≤ b.coord i x := by
      intro i
      have h1 : b.coord i x = L i (x - c) + b.coord i c := by
        simp only [hL, LinearMap.coe_toContinuousLinearMap']
        rw [← vsub_eq_sub, AffineMap.linearMap_vsub, vsub_eq_sub]
        ring
      have h2 : b.coord i c = N⁻¹ := by
        rw [hc, b.coord_apply_centroid (Finset.mem_univ i), Finset.card_univ]
      have h3 : |L i (x - c)| ≤ ‖L i‖ * simplexRadius b := by
        have := (L i).le_opNorm (x - c)
        rw [Real.norm_eq_abs, ← dist_eq_norm] at this
        exact this.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      have h4 : ‖L i‖ ≤ SN :=
        Finset.single_le_sum (f := fun j => ‖L j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      have h5 : ‖L i‖ * simplexRadius b ≤ N⁻¹ := by
        rw [hr, mul_inv, ← mul_assoc]
        have hpos : 0 < 1 + SN := by linarith
        calc ‖L i‖ * N⁻¹ * (1 + SN)⁻¹ = N⁻¹ * (‖L i‖ / (1 + SN)) := by ring
          _ ≤ N⁻¹ * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one hpos]; linarith
          _ = N⁻¹ := mul_one _
      rw [h1, h2]
      have := neg_abs_le (L i (x - c))
      linarith
    have hx' : x = ∑ i, b.coord i x • b i := (b.linear_combination_coord_eq_self x).symm
    rw [hx']
    exact (convex_convexHull ℝ V).sum_mem (fun i _ => hcoord i) (b.sum_coord_apply_eq_one x)
      (fun i _ => subset_convexHull ℝ V (hb (mem_range_self i)))

import OMAStatements.S_mo_203075
import Mathlib

/-!
Part 1: the convex hull has positive volume, so the affine span of V is the whole space
(a proper affine subspace is Lebesgue-null); an affinely independent spanning subset of V
gives the affine basis. Part 2: at the centroid every barycentric coordinate is 1/n, and a
coordinate moves by at most its operator norm times the distance, so on the closed ball of
the given radius all coordinates stay nonnegative, i.e. the ball lies in the simplex.
-/

theorem OMA.solution : type_of% @OMA.S_mo_203075.main := by
  intro d V hV
  refine ⟨?_, ?_⟩
  · have htop : affineSpan ℝ V = ⊤ := by
      by_contra hne
      have h0 := MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume
        (affineSpan ℝ V) hne
      have h1 := MeasureTheory.measure_mono_null (convexHull_subset_affineSpan (𝕜 := ℝ) V) h0
      rw [h1] at hV
      exact lt_irrefl _ hV
    obtain ⟨t, htV, hspan, hind⟩ := exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin d)) V
    exact ⟨t, htV, ⟨Subtype.val, hind, by rw [Subtype.range_coe, hspan, htop]⟩, rfl⟩
  · intro ι _ b hb
    have hne : Nonempty ι := b.nonempty
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hS : 0 ≤ ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ :=
      Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have h1S : (1 + ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖) ≠ 0 := by
      linarith
    have hr : OMA.S_mo_203075.simplexRadius b = ((Fintype.card ι : ℝ) *
        (1 + ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖))⁻¹ := rfl
    have hrpos : 0 < ((Fintype.card ι : ℝ) *
        (1 + ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖))⁻¹ :=
      inv_pos.mpr (mul_pos hn (by linarith))
    have hkey : (1 + ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖) *
        ((Fintype.card ι : ℝ) *
        (1 + ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖))⁻¹ =
        (Fintype.card ι : ℝ)⁻¹ := by
      rw [mul_inv]
      linear_combination (Fintype.card ι : ℝ)⁻¹ * mul_inv_cancel₀ h1S
    rw [hr]
    refine ⟨hrpos, ?_⟩
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    apply convexHull_mono hb
    rw [b.convexHull_eq_nonneg_coord]
    show ∀ i, 0 ≤ b.coord i x
    intro i
    have hc : b.coord i (Finset.univ.centroid ℝ b) = (Fintype.card ι : ℝ)⁻¹ := by
      rw [b.coord_apply_centroid (Finset.mem_univ i), Finset.card_univ]
    have hlin : b.coord i x - b.coord i (Finset.univ.centroid ℝ b) =
        (b.coord i).linear (x - Finset.univ.centroid ℝ b) := by
      rw [← vsub_eq_sub x (Finset.univ.centroid ℝ b), AffineMap.linearMap_vsub, vsub_eq_sub]
    have hle : ‖(b.coord i).linear (x - Finset.univ.centroid ℝ b)‖ ≤
        ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ *
          ‖x - Finset.univ.centroid ℝ b‖ :=
      (LinearMap.toContinuousLinearMap (b.coord i).linear).le_opNorm _
    have hNS : ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ ≤
        ∑ j, ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖ :=
      Finset.single_le_sum (f := fun j => ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    have hm := mul_le_mul hNS hx (norm_nonneg _) hS
    rw [Real.norm_eq_abs] at hle
    have hab := neg_abs_le ((b.coord i).linear (x - Finset.univ.centroid ℝ b))
    linarith

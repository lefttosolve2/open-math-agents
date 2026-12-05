import OMAStatements.S_mo_420697
import Mathlib

open Metric NormedSpace Set
open scoped ContDiff InnerProductSpace Manifold

namespace OMA.S_mo_420697

theorem radialExtension_eq {n : ℕ} (g : SphereDiffeomorph n) (x : E n) (w : Sphere n)
    (hx : x ≠ 0) (h : normalize x = (w : E n)) : radialExtension g x = (g w : E n) := by
  unfold radialExtension
  rw [dif_neg hx]
  have hsub : (⟨normalize x, mem_sphere_zero_iff_norm.mpr (norm_normalize hx)⟩ : Sphere n) = w :=
    Subtype.ext h
  rw [hsub]

/-- The monotonicity hypothesis forces the diffeomorphism to be the identity. -/
theorem g_eq_id {n : ℕ} (g : SphereDiffeomorph n) (hg : MonotoneRadialExtension g)
    (u : Sphere n) : (g u : E n) = (u : E n) := by
  obtain ⟨w, hw⟩ := g.toEquiv.surjective u
  have hu1 : ‖(u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hw1 : ‖(w : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hgu1 : ‖(g u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp (g u).2
  have hgw : (g w : E n) = (u : E n) := congrArg Subtype.val hw
  have hu0 : (u : E n) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu1
    exact zero_ne_one hu1
  have key : ∀ s : ℝ, 0 < s →
      0 ≤ ⟪(g u : E n) - (u : E n), (u : E n) - s • (w : E n)⟫_ℝ := by
    intro s hs
    by_cases hv : (u : E n) - s • (w : E n) = 0
    · rw [hv, inner_zero_right]
    · have hx : s • (w : E n) ≠ 0 := by
        intro h0
        have h00 : ‖s • (w : E n)‖ = 0 := by rw [h0, norm_zero]
        rw [norm_smul, hw1, Real.norm_eq_abs, abs_of_pos hs] at h00
        linarith
      have hm := hg (s • (w : E n)) hx ((u : E n) - s • (w : E n)) hv
      have h0mem : (0 : ℝ) ∈ {t : ℝ | s • (w : E n) + t • ((u : E n) - s • (w : E n)) ≠ 0} := by
        simp only [Set.mem_setOf_eq, zero_smul, add_zero]
        exact hx
      have h1mem : (1 : ℝ) ∈ {t : ℝ | s • (w : E n) + t • ((u : E n) - s • (w : E n)) ≠ 0} := by
        simp only [Set.mem_setOf_eq, one_smul, add_sub_cancel]
        exact hu0
      have h01 := hm h0mem h1mem zero_le_one
      simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h01
      rw [radialExtension_eq g (s • (w : E n)) w hx
            (by rw [normalize_smul_of_pos hs, normalize_eq_self_of_norm_eq_one hw1]),
          radialExtension_eq g (u : E n) u hu0 (normalize_eq_self_of_norm_eq_one hu1), hgw] at h01
      rw [inner_sub_left]
      linarith
  have ha : ⟪(g u : E n), (u : E n)⟫_ℝ ≤ 1 := by
    have h := real_inner_le_norm (g u : E n) (u : E n)
    rw [hgu1, hu1] at h
    linarith
  have huu : ⟪(u : E n), (u : E n)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu1]
    norm_num
  have hb : |⟪(g u : E n) - (u : E n), (w : E n)⟫_ℝ| ≤ 2 := by
    have h1 := abs_real_inner_le_norm ((g u : E n) - (u : E n)) (w : E n)
    have h2 : ‖(g u : E n) - (u : E n)‖ ≤ 2 := by
      have h := norm_sub_le (g u : E n) (u : E n)
      rw [hgu1, hu1] at h
      linarith
    rw [hw1, mul_one] at h1
    linarith
  have ha1 : 1 ≤ ⟪(g u : E n), (u : E n)⟫_ℝ := by
    by_contra hlt
    push_neg at hlt
    have hs : 0 < (1 - ⟪(g u : E n), (u : E n)⟫_ℝ) / 4 := by linarith
    have hk := key _ hs
    rw [inner_sub_right, inner_smul_right, inner_sub_left, huu] at hk
    have hb2 := abs_le.mp hb
    nlinarith [hb2.1, hb2.2, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ⟪(g u : E n), (u : E n)⟫_ℝ)
      (by linarith : (0 : ℝ) ≤ ⟪(g u : E n) - (u : E n), (w : E n)⟫_ℝ + 2)]
  exact (inner_eq_one_iff_of_norm_eq_one hgu1 hu1).mp (le_antisymm ha ha1)

end OMA.S_mo_420697

open OMA.S_mo_420697
theorem OMA.solution : type_of% @OMA.S_mo_420697.main := by
  intro n g hg
  have hid : ∀ u : Sphere n, (g u : E n) = (u : E n) := g_eq_id g hg
  refine ⟨closedBall (0 : E n) 1, isCompact_closedBall _ _, convex_closedBall _ _, ?_, ?_⟩
  · rw [interior_closedBall (0 : E n) one_ne_zero]
    exact mem_ball_self one_pos
  · intro v
    have hv1 : ‖(v : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    refine ⟨(v : E n), ?_, ?_⟩
    · rw [frontier_closedBall (0 : E n) one_ne_zero]
      ext p
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, positiveRay, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hp, t, ht, rfl⟩
        have ht1 : ‖t • (v : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp hp
        rw [norm_smul, hv1, Real.norm_eq_abs, abs_of_pos ht, mul_one] at ht1
        rw [ht1, one_smul]
      · intro hp
        rw [hp]
        exact ⟨v.2, 1, one_pos, (one_smul _ _).symm⟩
    · ext u
      have hu1 : ‖(u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        have h1 := h (u : E n) (by rw [mem_closedBall_zero_iff, hu1])
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu1] at h1
        have h2 := real_inner_le_norm (u : E n) (v : E n)
        rw [hu1, hv1] at h2
        have h3 : ⟪(u : E n), (v : E n)⟫_ℝ = 1 := by linarith
        apply Subtype.ext
        rw [hid v]
        exact (inner_eq_one_iff_of_norm_eq_one hu1 hv1).mp h3
      · intro h z hz
        have huv : (u : E n) = (v : E n) := by rw [h, hid v]
        rw [huv, inner_sub_right, real_inner_self_eq_norm_sq, hv1]
        have h2 := real_inner_le_norm (v : E n) z
        rw [hv1] at h2
        have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
        linarith

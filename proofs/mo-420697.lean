import OMAStatements.S_mo_420697
import Mathlib

open Metric NormedSpace Set
open scoped InnerProductSpace

namespace OMA.P_mo_420697

open OMA.S_mo_420697

theorem eq_of_inner_ge {n : ℕ} {a w : E n} (ha : ‖a‖ = 1) (hw : ‖w‖ = 1)
    (h : 1 ≤ ⟪a, w⟫_ℝ) : a = w := by
  have := norm_sub_sq_real a w
  rw [ha, hw] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a - w)]))

theorem radial_apply {n : ℕ} (g : SphereDiffeomorph n) (x : E n) (hx : x ≠ 0) :
    radialExtension g x =
      (g ⟨normalize x, mem_sphere_zero_iff_norm.mpr (norm_normalize hx)⟩ : E n) := by
  rw [radialExtension, dif_neg hx]

theorem radial_sph {n : ℕ} (g : SphereDiffeomorph n) (w : Sphere n) :
    radialExtension g w = (g w : E n) := by
  rw [radial_apply g _ (ne_zero_of_mem_unit_sphere w)]
  congr 2
  exact Subtype.ext (normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere w))

theorem g_id {n : ℕ} (g : SphereDiffeomorph n) (hg : MonotoneRadialExtension g)
    (v : Sphere n) : g v = v := by
  have hv1 := norm_eq_of_mem_sphere v
  have hv0 := ne_zero_of_mem_unit_sphere v
  obtain ⟨v0, hgv0⟩ : ∃ v0, g v0 = v := g.surjective v
  have hn01 := norm_eq_of_mem_sphere v0
  have hnz0 := ne_zero_of_mem_unit_sphere v0
  have hgv1 := norm_eq_of_mem_sphere (g v)
  by_cases hneg : (v0 : E n) = -(v : E n)
  · have e1 : (v : E n) + (-2 : ℝ) • (v : E n) = v0 := by rw [hneg]; module
    have key := hg (v : E n) hv0 (v : E n) hv0
      (show (v : E n) + (-2 : ℝ) • (v : E n) ≠ 0 by rw [e1]; exact hnz0)
      (show (v : E n) + (0 : ℝ) • (v : E n) ≠ 0 by simpa using hv0) (by norm_num)
    simp only [e1, zero_smul, add_zero, radial_sph, hgv0, real_inner_self_eq_norm_sq, hv1] at key
    exact Subtype.ext (eq_of_inner_ge hgv1 hv1 (by simpa using key))
  · have hsum : (v0 : E n) + (v : E n) ≠ 0 := fun h => hneg (eq_neg_of_add_eq_zero_left h)
    have key := hg (v0 : E n) hnz0 (v : E n) hv0
      (show (v0 : E n) + (0 : ℝ) • (v : E n) ≠ 0 by simpa using hnz0)
      (show (v0 : E n) + (1 : ℝ) • (v : E n) ≠ 0 by simpa using hsum) (by norm_num)
    simp only [zero_smul, add_zero, one_smul, radial_sph, hgv0, real_inner_self_eq_norm_sq,
      hv1] at key
    rw [radial_apply g _ hsum] at key
    have hgu : g ⟨normalize ((v0 : E n) + (v : E n)),
        mem_sphere_zero_iff_norm.mpr (norm_normalize hsum)⟩ = v :=
      Subtype.ext (eq_of_inner_ge (norm_eq_of_mem_sphere _) hv1 (by simpa using key))
    have hc : normalize ((v0 : E n) + (v : E n)) = (v0 : E n) :=
      congrArg Subtype.val (g.injective (hgu.trans hgv0.symm))
    have hsm := norm_smul_normalize ((v0 : E n) + (v : E n))
    rw [hc] at hsm
    have hvv : (v : E n) = (‖(v0 : E n) + (v : E n)‖ - 1) • (v0 : E n) := by
      rw [sub_smul, one_smul, hsm]; abel
    have hnorm := congrArg norm hvv
    rw [norm_smul, hn01, hv1, Real.norm_eq_abs, mul_one] at hnorm
    have hcpos := norm_pos_iff.mpr hsum
    have hc2 : ‖(v0 : E n) + (v : E n)‖ = 2 := by
      rcases abs_eq zero_le_one |>.mp hnorm.symm with h | h <;> linarith
    have hvv0 : v = v0 := Subtype.ext (by rw [hvv, hc2]; norm_num)
    exact (congrArg g hvv0).trans hgv0

end OMA.P_mo_420697

open Metric NormedSpace Set OMA.S_mo_420697 in
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_420697.main := by
  intro n g hg
  have hid := OMA.P_mo_420697.g_id g hg
  refine ⟨closedBall (0 : E n) 1, isCompact_closedBall _ _, convex_closedBall _ _, ?_, ?_⟩
  · simp [interior_closedBall]
  · intro v
    have hv1 := norm_eq_of_mem_sphere v
    refine ⟨(v : E n), ?_, ?_⟩
    · rw [frontier_closedBall _ one_ne_zero]
      ext p
      simp only [mem_inter_iff, mem_sphere_zero_iff_norm, positiveRay, mem_setOf_eq,
        mem_singleton_iff]
      constructor
      · rintro ⟨hp, t, ht, rfl⟩
        rw [norm_smul, hv1, Real.norm_eq_abs, abs_of_pos ht, mul_one] at hp
        rw [hp, one_smul]
      · rintro rfl
        exact ⟨hv1, 1, one_pos, (one_smul _ _).symm⟩
    · rw [hid v]
      ext u
      simp only [mem_setOf_eq, mem_singleton_iff, mem_closedBall, dist_zero_right]
      have hu1 := norm_eq_of_mem_sphere u
      constructor
      · intro h
        have := h (u : E n) hu1.le
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu1] at this
        exact Subtype.ext (OMA.P_mo_420697.eq_of_inner_ge hu1 hv1 (by linarith))
      · rintro rfl z hz
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hv1]
        have := real_inner_le_norm (u : E n) z
        rw [hv1] at this
        nlinarith

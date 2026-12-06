import OMAStatements.S_mo_420697
import Mathlib

/-!
# Proof of mo-420697

The hypothesis `MonotoneRadialExtension g` (non-decreasingness of
`t ↦ ⟪radialExtension g (x + t • v), v⟫_ℝ` on `{t | x + t • v ≠ 0}` for all
`x ≠ 0` and `v ≠ 0`) forces `g` to be the identity on `Sphere n`. Indeed:

1. For any `u, w : Sphere n` and `0 < ε < 1`, setting `x = ε • u` and `v = w - ε • u`
   (nonzero because `‖x‖ = ε < 1 = ‖w‖`), monotonicity between `t = 0` and `t = 1`
   gives `⟪g u, w - ε • u⟫_ℝ ≤ ⟪g w, w - ε • u⟫_ℝ`. Letting `ε → 0⁺` yields
   `⟪g u, w⟫_ℝ ≤ ⟪g w, w⟫_ℝ` for all `u, w : Sphere n`.
2. Swapping `u` and `w` and substituting `w = g.symm u` (from the diffeomorphism inverse)
   yields `1 = ⟪u, u⟫_ℝ ≤ ⟪g u, u⟫_ℝ`, whence `‖(g u : E n) - u‖² ≤ 0`, so `g u = u`.
3. Taking `C = closedBall (0 : E n) 1`, compactness, convexity, `(0 : E n) ∈ interior C`,
   and `HasPrescribedNormals g C` follow directly from Cauchy–Schwarz and standard
   properties of `closedBall` and `sphere`.
-/

open Metric NormedSpace Set
open scoped InnerProductSpace

namespace OMA_mo_420697

private lemma radialExtension_smul_pos {n : ℕ}
    (g : OMA.S_mo_420697.SphereDiffeomorph n)
    (u : OMA.S_mo_420697.Sphere n) {c : ℝ} (hc : 0 < c) :
    OMA.S_mo_420697.radialExtension g (c • (u : OMA.S_mo_420697.E n)) =
      (g u : OMA.S_mo_420697.E n) := by
  have hu_norm : ‖(u : OMA.S_mo_420697.E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hne : c • (u : OMA.S_mo_420697.E n) ≠ 0 := by
    intro h
    have hn : ‖c • (u : OMA.S_mo_420697.E n)‖ = 0 := by rw [h, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg hc.le, hu_norm, mul_one] at hn
    linarith
  simp only [OMA.S_mo_420697.radialExtension, dif_neg hne]
  have hnorm : (⟨NormedSpace.normalize (c • (u : OMA.S_mo_420697.E n)),
      mem_sphere_zero_iff_norm.mpr (norm_normalize hne)⟩ : OMA.S_mo_420697.Sphere n) = u := by
    ext1
    change ‖c • (u : OMA.S_mo_420697.E n)‖⁻¹ • (c • (u : OMA.S_mo_420697.E n)) =
      (u : OMA.S_mo_420697.E n)
    rw [norm_smul, Real.norm_of_nonneg hc.le, hu_norm, mul_one, smul_smul, inv_mul_cancel₀ hc.ne',
      one_smul]
  rw [hnorm]

private lemma radialExtension_sphere {n : ℕ}
    (g : OMA.S_mo_420697.SphereDiffeomorph n)
    (u : OMA.S_mo_420697.Sphere n) :
    OMA.S_mo_420697.radialExtension g (u : OMA.S_mo_420697.E n) =
      (g u : OMA.S_mo_420697.E n) := by
  simpa using radialExtension_smul_pos g u zero_lt_one

private lemma inner_eq_one_imp_eq {n : ℕ} {x y : OMA.S_mo_420697.E n}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : 1 ≤ ⟪x, y⟫_ℝ) : x = y := by
  have hsq : ‖x - y‖ ^ 2 ≤ 0 := by
    rw [@norm_sub_sq_real, hx, hy]
    linarith
  have h0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

private lemma monotone_forces_id {n : ℕ}
    (g : OMA.S_mo_420697.SphereDiffeomorph n)
    (hmono : OMA.S_mo_420697.MonotoneRadialExtension g) :
    ∀ u : OMA.S_mo_420697.Sphere n, g u = u := by
  have hineq : ∀ u w : OMA.S_mo_420697.Sphere n,
      ⟪(g u : OMA.S_mo_420697.E n), (w : OMA.S_mo_420697.E n)⟫_ℝ ≤
        ⟪(g w : OMA.S_mo_420697.E n), (w : OMA.S_mo_420697.E n)⟫_ℝ := by
    intro u w
    have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 →
        ⟪(g u : OMA.S_mo_420697.E n), (w : OMA.S_mo_420697.E n) - ε • (u : OMA.S_mo_420697.E n)⟫_ℝ ≤
          ⟪(g w : OMA.S_mo_420697.E n),
            (w : OMA.S_mo_420697.E n) - ε • (u : OMA.S_mo_420697.E n)⟫_ℝ := by
      intro ε hε0 hε1
      have hu_norm : ‖(u : OMA.S_mo_420697.E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have hw_norm : ‖(w : OMA.S_mo_420697.E n)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
      let x : OMA.S_mo_420697.E n := ε • (u : OMA.S_mo_420697.E n)
      let v : OMA.S_mo_420697.E n := (w : OMA.S_mo_420697.E n) - ε • (u : OMA.S_mo_420697.E n)
      have hx_ne : x ≠ 0 := by
        intro h
        have hn : ‖x‖ = 0 := by rw [h, norm_zero]
        rw [show x = ε • (u : OMA.S_mo_420697.E n) from rfl, norm_smul,
          Real.norm_of_nonneg hε0.le, hu_norm, mul_one] at hn
        linarith
      have hv_ne : v ≠ 0 := by
        intro h
        have hweq : (w : OMA.S_mo_420697.E n) = ε • (u : OMA.S_mo_420697.E n) :=
          sub_eq_zero.mp h
        have hn := congrArg norm hweq
        rw [hw_norm, norm_smul, Real.norm_of_nonneg hε0.le, hu_norm, mul_one] at hn
        linarith
      have hw_ne : (w : OMA.S_mo_420697.E n) ≠ 0 := by
        intro h
        rw [h, norm_zero] at hw_norm
        linarith
      have hm := hmono x hx_ne v hv_ne
      have h0mem : (0 : ℝ) ∈ {t : ℝ | x + t • v ≠ 0} := by simpa using hx_ne
      have h1mem : (1 : ℝ) ∈ {t : ℝ | x + t • v ≠ 0} := by
        simpa [x, v] using hw_ne
      have hle := hm h0mem h1mem zero_le_one
      dsimp only at hle
      rw [zero_smul, add_zero, one_smul, show x + v = (w : OMA.S_mo_420697.E n) by simp [x, v],
        radialExtension_smul_pos g u hε0, radialExtension_sphere g w] at hle
      exact hle
    by_contra hlt
    push Not at hlt
    set δ := ⟪(g u : OMA.S_mo_420697.E n), (w : OMA.S_mo_420697.E n)⟫_ℝ -
      ⟪(g w : OMA.S_mo_420697.E n), (w : OMA.S_mo_420697.E n)⟫_ℝ
    set d := ⟪(g u : OMA.S_mo_420697.E n), (u : OMA.S_mo_420697.E n)⟫_ℝ -
      ⟪(g w : OMA.S_mo_420697.E n), (u : OMA.S_mo_420697.E n)⟫_ℝ
    have hδ : 0 < δ := sub_pos.mpr hlt
    let ε := min (1 / 2 : ℝ) (δ / (2 * (|d| + 1)))
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hεd : ε ≤ δ / (2 * (|d| + 1)) := min_le_right _ _
    have hs := hstep ε hε0 hε1
    simp only [inner_sub_right, inner_smul_right] at hs
    have hεd_bound : ε * d ≤ δ / 2 := by
      have h1 : d ≤ |d| + 1 := by linarith [le_abs_self d]
      have h2 : ε * d ≤ ε * (|d| + 1) := mul_le_mul_of_nonneg_left h1 hε0.le
      have h3 : ε * (|d| + 1) ≤ (δ / (2 * (|d| + 1))) * (|d| + 1) :=
        mul_le_mul_of_nonneg_right hεd (by positivity)
      have h4 : (δ / (2 * (|d| + 1))) * (|d| + 1) = δ / 2 := by
        have hpos : |d| + 1 ≠ 0 := by positivity
        field_simp
      linarith
    linarith
  intro u
  have hgu_ge : 1 ≤ ⟪(g u : OMA.S_mo_420697.E n), (u : OMA.S_mo_420697.E n)⟫_ℝ := by
    have h := hineq (g.symm u) u
    have hsymm : g (g.symm u) = u := g.apply_symm_apply u
    rw [hsymm, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.property, one_pow] at h
    exact h
  ext1
  exact inner_eq_one_imp_eq (mem_sphere_zero_iff_norm.mp (g u).property)
    (mem_sphere_zero_iff_norm.mp u.property) hgu_ge

end OMA_mo_420697

theorem OMA.solution : type_of% @OMA.S_mo_420697.main := by
  intro n g hmono
  have hgid : ∀ u : OMA.S_mo_420697.Sphere n, g u = u :=
    OMA_mo_420697.monotone_forces_id g hmono
  refine ⟨Metric.closedBall (0 : OMA.S_mo_420697.E n) 1,
    isCompact_closedBall 0 1, convex_closedBall 0 1, ?_, ?_⟩
  · rw [interior_closedBall 0 one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one
  · intro v
    refine ⟨(v : OMA.S_mo_420697.E n), ?_, ?_⟩
    · rw [frontier_closedBall 0 one_ne_zero]
      ext q
      simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right,
        OMA.S_mo_420697.positiveRay, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hq, t, ht, rfl⟩
        have hv_norm : ‖(v : OMA.S_mo_420697.E n)‖ = 1 :=
          mem_sphere_zero_iff_norm.mp v.property
        rw [norm_smul, Real.norm_of_nonneg ht.le, hv_norm, mul_one] at hq
        rw [hq, one_smul]
      · rintro rfl
        exact ⟨mem_sphere_zero_iff_norm.mp v.property, 1, zero_lt_one, (one_smul ℝ _).symm⟩
    · rw [hgid v]
      ext u
      simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, Set.mem_singleton_iff]
      constructor
      · intro hu
        have hu_mem : ‖(u : OMA.S_mo_420697.E n)‖ ≤ 1 :=
          (mem_sphere_zero_iff_norm.mp u.property).le
        have hle := hu (u : OMA.S_mo_420697.E n) hu_mem
        rw [inner_sub_right, real_inner_self_eq_norm_sq,
          mem_sphere_zero_iff_norm.mp u.property, one_pow] at hle
        exact Subtype.ext (OMA_mo_420697.inner_eq_one_imp_eq
          (mem_sphere_zero_iff_norm.mp u.property)
          (mem_sphere_zero_iff_norm.mp v.property) (by linarith))
      · rintro huv z hz
        rw [huv, inner_sub_right, real_inner_self_eq_norm_sq,
          mem_sphere_zero_iff_norm.mp v.property, one_pow]
        have hcs : ⟪(v : OMA.S_mo_420697.E n), z⟫_ℝ ≤
            ‖(v : OMA.S_mo_420697.E n)‖ * ‖z‖ := real_inner_le_norm _ _
        rw [mem_sphere_zero_iff_norm.mp v.property, one_mul] at hcs
        linarith

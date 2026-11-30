import OMAStatements.S_mo_355567

/-!
Extend `f` radially: `F 0 = 0` and `F x = ‖x‖ • f (x / ‖x‖)` for `x ≠ 0`. An isometry between
unit spheres preserves inner products, because `‖u - v‖ ^ 2 = 2 - 2 ⟪u, v⟫` for unit vectors.
Hence `‖a • f u - b • f v‖ ^ 2 = a ^ 2 - 2 a b ⟪u, v⟫ + b ^ 2 = ‖a • u - b • v‖ ^ 2`, so `F` is an
isometry; it is onto because `f` is.
-/

namespace MO355567

open OMA.S_mo_355567

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y]

theorem norm_normalize {x : X} (hx : x ≠ 0) : ‖(‖x‖⁻¹ • x)‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

open Classical in
/-- The radial extension of `f`. -/
noncomputable def ext (f : Sphere X → Sphere Y) (x : X) : Y :=
  if hx : x = 0 then 0 else ‖x‖ • (f ⟨‖x‖⁻¹ • x, norm_normalize hx⟩).val

theorem ext_zero (f : Sphere X → Sphere Y) : ext f 0 = 0 := by
  unfold ext
  rw [dif_pos rfl]

theorem ext_of_ne (f : Sphere X → Sphere Y) {x : X} (hx : x ≠ 0) (u : Sphere X)
    (hu : u.val = ‖x‖⁻¹ • x) : ext f x = ‖x‖ • (f u).val := by
  unfold ext
  rw [dif_neg hx]
  have e : (⟨‖x‖⁻¹ • x, norm_normalize hx⟩ : Sphere X) = u := Subtype.ext hu.symm
  rw [e]

theorem inner_eq (f : Sphere X → Sphere Y) (hf : Isometry f) (u v : Sphere X) :
    inner ℝ (f u).val (f v).val = inner ℝ u.val v.val := by
  have hd : dist (f u) (f v) = dist u v := hf.dist_eq u v
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at hd
  have h1 := norm_sub_sq_real (f u).val (f v).val
  have h2 := norm_sub_sq_real u.val v.val
  rw [hd, (f u).2, (f v).2] at h1
  rw [u.2, v.2] at h2
  linarith

theorem key {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (p q : E) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖a • p - b • q‖ ^ 2 = a ^ 2 - 2 * (a * b * inner ℝ p q) + b ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, hp, hq, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
  ring

theorem norm_ext (f : Sphere X → Sphere Y) (x : X) : ‖ext f x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, ext_zero, norm_zero, norm_zero]
  · rw [ext_of_ne f hx ⟨‖x‖⁻¹ • x, norm_normalize hx⟩ rfl, norm_smul, norm_norm,
      (f ⟨‖x‖⁻¹ • x, norm_normalize hx⟩).2, mul_one]

theorem isometry_ext (f : Sphere X → Sphere Y) (hf : Isometry f) : Isometry (ext f) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hx : x = 0
  · rw [hx, ext_zero, zero_sub, zero_sub, norm_neg, norm_neg, norm_ext]
  by_cases hy : y = 0
  · rw [hy, ext_zero, sub_zero, sub_zero, norm_ext]
  have hsq : ‖ext f x - ext f y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    have ex : ‖x‖ • (‖x‖⁻¹ • x) = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x
    have ey : ‖y‖ • (‖y‖⁻¹ • y) = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y
    have h1 := key ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y)
      (f ⟨‖x‖⁻¹ • x, norm_normalize hx⟩).val (f ⟨‖y‖⁻¹ • y, norm_normalize hy⟩).val
      (f ⟨‖x‖⁻¹ • x, norm_normalize hx⟩).2 (f ⟨‖y‖⁻¹ • y, norm_normalize hy⟩).2
    have h2 := key ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y) (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
      (norm_normalize hx) (norm_normalize hy)
    rw [ex, ey] at h2
    rw [ext_of_ne f hx ⟨‖x‖⁻¹ • x, norm_normalize hx⟩ rfl,
      ext_of_ne f hy ⟨‖y‖⁻¹ • y, norm_normalize hy⟩ rfl, h1, h2,
      inner_eq f hf ⟨‖x‖⁻¹ • x, norm_normalize hx⟩ ⟨‖y‖⁻¹ • y, norm_normalize hy⟩]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

theorem surjective_ext (f : Sphere X → Sphere Y) (hs : Function.Surjective f) :
    Function.Surjective (ext f) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by rw [ext_zero, hy]⟩
  obtain ⟨u, hu⟩ := hs ⟨‖y‖⁻¹ • y, norm_normalize hy⟩
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hnorm : ‖(‖y‖ • u.val)‖ = ‖y‖ := by
    rw [norm_smul, norm_norm, u.2, mul_one]
  have hx : ‖y‖ • u.val ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact hy0 hnorm.symm
  refine ⟨‖y‖ • u.val, ?_⟩
  have hu' : u.val = ‖(‖y‖ • u.val)‖⁻¹ • (‖y‖ • u.val) := by
    rw [hnorm, inv_smul_smul₀ hy0]
  rw [ext_of_ne f hx u hu', hnorm, hu]
  exact smul_inv_smul₀ hy0 y

theorem ext_sphere (f : Sphere X → Sphere Y) (x : Sphere X) : ext f x.val = (f x).val := by
  have hx : x.val ≠ 0 := by
    intro h0
    have h1 := x.2
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hu : x.val = ‖x.val‖⁻¹ • x.val := by
    rw [x.2, inv_one, one_smul]
  rw [ext_of_ne f hx x hu, x.2, one_smul]

end MO355567

theorem OMA.solution : type_of% @OMA.S_mo_355567.main := by
  intro X Y _ _ _ _ f hf hs
  exact ⟨MO355567.ext f, MO355567.isometry_ext f hf, MO355567.surjective_ext f hs,
    MO355567.ext_sphere f⟩

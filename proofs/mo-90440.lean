-- Upstream: statements/mo-90440.lean (declaration OMA.S_mo_90440.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_90440
import Mathlib

namespace OMA.S_mo_90440
open Real in
theorem sb_aux {q : ℝ} (hq : 0 < q) (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t| ^ q * t) ((q + 1) * |x| ^ q) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, Real.zero_rpow hq.ne', mul_zero, sub_zero]
    have h1 : Filter.Tendsto (fun h : ℝ => |h| ^ q) (nhds 0) (nhds 0) := by
      have := (continuous_abs.rpow_const (fun _ => Or.inr hq.le)).tendsto (0 : ℝ)
      simpa [Real.zero_rpow hq.ne'] using this
    have := (Asymptotics.isBigO_refl (fun h : ℝ => h) (nhds 0)).mul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).mpr h1)
    simpa [mul_comm] using this
  · have h1 := ((hasDerivAt_abs hx).rpow_const (p := q) (Or.inl (abs_ne_zero.mpr hx))).mul
      (hasDerivAt_id' x)
    refine h1.congr_deriv ?_
    rw [Real.rpow_sub_one (abs_ne_zero.mpr hx)]
    rcases hx.lt_or_gt with h | h
    · rw [sign_neg h, abs_of_neg h]
      field_simp
      simp only [SignType.coe_neg_one]
      ring
    · rw [sign_pos h, abs_of_pos h]
      field_simp
      simp only [SignType.coe_one]
      ring

theorem sb_cd {p : ℝ} (hp : 2 ≤ p) : ContDiff ℝ 2 (fun t : ℝ => |t| ^ p) := by
  rcases hp.eq_or_lt with rfl | hp2
  · have : (fun t : ℝ => |t| ^ ((2 : ℕ) : ℝ)) = fun t => t ^ 2 := by
      funext t; rw [Real.rpow_natCast, sq_abs]
    simp only [Nat.cast_ofNat] at this
    rw [this]; fun_prop
  · have hq : 0 < p - 2 := by linarith
    have hd : deriv (fun t : ℝ => |t| ^ p) = fun x => p * (|x| ^ (p - 2) * x) := by
      funext x; rw [(hasDerivAt_abs_rpow x (by linarith)).deriv, mul_assoc]
    have hg : ContDiff ℝ 1 (fun x : ℝ => |x| ^ (p - 2) * x) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x => (sb_aux hq x).differentiableAt, ?_⟩
      have : deriv (fun x : ℝ => |x| ^ (p - 2) * x) = fun x => (p - 2 + 1) * |x| ^ (p - 2) := by
        funext x; exact (sb_aux hq x).deriv
      rw [this]
      exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hq.le))
    show ContDiff ℝ (1 + 1) _
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_abs_rpow x (by linarith)).differentiableAt, by simp, ?_⟩
    rw [hd]
    exact contDiff_const.mul hg

theorem sb_d1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (hr : r ≠ 0)
    (b v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (r * s) • b + (Real.sin (r * s) / r) • v)
      ((-(r * Real.sin (r * t))) • b + Real.cos (r * t) • v) t := by
  have h1 := ((hasDerivAt_id' t).const_mul r).cos
  have h2 := (((hasDerivAt_id' t).const_mul r).sin).div_const r
  refine ((h1.smul_const b).add (h2.smul_const v)).congr_deriv ?_
  rw [show -Real.sin (r * t) * (r * 1) = -(r * Real.sin (r * t)) by ring,
    show Real.cos (r * t) * (r * 1) / r = Real.cos (r * t) by field_simp]

theorem sb_d2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (hr : r ≠ 0)
    (b v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (-(r * Real.sin (r * s))) • b + Real.cos (r * s) • v)
      ((-(r ^ 2)) • (Real.cos (r * t) • b + (Real.sin (r * t) / r) • v)) t := by
  have h1 := (((hasDerivAt_id' t).const_mul r).sin.const_mul r).neg
  have h2 := ((hasDerivAt_id' t).const_mul r).cos
  refine ((h1.smul_const b).add (h2.smul_const v)).congr_deriv ?_
  rw [smul_add, smul_smul, smul_smul,
    show -(r * (Real.cos (r * t) * (r * 1))) = -r ^ 2 * Real.cos (r * t) by ring,
    show -Real.sin (r * t) * (r * 1) = -r ^ 2 * (Real.sin (r * t) / r) by field_simp]

theorem sb_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (h : ‖z‖ ^ 2 = 1) : ‖z‖ = 1 := by
  have := norm_nonneg z
  nlinarith

theorem sb_main : type_of% @main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨sb_cd hp, fun n x hx => ⟨?_, ?_⟩⟩
    · apply HasFDerivAt.fun_sum
      intro i _
      exact (hasDerivAt_abs_rpow (x i) (show (1 : ℝ) < p by linarith)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    · have : ∀ i : Fin n, p * |x i| ^ (p - 2) * x i * x i = p * |x i| ^ p := by
        intro i
        have h2 : x i * x i = |x i| ^ (2 : ℝ) := by
          rw [Real.rpow_two, sq_abs, sq]
        rw [mul_assoc, h2, mul_assoc, ← Real.rpow_add' (abs_nonneg (x i)) (show p - 2 + 2 ≠ 0 by linarith)]
        congr 2; ring
      simp only [this, ← Finset.mul_sum, hx, mul_one]
  · intro n b v hb hbv expMap
    by_cases hv : ‖v‖ = 0
    · have hv0 : v = 0 := norm_eq_zero.mp hv
      have hE : expMap v = fun _ => b := by funext t; simp only [expMap, hv, if_true]
      rw [hE]
      refine ⟨fun t => hb, rfl, ?_, ?_⟩
      · rw [hv0]; exact hasDerivAt_const 0 b
      · intro t
        simp only [hv]
        simpa using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin n))
    · have hE : expMap v = fun s => Real.cos (‖v‖ * s) • b + (Real.sin (‖v‖ * s) / ‖v‖) • v := by
        funext t; simp only [expMap, hv, if_false]
      rw [hE]
      have hD : deriv (fun s => Real.cos (‖v‖ * s) • b + (Real.sin (‖v‖ * s) / ‖v‖) • v) =
          fun s => (-(‖v‖ * Real.sin (‖v‖ * s))) • b + Real.cos (‖v‖ * s) • v :=
        funext fun s => (sb_d1 _ hv b v s).deriv
      refine ⟨fun t => ?_, by simp, by simpa using sb_d1 _ hv b v 0, fun t => ?_⟩
      · apply sb_one
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hbv, norm_smul,
          norm_smul, hb, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
          div_pow]
        have hr2 : ‖v‖ ^ 2 ≠ 0 := by positivity
        rw [div_mul_cancel₀ _ hr2]
        nlinarith [Real.sin_sq_add_cos_sq (‖v‖ * t)]
      · rw [hD]; exact sb_d2 _ hv b v t
  · intro n a b ha hb hab
    set c0 := inner ℝ a b with hc0
    have hbb : inner ℝ b b = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
    have hba : inner ℝ b a = c0 := real_inner_comm _ _
    have hc0le : c0 ≤ 1 := by
      have := real_inner_le_norm a b; rw [ha, hb] at this; linarith
    set w := a - c0 • b with hw
    have hbw : inner ℝ b w = 0 := by
      rw [hw, inner_sub_right, real_inner_smul_right, hba, hbb]; ring
    have hww : ‖w‖ ^ 2 = 1 - c0 ^ 2 := by
      rw [hw, norm_sub_sq_real, real_inner_smul_right, norm_smul, ha, hb, Real.norm_eq_abs,
        mul_one, sq_abs]
      ring
    have hCn : ‖(2 * c0) • b - a‖ = 1 := by
      apply sb_one
      rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, ha, hb, hba, Real.norm_eq_abs,
        mul_one, sq_abs]
      ring
    have hCi : inner ℝ ((2 * c0) • b - a) b = c0 := by
      rw [inner_sub_left, real_inner_smul_left, hbb]; ring
    by_cases hw0 : w = 0
    · have ha' : a = c0 • b := by rw [hw, sub_eq_zero] at hw0; exact hw0
      have hc1 : c0 = 1 := by
        have := hww; rw [hw0, norm_zero] at this; nlinarith
      have hab' : a = b := by rw [ha', hc1, one_smul]
      refine ⟨0, by simp, ?_⟩
      simp only [neg_zero, norm_zero, if_true]
      refine ⟨hab'.symm, ?_, hb, ?_⟩
      · rw [hc1, hab']; module
      · rw [hbb, hc1]
    · have hs : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hc1 : c0 < 1 := by
        by_contra h
        have : c0 = 1 := le_antisymm hc0le (not_lt.mp h)
        rw [this] at hww; nlinarith
      have hθ : 0 < Real.arccos c0 := Real.arccos_pos.mpr hc1
      have hcos : Real.cos (Real.arccos c0) = c0 := Real.cos_arccos (by linarith) hc0le
      have hsin : Real.sin (Real.arccos c0) = ‖w‖ := by
        rw [Real.sin_arccos, ← hww, Real.sqrt_sq (norm_nonneg _)]
      refine ⟨-(Real.arccos c0 / ‖w‖) • w, ?_, ?_⟩
      · rw [real_inner_smul_right, hbw, mul_zero]
      have hnv : ‖-(Real.arccos c0 / ‖w‖) • w‖ = Real.arccos c0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hθ, abs_norm,
          div_mul_cancel₀ _ hs.ne']
      have hnv' : ‖-(-(Real.arccos c0 / ‖w‖) • w)‖ = Real.arccos c0 := by rw [norm_neg, hnv]
      simp only [hnv, hnv', hθ.ne', if_false]
      have e1 : ‖w‖ / Real.arccos c0 * (Real.arccos c0 / ‖w‖) = 1 := by field_simp
      have e2 : ‖w‖ / Real.arccos c0 * -(Real.arccos c0 / ‖w‖) = -1 := by field_simp
      have hX : Real.cos (Real.arccos c0) • b +
          (Real.sin (Real.arccos c0) / Real.arccos c0) • (-(Real.arccos c0 / ‖w‖) • w) =
          (2 * c0) • b - a := by
        rw [hcos, hsin, smul_smul, e2, hw]; module
      refine ⟨?_, hX, ?_⟩
      · rw [hcos, hsin, neg_smul, neg_neg, smul_smul, e1, one_smul, hw]; abel
      · rw [hX]; exact ⟨hCn, hCi⟩

end OMA.S_mo_90440

theorem OMA.solution : type_of% @OMA.S_mo_90440.main := OMA.S_mo_90440.sb_main

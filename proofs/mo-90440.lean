import OMAStatements.S_mo_90440
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Filter Set
open scoped Topology

/-
Crux: ∀ (q : ℝ), 0 < q → ∀ (x : ℝ),
  HasDerivAt (fun t : ℝ => |t| ^ q * t) ((q + 1) * |x| ^ q) x.
-/
private theorem hasDerivAt_abs_rpow_mul_id :
    ∀ (q : ℝ), 0 < q → ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => |t| ^ q * t) ((q + 1) * |x| ^ q) x := by
  intro q hq x
  rcases eq_or_ne x 0 with rfl | hx
  · have hc : Continuous (fun t : ℝ => |t| ^ q) :=
      continuous_abs.rpow_const fun _ => Or.inr hq.le
    rw [abs_zero, Real.zero_rpow hq.ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun t : ℝ => |t| ^ q) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hq.ne'] using hc.continuousAt.continuousWithinAt.tendsto
        (s := ({0}ᶜ : Set ℝ)) (x := 0)
    apply ht.congr'
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := ({0}ᶜ : Set ℝ))]
      with t ht
    have ht0 : t ≠ 0 := by simpa using ht
    simp only [slope, mul_zero, sub_zero, smul_eq_mul]
    change |t| ^ q = t⁻¹ * (|t| ^ q * t - 0)
    rw [sub_zero, mul_left_comm, inv_mul_cancel₀ ht0, mul_one]
  · have ha : 0 < |x| := abs_pos.mpr hx
    have hp : |x| ^ (q - 1) * |x| = |x| ^ q := by
      calc
        _ = |x| ^ (q - 1) * |x| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add ha, sub_add_cancel]
    have hs : (↑(SignType.sign x) : ℝ) * x = |x| := by
      rcases lt_or_gt_of_ne hx with hn | hp'
      · simp [sign_neg hn, abs_of_neg hn]
      · simp [sign_pos hp', abs_of_pos hp']
    have hd : HasDerivAt (fun t : ℝ => |t| ^ q)
        ((q * |x| ^ (q - 1)) * (↑(SignType.sign x) : ℝ)) x :=
      (Real.hasDerivAt_rpow_const (p := q) (Or.inl ha.ne')).comp x (hasDerivAt_abs hx)
    have hd' := hd.mul (hasDerivAt_id x)
    change HasDerivAt (fun t : ℝ => |t| ^ q * t)
      (((q * |x| ^ (q - 1)) * (↑(SignType.sign x) : ℝ)) * x + |x| ^ q * 1) x at hd'
    rw [mul_assoc (q * |x| ^ (q - 1)), hs, mul_assoc q, hp, mul_one, ← add_one_mul] at hd'
    exact hd'

private theorem abs_rpow_contDiff_two (p : ℝ) (hp : 2 ≤ p) :
    ContDiff ℝ 2 (fun t : ℝ => |t| ^ p) := by
  have hfirst (t : ℝ) := hasDerivAt_abs_rpow t (show 1 < p by linarith)
  change ContDiff ℝ (1 + 1) _
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t => (hfirst t).differentiableAt, by simp, ?_⟩
  have heq : deriv (fun t : ℝ => |t| ^ p) =
      (fun t : ℝ => p * (|t| ^ (p - 2) * t)) := by
    funext t
    rw [(hfirst t).deriv, mul_assoc]
  rw [heq]
  apply ContDiff.mul contDiff_const
  rw [contDiff_one_iff_deriv]
  have hq : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hsecond (t : ℝ) :
      HasDerivAt (fun s : ℝ => |s| ^ (p - 2) * s) (((p - 2) + 1) * |t| ^ (p - 2)) t := by
    rcases eq_or_lt_of_le hq with hz | hpos
    · rw [← hz]
      simpa [Real.rpow_zero] using! hasDerivAt_id t
    · exact hasDerivAt_abs_rpow_mul_id (p - 2) hpos t
  refine ⟨fun t => (hsecond t).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ => |s| ^ (p - 2) * s) =
      fun t : ℝ => ((p - 2) + 1) * |t| ^ (p - 2) :=
    funext fun t => (hsecond t).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr hq)

theorem OMA.solution : type_of% @OMA.S_mo_90440.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨abs_rpow_contDiff_two p hp, ?_⟩
    intro n x hx
    constructor
    · apply HasFDerivAt.fun_sum
      intro i _
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      exact (hasDerivAt_abs_rpow (x i) (show 1 < p by linarith)).comp_hasFDerivAt x hproj
    · calc
        _ = ∑ i : Fin n, p * |x i| ^ p := by
          apply Finset.sum_congr rfl
          intro i _
          have hpow : |x i| ^ (p - 2) * (x i) ^ 2 = |x i| ^ p := by
            calc
              _ = |x i| ^ (p - 2) * |x i| ^ (2 : ℝ) := by
                rw [Real.rpow_two, sq_abs]
              _ = _ := by
                rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hp) (by norm_num),
                  sub_add_cancel]
          calc
            _ = p * (|x i| ^ (p - 2) * (x i) ^ 2) := by ring
            _ = _ := by rw [hpow]
        _ = p := by rw [← Finset.mul_sum, hx, mul_one]
  · intro n b v hb hbv
    dsimp only
    by_cases hv : ‖v‖ = 0
    · have hv0 := norm_eq_zero.mp hv
      subst v
      simp [hb, hasDerivAt_const]
    simp only [if_neg hv]
    let r := ‖v‖
    have hr : r ≠ 0 := hv
    change (∀ t : ℝ, ‖Real.cos (r * t) • b + (Real.sin (r * t) / r) • v‖ = 1) ∧
        Real.cos (r * 0) • b + (Real.sin (r * 0) / r) • v = b ∧
        HasDerivAt (fun t => Real.cos (r * t) • b + (Real.sin (r * t) / r) • v) v 0 ∧
        (∀ t : ℝ, HasDerivAt
          (fun s => deriv (fun u => Real.cos (r * u) • b + (Real.sin (r * u) / r) • v) s)
          (-(r ^ 2) • (Real.cos (r * t) • b + (Real.sin (r * t) / r) • v)) t)
    have hnorm (t : ℝ) : ‖Real.cos (r * t) • b + (Real.sin (r * t) / r) • v‖ = 1 := by
      have hortho : inner ℝ (Real.cos (r * t) • b) ((Real.sin (r * t) / r) • v) = 0 := by
        simp [real_inner_smul_left, real_inner_smul_right, hbv]
      have hsq : ‖Real.cos (r * t) • b + (Real.sin (r * t) / r) • v‖ ^ 2 = 1 := by
        calc
          _ = ‖Real.cos (r * t) • b‖ ^ 2 + ‖(Real.sin (r * t) / r) • v‖ ^ 2 := by
            simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hortho
          _ = Real.cos (r * t) ^ 2 + Real.sin (r * t) ^ 2 := by
            simp only [norm_smul, Real.norm_eq_abs, hb, mul_one, mul_pow, sq_abs]
            change _ + (Real.sin (r * t) / r) ^ 2 * r ^ 2 = _
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr)]
          _ = 1 := Real.cos_sq_add_sin_sq _
      nlinarith [norm_nonneg (Real.cos (r * t) • b + (Real.sin (r * t) / r) • v)]
    have hlin (t : ℝ) : HasDerivAt (fun s : ℝ => r * s) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    have hfirst (t : ℝ) :
        HasDerivAt (fun s => Real.cos (r * s) • b + (Real.sin (r * s) / r) • v)
          ((-Real.sin (r * t) * r) • b + Real.cos (r * t) • v) t := by
      simpa only [mul_div_cancel_right₀ _ hr] using!
        ((hlin t).cos.smul_const b).add (((hlin t).sin.div_const r).smul_const v)
    refine ⟨hnorm, by simp, ?_, ?_⟩
    · simpa using hfirst 0
    · intro t
      simp_rw [(hfirst _).deriv]
      have hcos : -(r ^ 2) * Real.cos (r * t) = -(Real.cos (r * t) * r) * r := by ring
      have hsin : -(r ^ 2) * (Real.sin (r * t) / r) = -Real.sin (r * t) * r := by
        field_simp [hr]
      rw [smul_add, smul_smul, smul_smul, hcos, hsin]
      exact (((hlin t).sin.neg.mul_const r).smul_const b).add ((hlin t).cos.smul_const v)
  · intro n a b ha hb hab
    let d := inner ℝ a b
    have hd : d ≤ 1 := by
      have habs := abs_real_inner_le_norm a b
      rw [ha, hb, mul_one] at habs
      exact (le_abs_self _).trans habs
    have hreflect : ‖(2 * d) • b - a‖ = 1 ∧ inner ℝ ((2 * d) • b - a) b = d := by
      constructor
      · have hsq : ‖(2 * d) • b - a‖ ^ 2 = 1 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hb, ha, mul_one, sq_abs,
            real_inner_smul_left, real_inner_comm a b]
          change (2 * d) ^ 2 - 2 * ((2 * d) * d) + 1 ^ 2 = 1
          ring
        nlinarith [norm_nonneg ((2 * d) • b - a)]
      · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb]
        change 2 * d * 1 ^ 2 - d = d
        ring
    rcases eq_or_lt_of_le hd with hd1 | hd1
    · have heq : a = b := (inner_eq_one_iff_of_norm_eq_one ha hb).mp hd1
      refine ⟨0, by simp, by simpa using heq.symm, ?_⟩
      dsimp only
      simp only [norm_zero, if_true]
      have hc : b = (2 * d) • b - a := by
        rw [hd1, mul_one, two_smul, heq, add_sub_cancel_right]
      exact ⟨hc, hb, by rw [heq]⟩
    let u := a - d • b
    have hu : inner ℝ b u = 0 := by
      rw [show u = a - d • b from rfl, inner_sub_right, real_inner_smul_right,
        real_inner_comm a b, real_inner_self_eq_norm_sq, hb]
      change d - d * 1 ^ 2 = 0
      ring
    have huSq : ‖u‖ ^ 2 = 1 - d ^ 2 := by
      rw [show u = a - d • b from rfl, norm_sub_sq_real, ha, norm_smul, Real.norm_eq_abs,
        hb, mul_one, sq_abs, real_inner_smul_right]
      change 1 ^ 2 - 2 * (d * d) + d ^ 2 = 1 - d ^ 2
      ring
    let θ := Real.arccos d
    have hθ : 0 < θ := Real.arccos_pos.mpr hd1
    have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr hab
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
    have hcos : Real.cos θ = d := Real.cos_arccos (le_of_lt hab) hd1.le
    have huNorm : ‖u‖ = Real.sin θ := by
      change _ = Real.sin (Real.arccos d)
      rw [Real.sin_arccos, ← huSq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    let v := -((θ / Real.sin θ) • u)
    have hvnorm : ‖v‖ = θ := by
      change ‖-((θ / Real.sin θ) • u)‖ = θ
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hθ hsin), huNorm,
        div_mul_cancel₀ _ hsin.ne']
    have hvOrth : inner ℝ b v = 0 := by
      simp [v, real_inner_smul_right, hu]
    have hminus : (Real.sin θ / θ) • (-v) = u := by
      change (Real.sin θ / θ) • (-(-((θ / Real.sin θ) • u))) = u
      rw [neg_neg, smul_smul]
      have hcoeff : Real.sin θ / θ * (θ / Real.sin θ) = 1 := by
        field_simp [hθ.ne', hsin.ne']
      rw [hcoeff, one_smul]
    have hplus : (Real.sin θ / θ) • v = -u := by
      simpa only [smul_neg, neg_neg] using congrArg Neg.neg hminus
    refine ⟨v, hvOrth, ?_, ?_⟩
    · rw [norm_neg, hvnorm, if_neg hθ.ne', hcos, hminus]
      dsimp only [u]
      abel
    · dsimp only
      rw [hvnorm, if_neg hθ.ne', hcos, hplus]
      have hc : d • b + -u = (2 * d) • b - a := by
        dsimp only [u]
        rw [neg_sub, ← add_sub_assoc, ← add_smul, two_mul]
      exact ⟨hc, hc.symm ▸ hreflect⟩

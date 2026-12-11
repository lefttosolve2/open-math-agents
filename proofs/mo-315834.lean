import OMAStatements.S_mo_315834
import Mathlib

/-!
# Nonconvex C² function with bounded Lipschitz gradient and unique global minimum (MathOverflow 315834)

Proves `OMA.S_mo_315834.main` via the explicit even function
`f x = x ^ 2 / (1 + x ^ 2) + (1 - Real.cos x) / 2`:
- Smooth (`C^∞`, hence twice differentiable everywhere).
- Unique strict global minimum at `0` (`f 0 = 0 < f x` for `x ≠ 0`).
- Nonconvex since `f π > 1 > (f 0 + f (2 * π)) / 2`.
- Symmetric non-zero local minima in `(π, 3 * π)` and `(-3 * π, -π)` via compactness on `[π, 3 * π]`.
- `|f' x| ≤ 3 / 2` and `|f'' x| ≤ 7` everywhere (`LipschitzWith 7 (deriv f)`).
-/

namespace OMA.P_mo_315834

private noncomputable def f (x : ℝ) : ℝ :=
  x ^ 2 / (1 + x ^ 2) + (1 - Real.cos x) / 2

private noncomputable def df (x : ℝ) : ℝ :=
  2 * x / (1 + x ^ 2) ^ 2 + Real.sin x / 2

private noncomputable def ddf (x : ℝ) : ℝ :=
  (2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3 + Real.cos x / 2

private lemma f_even (x : ℝ) : f (-x) = f x := by
  simp [f, Real.cos_neg]

private lemma f_hasDerivAt (x : ℝ) : HasDerivAt f (df x) x := by
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
    (hasDerivAt_pow 2 x).congr_deriv (by ring)
  have h1x : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).add hnum).congr_deriv (zero_add (2 * x))
  have hrat : HasDerivAt (fun t : ℝ => t ^ 2 / (1 + t ^ 2))
      ((2 * x * (1 + x ^ 2) - x ^ 2 * (2 * x)) / (1 + x ^ 2) ^ 2) x :=
    hnum.div h1x hden
  have htrig : HasDerivAt (fun t : ℝ => (1 - Real.cos t) / 2)
      ((0 - (-Real.sin x)) / 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).div_const 2
  have hsum := hrat.add htrig
  refine hsum.congr_deriv ?_
  dsimp [df]
  field_simp [hden]
  ring

private lemma df_eq : deriv f = df := by
  ext x
  exact (f_hasDerivAt x).deriv

private lemma df_hasDerivAt (x : ℝ) : HasDerivAt df (ddf x) x := by
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  have hden2 : (1 + x ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 x :=
    ((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (mul_one 2)
  have hsq_x : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
    (hasDerivAt_pow 2 x).congr_deriv (by ring)
  have h1x : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).add hsq_x).congr_deriv (zero_add (2 * x))
  have hsq : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ 2) (2 * (1 + x ^ 2) ^ 1 * (2 * x)) x :=
    h1x.pow 2
  have hrat : HasDerivAt (fun t : ℝ => 2 * t / (1 + t ^ 2) ^ 2)
      ((2 * (1 + x ^ 2) ^ 2 - 2 * x * (2 * (1 + x ^ 2) ^ 1 * (2 * x))) / ((1 + x ^ 2) ^ 2) ^ 2) x :=
    hnum.div hsq hden2
  have htrig : HasDerivAt (fun t : ℝ => Real.sin t / 2) (Real.cos x / 2) x :=
    (Real.hasDerivAt_sin x).div_const 2
  have hsum := hrat.add htrig
  refine hsum.congr_deriv ?_
  dsimp [ddf]
  field_simp [hden, hden2]
  ring

private lemma df_bound (x : ℝ) : ‖df x‖ ≤ 3 / 2 := by
  dsimp [df]
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2x : |2 * x| ≤ 1 + x ^ 2 := by
    have : 0 ≤ (1 - |x|) ^ 2 := sq_nonneg _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_abs x]
  have hden : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith
  have hrat : |2 * x / (1 + x ^ 2) ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (show 0 < (1 + x ^ 2) ^ 2 by positivity)]
    rw [div_le_one (by positivity)]
    exact le_trans h2x hden
  have hsin : |Real.sin x / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (by norm_num)
  calc
    ‖2 * x / (1 + x ^ 2) ^ 2 + Real.sin x / 2‖
        ≤ ‖2 * x / (1 + x ^ 2) ^ 2‖ + ‖Real.sin x / 2‖ := norm_add_le _ _
    _ = |2 * x / (1 + x ^ 2) ^ 2| + |Real.sin x / 2| := rfl
    _ ≤ 1 + 1 / 2 := add_le_add hrat hsin
    _ = 3 / 2 := by norm_num

private lemma ddf_bound (x : ℝ) : ‖ddf x‖ ≤ 7 := by
  dsimp [ddf]
  have hnum : |2 - 6 * x ^ 2| ≤ 6 * (1 + x ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x]
  have hden : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 3 := by
    have h1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    nlinarith [sq_nonneg (1 + x ^ 2)]
  have hrat : |(2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3| ≤ 6 := by
    rw [abs_div, abs_of_pos (show 0 < (1 + x ^ 2) ^ 3 by positivity)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hcos : |Real.cos x / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one x) (by norm_num)
  calc
    ‖(2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3 + Real.cos x / 2‖
        ≤ ‖(2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3‖ + ‖Real.cos x / 2‖ := norm_add_le _ _
    _ = |(2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3| + |Real.cos x / 2| := rfl
    _ ≤ 6 + 1 / 2 := add_le_add hrat hcos
    _ ≤ 7 := by norm_num

end OMA.P_mo_315834

theorem OMA.solution : type_of% @OMA.S_mo_315834.main := by
  refine ⟨OMA.P_mo_315834.f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x => (OMA.P_mo_315834.f_hasDerivAt x).differentiableAt
  · rw [OMA.P_mo_315834.df_eq]
    exact fun x => (OMA.P_mo_315834.df_hasDerivAt x).differentiableAt
  · intro hconv
    have hmid := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * Real.pi))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h0 : OMA.P_mo_315834.f 0 = 0 := by simp [OMA.P_mo_315834.f]
    have h2pi : OMA.P_mo_315834.f (2 * Real.pi) < 1 := by
      dsimp [OMA.P_mo_315834.f]
      rw [Real.cos_two_pi]
      norm_num
      rw [div_lt_one (by positivity)]
      linarith
    have hpi : 1 < OMA.P_mo_315834.f Real.pi := by
      dsimp [OMA.P_mo_315834.f]
      rw [Real.cos_pi]
      norm_num
      have : 0 < Real.pi ^ 2 / (1 + Real.pi ^ 2) := div_pos (sq_pos_of_pos Real.pi_pos) (by positivity)
      linarith
    have hmideq : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 * Real.pi) = Real.pi := by
      simp [smul_eq_mul]
    rw [hmideq, smul_eq_mul, smul_eq_mul, h0] at hmid
    linarith
  · intro x hx
    have h0 : OMA.P_mo_315834.f 0 = 0 := by simp [OMA.P_mo_315834.f]
    rw [h0]
    dsimp [OMA.P_mo_315834.f]
    have h1 : 0 < x ^ 2 / (1 + x ^ 2) := div_pos (sq_pos_of_ne_zero hx) (by positivity)
    have h2 : 0 ≤ (1 - Real.cos x) / 2 := by
      have := Real.cos_le_one x
      linarith
    linarith
  · have hcont : Continuous OMA.P_mo_315834.f :=
      continuous_iff_continuousAt.mpr fun x =>
        (OMA.P_mo_315834.f_hasDerivAt x).differentiableAt.continuousAt
    have hne : (Set.Icc Real.pi (3 * Real.pi)).Nonempty :=
      ⟨2 * Real.pi, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
    have h2pi_val : OMA.P_mo_315834.f (2 * Real.pi) < 1 := by
      dsimp [OMA.P_mo_315834.f]; rw [Real.cos_two_pi]; norm_num
      rw [div_lt_one (by positivity)]; linarith
    have hpi_val : 1 < OMA.P_mo_315834.f Real.pi := by
      dsimp [OMA.P_mo_315834.f]; rw [Real.cos_pi]; norm_num
      exact div_pos (sq_pos_of_pos Real.pi_pos) (by positivity)
    have h3pi_val : 1 < OMA.P_mo_315834.f (3 * Real.pi) := by
      dsimp [OMA.P_mo_315834.f]
      have hcos : Real.cos (3 * Real.pi) = -1 := by
        rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
      rw [hcos]; norm_num
      exact div_pos (sq_pos_of_pos (by positivity)) (by positivity)
    have hx₀_le : OMA.P_mo_315834.f x₀ < 1 :=
      lt_of_le_of_lt (hx₀_min ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) h2pi_val
    have hx₀_gt : Real.pi < x₀ := lt_of_le_of_ne hx₀_mem.1 fun heq => by linarith [heq ▸ hpi_val]
    have hx₀_lt : x₀ < 3 * Real.pi := lt_of_le_of_ne hx₀_mem.2 fun heq => by linarith [heq ▸ h3pi_val]
    have hmin_pos : IsLocalMin OMA.P_mo_315834.f x₀ := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hx₀_gt, hx₀_lt⟩] with y hy
      exact hx₀_min ⟨hy.1.le, hy.2.le⟩
    have hmin_neg : IsLocalMin OMA.P_mo_315834.f (-x₀) := by
      rw [IsLocalMin, IsMinFilter]
      have hneg_mem : (-x₀) ∈ Set.Ioo (-(3 * Real.pi)) (-Real.pi) := ⟨by linarith, by linarith⟩
      filter_upwards [isOpen_Ioo.mem_nhds hneg_mem] with y hy
      rw [OMA.P_mo_315834.f_even x₀, ← OMA.P_mo_315834.f_even y]
      exact hx₀_min ⟨by linarith [hy.2], by linarith [hy.1]⟩
    refine ⟨x₀, -x₀, by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos],
      hmin_pos, hmin_neg⟩
  · refine ⟨3 / 2, fun x => ?_⟩
    rw [OMA.P_mo_315834.df_eq]
    exact OMA.P_mo_315834.df_bound x
  · refine ⟨7, ?_⟩
    rw [OMA.P_mo_315834.df_eq]
    refine lipschitzWith_of_nnnorm_deriv_le (fun x => (OMA.P_mo_315834.df_hasDerivAt x).differentiableAt)
      fun x => ?_
    rw [(OMA.P_mo_315834.df_hasDerivAt x).deriv]
    exact NNReal.coe_le_coe.mp (by simpa using OMA.P_mo_315834.ddf_bound x)

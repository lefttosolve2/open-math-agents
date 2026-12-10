import OMAStatements.S_arxiv_2109_05647
import Mathlib

/-!
Put `u = exp (t - t') ≤ t ^ (-M) ≤ 1/8` and `a = ⟪ω, ω'⟫ ∈ [-1, 1]`. The base
`x = 1 + u² - 2ua` satisfies `|x - 1| ≤ 3u`, so `x ≥ 5/8` and `|log x| ≤ 5u`.
With `p = (N - 2s)/2 > 0` the kernel minus its limit is `c (exp w - 1)` with
`w = -p log x`, and `|exp w - 1| ≤ |w| exp |w| ≤ 5 p u exp p`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_05647.main := by
  intro N s hN hs0 hs1
  obtain ⟨c, hc⟩ : ∃ c, c = OMA.S_arxiv_2109_05647.rieszConstant N s := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ((N : ℝ) - 2 * s) / 2 := ⟨_, rfl⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp0 : 0 < p := by rw [hp]; linarith
  have hK0 : 0 ≤ |c| * 5 * p * Real.exp p :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg c) (by norm_num)) hp0.le) (Real.exp_pos p).le
  have hexp : ∀ w : ℝ, |Real.exp w - 1| ≤ |w| * Real.exp |w| := by
    intro w
    have h1 := Real.add_one_le_exp w
    have h2 := Real.add_one_le_exp (-w)
    have hE := Real.exp_pos w
    have hEE : Real.exp w * Real.exp (-w) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : Real.exp w * (1 - w) ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left h2 hE.le]
    have h4 : w * Real.exp w ≤ |w| * Real.exp |w| :=
      mul_le_mul (le_abs_self w) (Real.exp_le_exp.mpr (le_abs_self w)) hE.le (abs_nonneg w)
    have h5 : |w| ≤ |w| * Real.exp |w| :=
      le_mul_of_one_le_right (abs_nonneg w) (Real.one_le_exp (abs_nonneg w))
    rw [abs_le]
    constructor <;> linarith [neg_abs_le w]
  refine ⟨|c| * 5 * p * Real.exp p + 1, by linarith, ?_⟩
  intro M t t' hM ht htt' ω ω' hω hω'
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, u = Real.exp (t - t') := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.exp_pos _
  have hut : u ≤ t ^ (-M) := by
    rw [Real.rpow_def_of_pos ht0, hu]
    exact Real.exp_le_exp.mpr (by linarith)
  have hu8 : u ≤ 1 / 8 := by
    have h1 : u ≤ Real.exp (-Real.log t) := by
      rw [hu]
      exact Real.exp_le_exp.mpr (by linarith [mul_nonneg (sub_nonneg.2 hM) hlog.le])
    rw [Real.exp_neg, Real.exp_log ht0] at h1
    calc u ≤ t⁻¹ := h1
      _ ≤ 1 / 8 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) ht
  obtain ⟨a, ha⟩ : ∃ a, a = inner ℝ ω ω' := ⟨_, rfl⟩
  have ha1 : |a| ≤ 1 := by
    have := abs_real_inner_le_norm ω ω'
    rw [hω, hω', mul_one, ← ha] at this
    exact this
  obtain ⟨x, hx⟩ : ∃ x, x = 1 + u * u - 2 * u * a := ⟨_, rfl⟩
  have he2 : Real.exp (t - t') * Real.exp (t - t') = Real.exp (2 * (t - t')) := by
    rw [← Real.exp_add, two_mul]
  have hk : OMA.S_arxiv_2109_05647.kernel N s (t - t') (inner ℝ ω ω') =
      OMA.S_arxiv_2109_05647.rieszConstant N s /
        (1 + Real.exp (2 * (t - t')) - 2 * Real.exp (t - t') * inner ℝ ω ω') ^
          (((N : ℝ) - 2 * s) / 2) := rfl
  rw [hk, ← he2, ← hu, ← ha, ← hc, ← hp, ← hx]
  -- bounds on x
  have h2ua : |2 * u * a| ≤ 2 * u := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * u)]
    linarith [mul_le_mul_of_nonneg_left ha1 (by linarith : (0 : ℝ) ≤ 2 * u)]
  have huu : u * u ≤ u := by
    linarith [mul_le_mul_of_nonneg_left (by linarith : u ≤ 1) hu0.le]
  have hx1 : |x - 1| ≤ 3 * u := by
    rw [hx, abs_le]
    constructor <;> linarith [(abs_le.mp h2ua).1, (abs_le.mp h2ua).2, mul_self_nonneg u]
  have hx1' := abs_le.mp hx1
  have hxlo : 5 / 8 ≤ x := by linarith [hx1'.1]
  have hxpos : 0 < x := by linarith
  have hl1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hxpos
  have hl2 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hxpos)
  rw [Real.log_inv] at hl2
  have hy : x * x⁻¹ = 1 := mul_inv_cancel₀ hxpos.ne'
  have hy0 : 0 < x⁻¹ := inv_pos.2 hxpos
  have hyle : x⁻¹ ≤ 8 / 5 := by
    linarith [mul_nonneg (sub_nonneg.2 hxlo) hy0.le]
  have hyu : x⁻¹ - 1 ≤ 5 * u := by
    have h1 : 1 - x ≤ 3 * u := by linarith [hx1'.1]
    linarith [mul_le_mul_of_nonneg_left h1 hy0.le, mul_le_mul_of_nonneg_right hyle hu0.le]
  have hL : |Real.log x| ≤ 5 * u := by
    rw [abs_le]
    constructor <;> linarith [hx1'.2]
  have hw : |-(Real.log x * p)| ≤ 5 * p * u := by
    rw [abs_neg, abs_mul, abs_of_pos hp0]
    linarith [mul_le_mul_of_nonneg_right hL hp0.le]
  have hwp : |-(Real.log x * p)| ≤ p := by
    linarith [mul_le_mul_of_nonneg_left hu8 hp0.le]
  have hE := hexp (-(Real.log x * p))
  have hE' : |Real.exp (-(Real.log x * p)) - 1| ≤ 5 * p * Real.exp p * u := by
    calc |Real.exp (-(Real.log x * p)) - 1|
        ≤ |-(Real.log x * p)| * Real.exp |-(Real.log x * p)| := hE
      _ ≤ (5 * p * u) * Real.exp p :=
          mul_le_mul hw (Real.exp_le_exp.mpr hwp) (Real.exp_pos _).le
            (mul_nonneg (by linarith) hu0.le)
      _ = 5 * p * Real.exp p * u := by ring
  have hrw : c / x ^ p - c = c * (Real.exp (-(Real.log x * p)) - 1) := by
    rw [Real.rpow_def_of_pos hxpos, Real.exp_neg, div_eq_mul_inv]
    ring
  have h5 : 0 ≤ 5 * p * Real.exp p :=
    mul_nonneg (by linarith) (Real.exp_pos p).le
  have htM : 0 < t ^ (-M) := Real.rpow_pos_of_pos ht0 _
  rw [hrw, abs_mul]
  calc |c| * |Real.exp (-(Real.log x * p)) - 1| ≤ |c| * (5 * p * Real.exp p * u) :=
        mul_le_mul_of_nonneg_left hE' (abs_nonneg c)
    _ ≤ |c| * (5 * p * Real.exp p * t ^ (-M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hut h5) (abs_nonneg c)
    _ ≤ (|c| * 5 * p * Real.exp p + 1) * t ^ (-M) := by linarith

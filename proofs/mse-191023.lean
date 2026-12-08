import OMAStatements.S_mse_191023
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set
open OMA.S_mse_191023

namespace OMA.S_mse_191023

private def denom (x : ℝ) : ℝ := 1 + x ^ 2
private noncomputable def V (x : ℝ) : ℝ := (x ^ 2 - 3) / denom x ^ 2
private noncomputable def f (x : ℝ) : ℝ := x / denom x
private noncomputable def f₁ (x : ℝ) : ℝ := (1 - x ^ 2) / denom x ^ 2
private noncomputable def h (x : ℝ) : ℝ := x ^ 2 / 3 + 5 / 3 - (8 / 3 : ℝ) / denom x
private noncomputable def h₁ (x : ℝ) : ℝ := 2 * x / 3 + (16 / 3 : ℝ) * x / denom x ^ 2

private lemma denom_pos (x : ℝ) : 0 < denom x := by
  unfold denom
  positivity

private lemma denom_deriv (x : ℝ) : HasDerivAt denom (2 * x) x := by
  refine ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)).congr_deriv ?_
  simp

private lemma f_deriv (x : ℝ) : HasDerivAt f (f₁ x) x := by
  refine ((hasDerivAt_id x).div (denom_deriv x) (denom_pos x).ne').congr_deriv ?_
  simp [f₁, denom]
  ring

private lemma f₁_deriv (x : ℝ) : HasDerivAt f₁ (2 * V x * f x) x := by
  refine (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).div
    ((denom_deriv x).pow 2) (pow_ne_zero _ (denom_pos x).ne')).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq, zero_sub, mul_one]
  unfold V f
  have hn := (denom_pos x).ne'
  field_simp [hn]
  unfold denom
  ring

private lemma h_deriv (x : ℝ) : HasDerivAt h (h₁ x) x := by
  refine (((((hasDerivAt_id x).pow 2).div_const 3).add_const (5 / 3)).sub
    ((hasDerivAt_const x (8 / 3 : ℝ)).div (denom_deriv x) (denom_pos x).ne')).congr_deriv ?_
  simp only [id_eq]
  unfold h₁
  have hn := (denom_pos x).ne'
  field_simp [hn]
  ring

private lemma h₁_deriv (x : ℝ) : HasDerivAt h₁ (2 * V x * h x) x := by
  refine ((((hasDerivAt_id x).const_mul 2).div_const 3).add
    (((hasDerivAt_id x).const_mul (16 / 3)).div ((denom_deriv x).pow 2)
      (pow_ne_zero _ (denom_pos x).ne'))).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq]
  unfold V h
  have hn := (denom_pos x).ne'
  field_simp [hn]
  unfold denom
  ring

private lemma wronskian (x : ℝ) : f x * h₁ x - f₁ x * h x = 1 := by
  unfold f f₁ h h₁
  have hn := (denom_pos x).ne'
  field_simp [hn]
  unfold denom
  ring

private lemma f_integrable : Integrable (fun x => f x ^ 2) := by
  have hc : Continuous f := continuous_id.div (by unfold denom; fun_prop) fun x => (denom_pos x).ne'
  apply integrable_inv_one_add_sq.mono' (hc.pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change f x ^ 2 ≤ (denom x)⁻¹
  calc
    f x ^ 2 = x ^ 2 / denom x ^ 2 := by exact div_pow _ _ _
    _ ≤ denom x / denom x ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      unfold denom
      linarith
    _ = (denom x)⁻¹ := by field_simp [(denom_pos x).ne']

private lemma f_abs (x : ℝ) : |f x| ≤ 1 := by
  have hx : |x| ≤ denom x := by
    unfold denom
    nlinarith [sq_abs x, sq_nonneg (|x| - 1 / 2)]
  unfold f
  rw [abs_div, abs_of_pos (denom_pos x)]
  exact (div_le_one (denom_pos x)).2 hx

private lemma h_lower (x : ℝ) : x ^ 2 / 3 - 1 ≤ h x := by
  have hx : (8 / 3 : ℝ) / denom x ≤ 8 / 3 := by
    apply (div_le_iff₀ (denom_pos x)).2
    unfold denom
    nlinarith [sq_nonneg x]
  unfold h
  linarith

private lemma f_eigen : IsSquareIntegrableEigenfunction V 0 f := by
  have hd : deriv f = f₁ := funext fun x => (f_deriv x).deriv
  refine ⟨?_, f_integrable, ?_⟩
  · unfold f denom
    exact ContDiff.div (by fun_prop) (by fun_prop) fun x => by positivity
  · intro x
    rw [hd, (f₁_deriv x).deriv]
    ring

private lemma const_of_zero_deriv {q : ℝ → ℝ} (hq : ∀ x, HasDerivAt q 0 x)
    (x : ℝ) : q x = q 0 := by
  have h := isOpen_univ.eqOn_of_deriv_eq (f := q) (g := fun _ => (q 0 : ℝ))
    isPreconnected_univ (fun x _ => (hq x).differentiableAt.differentiableWithinAt) (by fun_prop)
    (fun y _ => by rw [(hq y).deriv, deriv_const]) (Set.mem_univ (0 : ℝ)) rfl
  exact h (Set.mem_univ x)

private lemma eigen_vanish {u : ℝ → ℝ} (hu : IsSquareIntegrableEigenfunction V 0 u) : u 0 = 0 := by
  rcases hu with ⟨hs, huInt, huEq⟩
  have huDiff : Differentiable ℝ u := hs.differentiable (by norm_num)
  have huDiff' : Differentiable ℝ (deriv u) := by
    have hs' : ContDiff ℝ (1 + 1) u := by rwa [one_add_one_eq_two]
    exact hs'.deriv'.differentiable one_ne_zero
  have huDeriv (x : ℝ) : deriv (deriv u) x = 2 * V x * u x := by
    linarith [huEq x]
  let a : ℝ → ℝ := fun x => h₁ x * u x - h x * deriv u x
  let b : ℝ → ℝ := fun x => f x * deriv u x - f₁ x * u x
  have ha (x : ℝ) : HasDerivAt a 0 x := by
    refine (((h₁_deriv x).mul (huDiff x).hasDerivAt).sub
      ((h_deriv x).mul (huDiff' x).hasDerivAt)).congr_deriv ?_
    rw [huDeriv]
    ring
  have hb (x : ℝ) : HasDerivAt b 0 x := by
    refine (((f_deriv x).mul (huDiff' x).hasDerivAt).sub
      ((f₁_deriv x).mul (huDiff x).hasDerivAt)).congr_deriv ?_
    rw [huDeriv]
    ring
  have hrep (x : ℝ) : u x = a 0 * f x + b 0 * h x := by
    rw [← const_of_zero_deriv ha x, ← const_of_zero_deriv hb x]
    change u x = (h₁ x * u x - h x * deriv u x) * f x +
      (f x * deriv u x - f₁ x * u x) * h x
    linear_combination -u x * wronskian x
  have hb0 : b 0 = - u 0 := by norm_num [b, f, f₁, denom]
  by_contra hz
  have hbp : 0 < |b 0| := abs_pos.mpr (by rwa [hb0, neg_ne_zero])
  let R : ℝ := 3 * ((1 + |a 0|) / |b 0| + 1) + 1
  have hR : 1 ≤ R := by
    have hn : 0 ≤ 3 * ((1 + |a 0|) / |b 0| + 1) := by positivity
    dsimp [R]
    linarith
  have hbound {x : ℝ} (hx : x ∈ Ioi R) : 1 ≤ u x ^ 2 := by
    have hRx : R < x := hx
    have hx1 : 1 ≤ x := hR.trans hRx.le
    have hxs : x ≤ x ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (le_trans zero_le_one hx1)]
    have ht : (1 + |a 0|) / |b 0| ≤ h x := by
      have low := h_lower x
      dsimp [R] at hRx
      linarith
    have hw : 1 + |a 0| ≤ h x * |b 0| := (div_le_iff₀ hbp).mp ht
    have hh : 0 ≤ h x := le_trans (by positivity) ht
    have ht' : |b 0| * h x ≤ |u x| + |a 0| := calc
      |b 0| * h x = |b 0 * h x| := by rw [abs_mul, abs_of_nonneg hh]
      _ = |u x - a 0 * f x| := by rw [hrep x]; ring_nf
      _ ≤ |u x| + |a 0 * f x| := abs_sub _ _
      _ ≤ |u x| + |a 0| := by
        rw [abs_mul]
        exact add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) (f_abs x)) _
    have hunit : 1 ≤ |u x| := by linarith
    rw [← sq_abs (u x)]
    nlinarith [sq_nonneg (|u x| - 1)]
  have hI : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioi R)) := by
    apply huInt.integrableOn.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa using hbound hx
  have hfin := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).1 hI
  have hmass := hfin.measure_univ_lt_top
  simp at hmass

end OMA.S_mse_191023

theorem OMA.solution : type_of% @OMA.S_mse_191023.main := by
  refine ⟨V, 0, 0, ?_, ⟨3, ?_⟩, ⟨f, f_eigen, ?_⟩, fun _ hu => eigen_vanish hu⟩
  · unfold V denom
    exact Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity
  · intro x
    unfold V
    rw [abs_div, abs_of_pos (pow_pos (denom_pos x) _)]
    apply (div_le_iff₀ (pow_pos (denom_pos x) _)).2
    rw [abs_le]
    unfold denom
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  · intro hz
    have h := congrFun hz 1
    norm_num [f, denom] at h

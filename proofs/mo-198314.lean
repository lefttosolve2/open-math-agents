import OMAStatements.S_mo_198314
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_198314 MeasureTheory
namespace AffineChain

lemma affine (c x : ℝ) : line c x = (1 - c) + (2*c)*x := by
  unfold line
  ring

lemma norm_line (c : ℝ) : (∫ x in (0 : ℝ)..1, line c x) = 1 := by
  simp_rw [affine]
  have h : IntervalIntegrable (fun x => x) volume (0 : ℝ) 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_add intervalIntegrable_const (h.const_mul (2*c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    integral_id, smul_eq_mul]
  ring

lemma line_int (c : ℝ) : IntervalIntegrable (line c) volume 0 1 := by
  unfold line
  apply Continuous.intervalIntegrable
  fun_prop

lemma firstMoment (c : ℝ) : moment (line c) = 1/2 + c/6 := by
  have h : IntervalIntegrable (fun x => x) volume (0 : ℝ) 1 :=
    continuous_id.intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun x => x^2) volume (0 : ℝ) 1 :=
    (continuous_id.pow 2).intervalIntegrable 0 1
  have he (x : ℝ) : line c x * x = (1 - c)*x + (2*c)*x^2 := by
    rw [affine]
    ring
  unfold moment
  simp_rw [he]
  rw [intervalIntegral.integral_add (h.const_mul (1-c)) (h₂.const_mul (2*c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num
  ring

lemma step (a b : ℝ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hm : (∫ x in (0 : ℝ)..1, f x) = 1) :
    update a b f = line (a + b * moment f) := by
  funext y
  have h : IntervalIntegrable (fun x => f x * x) volume (0 : ℝ) 1 :=
    hf.mul_continuousOn continuous_id.continuousOn
  have he (x : ℝ) : f x * kernel a b x y =
      f x * (1 + a * (2*y - 1)) + f x * x * (b * (2*y - 1)) := by
    unfold kernel line
    ring
  unfold update
  simp_rw [he]
  rw [intervalIntegral.integral_add (hf.mul_const _) (h.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hm]
  unfold line moment
  ring
lemma line_density {c : ℝ} (hc : |c| ≤ 1) : Density (line c) := by
  refine ⟨line_int c, norm_line c, ?_⟩
  intro x hx
  have hx' : |2*x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hb : |c * (2*x - 1)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hc hx' (abs_nonneg _) zero_le_one).trans (by norm_num)
  unfold line
  linarith [(abs_le.mp hb).1]

lemma endpoint {a b x : ℝ} (ha : |a| ≤ 1) (hab : |a+b| ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : |a + b*x| ≤ 1 := by
  obtain ⟨a₀, a₁⟩ := abs_le.mp ha
  obtain ⟨b₀, b₁⟩ := abs_le.mp hab
  have h : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_right a₀ h, mul_le_mul_of_nonneg_right b₀ hx.1]
  · linarith [mul_le_mul_of_nonneg_right a₁ h, mul_le_mul_of_nonneg_right b₁ hx.1]

lemma fixed {a b c : ℝ} (hb : 0 < 6-b) :
    (a + b * (1/2 + c/6) = c) ↔ c = stationaryCoeff a b := by
  unfold stationaryCoeff
  rw [eq_div_iff hb.ne']
  constructor <;> intro h <;> linarith

end AffineChain

open AffineChain

theorem OMA.solution : type_of% @OMA.S_mo_198314.main := by
  intro a b ha hab
  obtain ⟨a₀, a₁⟩ := abs_le.mp ha
  obtain ⟨b₀, b₁⟩ := abs_le.mp hab
  have hb : 0 < 6-b := by linarith
  have hc : |stationaryCoeff a b| ≤ 1 := by
    unfold stationaryCoeff
    rw [abs_le, le_div_iff₀ hb, div_le_iff₀ hb]
    constructor <;> linarith
  have eq : a + b * (1/2 + stationaryCoeff a b/6) = stationaryCoeff a b :=
    (fixed hb).mpr rfl
  refine ⟨fun x hx => line_density (endpoint ha hab hx), line_density hc, ?_, ?_, ?_⟩
  · rw [step a b (line_int _) (norm_line _), firstMoment, eq]
  · intro f hf hstat
    let c := a + b * moment f
    have hline : Set.EqOn f (line c) (Set.Icc 0 1) := by
      rw [step a b hf.1 hf.2.1] at hstat
      exact hstat.symm
    have hm : moment f = 1/2 + c/6 := by
      rw [← firstMoment]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      exact congrArg (fun z : ℝ => z * x) (hline hx)
    have he : c = stationaryCoeff a b := by
      apply (fixed hb).mp
      rw [← hm]
    rw [← he]
    exact hline
  · intro f hf n
    induction n with
    | zero => simpa using step a b hf.1 hf.2.1
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, step a b (line_int _) (norm_line _), firstMoment]
      congr 1
      rw [pow_succ]
      linarith

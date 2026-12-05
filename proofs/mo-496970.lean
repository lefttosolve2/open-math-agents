import OMAStatements.S_mo_496970
import Mathlib

open MeasureTheory Complex OMA.S_mo_496970 in
theorem OMA.mo496970_le (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ 2 := by
  have h1 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      linarith [norm_charFun_le_one (μ := (μ : Measure ℝ)) t,
        norm_charFun_le_one (μ := (ν : Measure ℝ)) t])
  have h2 : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  nlinarith

open MeasureTheory Complex OMA.S_mo_496970 in
theorem OMA.mo496970_bdd (μ ν : ProbabilityMeasure ℝ) :
    BddAbove (Set.range fun t : ℝ =>
      ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact OMA.mo496970_le μ ν t

open MeasureTheory Complex OMA.S_mo_496970 in
theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    exact le_ciSup_of_le (OMA.mo496970_bdd μ ν) 0
      (div_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  · intro μ ν
    constructor
    · intro h
      have hall : ∀ t, charFun (μ : Measure ℝ) t = charFun (ν : Measure ℝ) t := by
        intro t
        have h1 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)
            ≤ fourierDist μ ν := le_ciSup (OMA.mo496970_bdd μ ν) t
        rw [h] at h1
        have h0 : 0 ≤ ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ /
            Real.exp (2 * |t|) := div_nonneg (norm_nonneg _) (Real.exp_pos _).le
        have heq := le_antisymm h1 h0
        rw [div_eq_zero_iff] at heq
        rcases heq with h3 | h3
        · exact sub_eq_zero.mp (norm_eq_zero.mp h3)
        · exact absurd h3 (Real.exp_pos _).ne'
      exact ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun (funext hall))
    · rintro rfl
      simp [fourierDist]
  · intro μ ν
    unfold fourierDist
    congr 1
    funext t
    rw [norm_sub_rev]
  · intro μ ν ξ
    apply ciSup_le
    intro t
    calc ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|)
        ≤ ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) +
          ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            (Real.exp_pos _).le
      _ ≤ fourierDist μ ν + fourierDist ν ξ :=
          add_le_add (le_ciSup (OMA.mo496970_bdd μ ν) t) (le_ciSup (OMA.mo496970_bdd ν ξ) t)
  · intro n C μ ν _ _ _ _ hT
    apply ciSup_le
    intro t
    have hd : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (t * z * I)) (Metric.ball 0 2) :=
      (by fun_prop : Differentiable ℂ (fun z : ℂ => Complex.exp (t * z * I))).differentiableOn
    have hb : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖Complex.exp (t * z * I)‖ ≤ Real.exp (2 * |t|) := by
      intro z hz
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (↑t * z * I).re = -(t * z.im) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      have hz' : ‖z‖ < 2 := by simpa using hz
      have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have h4 : -(t * z.im) ≤ |t * z.im| := neg_le_abs _
      rw [abs_mul] at h4
      nlinarith [abs_nonneg t, abs_nonneg z.im]
    have hf := hT (fun z : ℂ => Complex.exp (t * z * I)) (Real.exp (2 * |t|)) hd hb
    rw [div_le_iff₀ (Real.exp_pos _), charFun_apply_real, charFun_apply_real]
    exact hf

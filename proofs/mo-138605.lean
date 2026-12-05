import OMAStatements.S_mo_138605
import Mathlib

open MeasureTheory Set
open scoped MeasureTheory ProbabilityTheory ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138605.main) := by
  intro h
  let ν : Measure Bool := Measure.dirac true + Measure.dirac false
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • ν
  let : IsProbabilityMeasure μ := ⟨by simp [μ, ν, ← two_mul, ENNReal.mul_inv_cancel]⟩
  let F : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    ⟨fun n => if n < 3 then ⊥ else inferInstance,
      fun i j hij => by
        by_cases hi : i < 3
        · simp [hi]
        · have hj : ¬j < 3 := by omega
          simp [hi, hj],
      fun i => by split_ifs <;> simp⟩
  let Z (b : Bool) : ℝ := if b then 1 else -1
  let Y (n : ℕ) : Bool → ℝ := if n < 3 then 0 else Z
  have hcalc (f : Bool → ℝ) : (∫ b, f b ∂μ) = (f true + f false) / 2 := by
    rw [show μ = (2 : ℝ≥0∞)⁻¹ • ν from rfl, integral_smul_measure]
    unfold ν
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp [integral_dirac, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hZint : Integrable Z μ := Integrable.of_finite
  have hZ : (∫ b, Z b ∂μ) = 0 := by
    norm_num [hcalc, Z]
  have hadapt : StronglyAdapted F Y := by
    intro i
    by_cases hi : i < 3
    · have he : Y i = fun _ : Bool => (0 : ℝ) := by simp [Y, hi, Pi.zero_def]
      rw [he]
      exact stronglyMeasurable_const
    · have hF : F i = (inferInstance : MeasurableSpace Bool) := if_neg hi
      have he : Y i = Z := if_neg hi
      rw [hF, he]
      exact (Measurable.of_discrete : Measurable Z).stronglyMeasurable
  have hM : Martingale Y F μ := by
    refine ⟨hadapt, fun i j hij => ?_⟩
    by_cases hi : i < 3
    · change μ[Y j | if i < 3 then ⊥ else inferInstance] =ᵐ[μ] Y i
      rw [if_pos hi, condExp_bot]
      by_cases hj : j < 3 <;> simp [Y, hi, hj, hZ, Pi.zero_def]
    · have hj : ¬j < 3 := by omega
      have he : Y j = Y i := by simp [Y, hi, hj]
      rw [he, condExp_of_stronglyMeasurable (F.le i) (hadapt i)]
      simpa [Y, hi] using hZint
  let A : Set Bool := {true}
  have hm : MeasurableSet A := MeasurableSet.singleton _
  have hbad := h μ F Y hM.supermartingale 1 (fun _ => 2) (fun _ => 3) A (by decide)
    (isStoppingTime_const F 2) (isStoppingTime_const F 3)
    (fun _ => by decide) (fun _ => by decide) hm (fun _ _ => by decide)
    Integrable.of_finite Integrable.of_finite
  change μ[A.indicator Z | ⊥] ≤ᵐ[μ] μ[A.indicator (0 : Bool → ℝ) | ⊥] at hbad
  simp only [condExp_bot, indicator_zero', hcalc] at hbad
  have hpos : A.indicator Z true = 1 := by simp [A, Z]
  have hneg : A.indicator Z false = 0 := by simp [A]
  rw [hpos, hneg] at hbad
  have hfalse : ∀ᵐ b ∂μ, False := hbad.mono (fun _ hb => by norm_num at hb)
  exact (NeZero.ne μ) (by simpa using hfalse)

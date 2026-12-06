import OMAStatements.S_mo_410318
import Mathlib.Tactic

/-!
# Proof of mo-410318

Proves `OMA.S_mo_410318.main` by taking `P false = P true` to be the pushforward
of `gaussianReal 0 1` along the constant-sequence embedding `z ↦ (fun _ => z)`,
with `Q false i = i + 1`, `Q true i = i + 2`, and `d a x i = Real.sqrt (Q a i) * x (a, i)`.
Because `P false = P true = P₀`, for any measurable estimator `T`,
`P₀ {x | T x ≠ false} + P₀ {x | T x ≠ true} = 1`, so one exceeds `1 / 2`.
-/

namespace OMA.Proof.mo_410318

open OMA.S_mo_410318 MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

end OMA.Proof.mo_410318

open OMA.S_mo_410318 MeasureTheory ProbabilityTheory in
open scoped ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_410318.main := by
  let φ : ℝ → (Bool × ℕ → ℝ) := fun z _ => z
  have hφ_meas : Measurable φ := measurable_pi_lambda _ fun _ => measurable_id
  let P₀ : Measure (Bool × ℕ → ℝ) := Measure.map φ (gaussianReal 0 1)
  have : IsProbabilityMeasure P₀ := Measure.isProbabilityMeasure_map hφ_meas.aemeasurable
  let P : Bool → Measure (Bool × ℕ → ℝ) := fun _ => P₀
  let Q : Bool → ℕ → ℝ≥0 := fun b i => if b then (i + 2 : ℕ) else (i + 1 : ℕ)
  let d : Bool → (Bool × ℕ → ℝ) → ℕ → ℝ := fun a x i => Real.sqrt (Q a i) * x (a, i)
  refine ⟨P, d, Q, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro _; infer_instance
  · intro a i
    exact (measurable_pi_apply (a, i)).const_mul _
  · intro a i
    cases a <;> simp [Q]
  · intro a i j hij
    cases a <;> simp only [Q, ↓reduceIte, Bool.false_eq_true] <;> norm_cast <;> omega
  · intro i
    simp [Q]
  · intro a i
    have hd_meas : Measurable (fun x : Bool × ℕ → ℝ => d a x i) :=
      (measurable_pi_apply (a, i)).const_mul _
    rw [show P a = Measure.map φ (gaussianReal 0 1) from rfl,
      Measure.map_map hd_meas hφ_meas]
    change Measure.map (fun z : ℝ => Real.sqrt (Q a i) * z) (gaussianReal 0 1) =
      gaussianReal 0 (Q a i)
    have hmul := gaussianReal_map_const_mul (Real.sqrt (Q a i)) (μ := 0) (v := 1)
    rw [mul_zero] at hmul
    rw [hmul]
    congr 1
    ext
    simp only [NNReal.coe_mk, mul_one, Real.sq_sqrt (NNReal.coe_nonneg _)]
  · intro T hT
    have hmF : MeasurableSet {x : Bool × ℕ → ℝ | T x ≠ false} := by
      have heq : {x : Bool × ℕ → ℝ | T x ≠ false} = T ⁻¹' ({true} : Set Bool) := by
        ext x; cases T x <;> simp
      rw [heq]
      exact hT MeasurableSet.of_discrete
    have hcomp : {x : Bool × ℕ → ℝ | T x ≠ true} = {x | T x ≠ false}ᶜ := by
      ext x; cases T x <;> simp
    have hsum : P₀ {x | T x ≠ false} + P₀ {x | T x ≠ true} = 1 := by
      rw [hcomp, measure_compl hmF (measure_ne_top P₀ _), measure_univ]
      exact add_tsub_cancel_of_le (measure_mono (Set.subset_univ _)|>.trans (measure_univ.le))
    by_contra hlt
    push Not at hlt
    have h0 := hlt false
    have h1 := hlt true
    change P₀ {x | T x ≠ false} < 1 / 2 at h0
    change P₀ {x | T x ≠ true} < 1 / 2 at h1
    have hlt1 : P₀ {x | T x ≠ false} + P₀ {x | T x ≠ true} < 1 / 2 + 1 / 2 :=
      ENNReal.add_lt_add h0 h1
    have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
    rw [hsum, hhalf] at hlt1
    exact lt_irrefl 1 hlt1

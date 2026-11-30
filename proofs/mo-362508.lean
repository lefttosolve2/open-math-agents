import OMAStatements.S_mo_362508
import Mathlib

/-!
Disproof of MathOverflow 362508 as stated: pathwise differentiability of a stochastic flow does
not make `x ↦ E f(X_t(x))` differentiable. Domination of the derivatives is missing.

Take `Ω = ℝ` with the uniform probability `P` on `[0, 1]`, `E = ℝ`, `f = id` and
`X ω t x = ω / √(x² + ω²)` (independent of `t`).
- *Slices.* Each `x ↦ X ω t x` is smooth: for `ω = 0` it is identically `0`.
- *Integrable.* `|X| ≤ 1`, so every `X · t x` is integrable.
- *The integral.* `∂/∂ω √(x² + ω²) = X ω t x` on `(0, 1)`, so `∫ X ω t x dP = √(x² + 1) - |x|`.
  This is not differentiable at `0`, since `|·|` is not.
-/

open OMA.S_mo_362508
open MeasureTheory Set

namespace OMA.P362508

/-- `ω / √(x² + ω²)`. -/
noncomputable def k (ω x : ℝ) : ℝ := ω / Real.sqrt (x ^ 2 + ω ^ 2)

lemma k_diff (ω : ℝ) : Differentiable ℝ (k ω) := by
  by_cases hω : ω = 0
  · subst hω
    have : k 0 = fun _ => 0 := by funext x; simp [k]
    rw [this]; exact differentiable_const 0
  · intro x
    have hω2 : 0 < ω ^ 2 := by positivity
    have hpos : 0 < x ^ 2 + ω ^ 2 := by nlinarith [sq_nonneg x]
    unfold k
    exact (differentiableAt_const ω).div
      ((by fun_prop : DifferentiableAt ℝ (fun y : ℝ => y ^ 2 + ω ^ 2) x).sqrt hpos.ne')
      (Real.sqrt_pos.2 hpos).ne'

lemma k_abs_le (ω x : ℝ) : |k ω x| ≤ 1 := by
  unfold k
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ (Real.abs_le_sqrt (by nlinarith [sq_nonneg x]))
    (Real.sqrt_nonneg _)

lemma k_meas : Measurable (fun p : ℝ × NNReal × ℝ => k p.1 p.2.2) := by
  unfold k; fun_prop

lemma k_meas' (x : ℝ) : Measurable (fun ω : ℝ => k ω x) := by
  unfold k; fun_prop

/-- The uniform probability on `[0, 1]`. -/
noncomputable def P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure P := ⟨by simp [P]⟩

lemma k_int (x : ℝ) : Integrable (fun ω => k ω x) P :=
  Integrable.of_bound (k_meas' x).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact k_abs_le ω x)

lemma integral_k (x : ℝ) : ∫ ω, k ω x ∂P = Real.sqrt (x ^ 2 + 1) - |x| := by
  have hint : IntervalIntegrable (fun ω => k ω x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h : IntegrableOn (fun ω => k ω x) (Icc (0 : ℝ) 1) := k_int x
    exact h.mono_set Ioc_subset_Icc_self
  have hFTC : ∫ ω in (0 : ℝ)..1, k ω x =
      Real.sqrt (x ^ 2 + 1 ^ 2) - Real.sqrt (x ^ 2 + 0 ^ 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun ω : ℝ => Real.sqrt (x ^ 2 + ω ^ 2)) zero_le_one
    · exact (by fun_prop : Continuous fun ω : ℝ => Real.sqrt (x ^ 2 + ω ^ 2)).continuousOn
    · intro ω hω
      have hω0 : 0 < ω := hω.1
      have hpos : 0 < x ^ 2 + ω ^ 2 := by nlinarith [sq_nonneg x]
      have hg : HasDerivAt (fun y : ℝ => x ^ 2 + y ^ 2) (2 * ω) ω := by
        simpa using (hasDerivAt_pow 2 ω).const_add (x ^ 2)
      have h := hg.sqrt hpos.ne'
      have hs : Real.sqrt (x ^ 2 + ω ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      refine h.congr_deriv ?_
      unfold k
      field_simp
    · exact hint
  calc ∫ ω, k ω x ∂P = ∫ ω in Icc (0 : ℝ) 1, k ω x := rfl
    _ = ∫ ω in Ioc (0 : ℝ) 1, k ω x := integral_Icc_eq_integral_Ioc
    _ = ∫ ω in (0 : ℝ)..1, k ω x := (intervalIntegral.integral_of_le zero_le_one).symm
    _ = _ := by rw [hFTC]; simp [Real.sqrt_sq_eq_abs]

end OMA.P362508

open OMA.P362508 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362508.main) := by
  intro h
  have hd := h ℝ P ℝ (fun ω _ x => k ω x) k_meas (fun ω _ => k_diff ω) id differentiable_id
    (fun _ x => k_int x) 0
  have heq : (fun x => ∫ ω, id (k ω x) ∂P) = fun x => Real.sqrt (x ^ 2 + 1) - |x| := by
    funext x
    simpa using integral_k x
  rw [heq] at hd
  apply not_differentiableAt_abs_zero
  have h1 : DifferentiableAt ℝ (fun x : ℝ => Real.sqrt (x ^ 2 + 1)) 0 :=
    (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => x ^ 2 + 1) 0).sqrt (by norm_num)
  have h2 := h1.sub (hd 0)
  have h3 : (abs : ℝ → ℝ) =
      (fun x : ℝ => Real.sqrt (x ^ 2 + 1)) - (fun x : ℝ => Real.sqrt (x ^ 2 + 1) - |x|) := by
    funext x; simp
  rw [h3]
  exact h2

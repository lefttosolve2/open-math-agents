import OMAStatements.S_mo_186728
import Mathlib

/-!
Disproof of the vector-valued McDiarmid inequality formalised from MathOverflow question 186728
(https://mathoverflow.net/questions/186728): for functions with values in a general normed
space, bounded differences `c i` do NOT give `P(‖f - 𝔼 f‖ > t) ≤ exp(-2 t² / ∑ c_i²)`.

Counterexample: `n = 4` independent fair coins `x_i ∈ Bool`, `M = ℓ¹(Fin 4)` (`PiLp 1`), and
`f x = (1[x_0], 1[x_1], 1[x_2], 1[x_3])`. Changing one coordinate moves `f` by at most `1` in
`ℓ¹`, so `c i = 1` and `∑ c_i² = 4`. The mean is `𝔼 f = (1/2, 1/2, 1/2, 1/2)`, hence
`‖f x - 𝔼 f‖₁ = 4 · (1/2) = 2` for EVERY `x`: the deviation does not concentrate at all.
At `t = 3/2` the event `‖f - 𝔼 f‖ > t` has probability `1`, while the claimed bound is
`exp(-2 (3/2)² / 4) = exp(-9/8) ≈ 0.325`.

This is a genuine failure and not an artefact of a missing constant: the probability `1` also
exceeds the two-sided real-valued McDiarmid bound `2 exp(-2 t² / ∑ c_i²) = 2 exp(-9/8) ≈ 0.649`
(see `two_sided_bound_lt_one`). In general the instance with `n` coins has `‖f - 𝔼 f‖₁ = n/2`
surely, against a tail bound that decays like `exp(-n/2)`; the norm of a vector-valued function
concentrates around its own mean `𝔼 ‖f - 𝔼 f‖`, not around `0`.

AI-assisted (Claude). Credit @timlantin. MO 186728.
-/

namespace OMA.P186728

open MeasureTheory

/-- The fair coin on `Bool`. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance coin_prob : IsProbabilityMeasure coin := ⟨by
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

/-- The indicator of `true`. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

theorem integral_ind : ∫ b, ind b ∂coin = 1 / 2 := by
  have h : ∀ b : Bool, Integrable ind (Measure.dirac b) := fun b => Integrable.of_finite
  rw [coin, integral_smul_measure, integral_add_measure (h _) (h _), integral_dirac,
    integral_dirac]
  simp [ind]

/-- `f x = (1[x_0], …, 1[x_3]) ∈ ℓ¹(Fin 4)`. -/
noncomputable def f (x : Fin 4 → Bool) : PiLp 1 (fun _ : Fin 4 => ℝ) :=
  WithLp.toLp 1 (fun i => ind (x i))

theorem f_apply (x : Fin 4 → Bool) (i : Fin 4) : f x i = ind (x i) := rfl

theorem abs_ind_sub_le (a b : Bool) : |ind a - ind b| ≤ 1 := by
  cases a <;> cases b <;> simp [ind]

/-- Bounded differences with `c i = 1`. -/
theorem bdd_diff (x : Fin 4 → Bool) (i : Fin 4) (y : Bool) :
    ‖f x - f (Function.update x i y)‖ ≤ 1 := by
  rw [PiLp.norm_eq_of_L1]
  calc ∑ j, ‖(f x - f (Function.update x i y)) j‖
      ≤ ∑ j : Fin 4, (if j = i then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [PiLp.sub_apply, f_apply, f_apply, Real.norm_eq_abs]
        by_cases hj : j = i
        · rw [if_pos hj]; exact abs_ind_sub_le _ _
        · rw [if_neg hj, Function.update_of_ne hj]; simp
    _ = 1 := by simp

/-- The mean of `f` is `(1/2, 1/2, 1/2, 1/2)`. -/
theorem integral_f_apply (i : Fin 4) :
    (∫ z, f z ∂(Measure.pi fun _ : Fin 4 => coin)) i = 1 / 2 := by
  have hint : Integrable f (Measure.pi fun _ : Fin 4 => coin) := Integrable.of_finite
  have h1 := (PiLp.proj (𝕜 := ℝ) 1 (fun _ : Fin 4 => ℝ) i).integral_comp_comm hint
  have h2 : (∫ z, f z ∂(Measure.pi fun _ : Fin 4 => coin)) i
      = ∫ z : Fin 4 → Bool, ind (z i) ∂(Measure.pi fun _ : Fin 4 => coin) := h1.symm
  rw [h2, ← integral_ind]
  have hmp := measurePreserving_eval (fun _ : Fin 4 => coin) i
  have h3 := integral_map (μ := Measure.pi fun _ : Fin 4 => coin) (φ := Function.eval i)
    hmp.measurable.aemeasurable (f := ind) (Measurable.of_discrete (f := ind)).aestronglyMeasurable
  rw [hmp.map_eq] at h3
  exact h3.symm

/-- The deviation is surely `2`. -/
theorem norm_dev (x : Fin 4 → Bool) :
    ‖f x - ∫ z, f z ∂(Measure.pi fun _ : Fin 4 => coin)‖ = 2 := by
  rw [PiLp.norm_eq_of_L1]
  have h : ∀ j : Fin 4, ‖(f x - ∫ z, f z ∂(Measure.pi fun _ : Fin 4 => coin)) j‖ = 1 / 2 := by
    intro j
    rw [PiLp.sub_apply, integral_f_apply, f_apply, Real.norm_eq_abs]
    cases x j <;> norm_num [ind]
  simp only [h]
  norm_num

/-- Honesty check: at `n = 4`, `t = 3/2`, `c i = 1`, even the two-sided McDiarmid bound
`2 exp(-2 t² / ∑ c_i²)` is `< 1`, whereas the event has probability `1`. -/
theorem two_sided_bound_lt_one :
    2 * Real.exp (-2 * (3 / 2 : ℝ) ^ 2 / ∑ _i : Fin 4, (1 : ℝ) ^ 2) < 1 := by
  have h : (-2 * (3 / 2 : ℝ) ^ 2 / ∑ _i : Fin 4, (1 : ℝ) ^ 2) = -(9 / 8) := by norm_num
  rw [h, Real.exp_neg]
  have h2 : (9 / 8 : ℝ) + 1 ≤ Real.exp (9 / 8) := Real.add_one_le_exp _
  have hpos : (0 : ℝ) < Real.exp (9 / 8) := Real.exp_pos _
  rw [← div_eq_mul_inv, div_lt_one hpos]
  linarith

end OMA.P186728

open MeasureTheory OMA.P186728 in
theorem OMA.disproof : ¬(type_of% @OMA.S_mo_186728.main) := by
  intro H
  have h := H 4 Bool (fun _ => coin) (fun _ => inferInstance) (PiLp 1 (fun _ : Fin 4 => ℝ)) f
    (fun _ => 1) StronglyMeasurable.of_discrete (fun x i y => bdd_diff x i y) (3 / 2) (by norm_num)
  have hset : {x : Fin 4 → Bool |
      (3 / 2 : ℝ) < ‖f x - ∫ z, f z ∂(Measure.pi fun _ : Fin 4 => coin)‖} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, norm_dev]
    norm_num
  rw [hset, measure_univ] at h
  have hlt : ENNReal.ofReal (Real.exp (-2 * (3 / 2 : ℝ) ^ 2 / ∑ _i : Fin 4, (1 : ℝ) ^ 2)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    have := two_sided_bound_lt_one
    have hpos := Real.exp_pos (-2 * (3 / 2 : ℝ) ^ 2 / ∑ _i : Fin 4, (1 : ℝ) ^ 2)
    linarith
  exact absurd h (not_le.mpr hlt)

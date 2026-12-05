import OMAStatements.S_mo_214942

/-!
# Decay of the one-dimensional Euclidean heat kernel times polynomials

We prove `OMA.S_mo_214942.main`: for every `t > 0` and `m : ℕ`,
`|x|^m * (exp (-x^2 / (4 * t)) / sqrt (4 * pi * t)) -> 0` along `cocompact ℝ`.

Bound `|x|^m <= 1 + (x^2)^m = 1 + (4 * t)^m * (x^2 / (4 * t))^m`, apply
`Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero` to `u(x) = x^2 / (4 * t) -> atTop`,
and squeeze.
-/

open Filter
open scoped Topology

namespace OMA.P_mo_214942

private lemma abs_pow_le_one_add_sq_pow (x : ℝ) (m : ℕ) :
    |x| ^ m ≤ 1 + (x ^ 2) ^ m := by
  by_cases hx : |x| ≤ 1
  · have h1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    have h2 : 0 ≤ (x ^ 2) ^ m := pow_nonneg (sq_nonneg x) m
    linarith
  · have hx1 : 1 ≤ |x| := le_of_not_ge hx
    have hpow : |x| ^ m ≤ |x| ^ (2 * m) :=
      pow_le_pow_right₀ hx1 (by omega)
    have hsq : |x| ^ (2 * m) = (x ^ 2) ^ m := by
      rw [pow_mul, sq_abs]
    have h1 : |x| ^ m ≤ (x ^ 2) ^ m := hpow.trans_eq hsq
    linarith

private lemma tendsto_sq_div_cocompact (t : ℝ) (ht : 0 < t) :
    Tendsto (fun x : ℝ => x ^ 2 / (4 * t)) (cocompact ℝ) atTop := by
  have hnorm : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := by
    simp_rw [← Real.norm_eq_abs]
    exact tendsto_norm_cocompact_atTop
  have hsq : Tendsto (fun x : ℝ => x ^ 2) (cocompact ℝ) atTop := by
    have h := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm
    simpa only [Function.comp_def, sq_abs] using h
  exact hsq.atTop_div_const (by linarith)

end OMA.P_mo_214942

/-- Proof of `OMA.S_mo_214942.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  let u : ℝ → ℝ := fun x => x ^ 2 / (4 * t)
  have hu : Tendsto u (cocompact ℝ) atTop :=
    OMA.P_mo_214942.tendsto_sq_div_cocompact t ht
  have hexp0 : Tendsto (fun x : ℝ => Real.exp (-u x)) (cocompact ℝ) (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp hu
  have hexpm : Tendsto (fun x : ℝ => u x ^ m * Real.exp (-u x)) (cocompact ℝ) (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hu
  have hbound : Tendsto
      (fun x : ℝ => Real.exp (-u x) + (4 * t) ^ m * (u x ^ m * Real.exp (-u x)))
      (cocompact ℝ) (𝓝 0) := by
    simpa using hexp0.add (hexpm.const_mul ((4 * t) ^ m))
  have hcore : Tendsto
      (fun x : ℝ => |x| ^ m * Real.exp (-x ^ 2 / (4 * t))) (cocompact ℝ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound ?_ ?_
    · intro x
      exact mul_nonneg (pow_nonneg (abs_nonneg x) m) (Real.exp_pos _).le
    · intro x
      have h1 := OMA.P_mo_214942.abs_pow_le_one_add_sq_pow x m
      have h2 : (x ^ 2) ^ m = (4 * t) ^ m * u x ^ m := by
        dsimp [u]
        have ht0 : 4 * t ≠ 0 := by linarith
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m ht0)]
      have h3 : |x| ^ m ≤ 1 + (4 * t) ^ m * u x ^ m := h2 ▸ h1
      have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-u x)).le
      have hexp_eq : -x ^ 2 / (4 * t) = -u x := by
        dsimp [u]
        ring
      dsimp only
      rw [hexp_eq]
      linarith
  have hdiv : Tendsto
      (fun x : ℝ => (|x| ^ m * Real.exp (-x ^ 2 / (4 * t))) / Real.sqrt (4 * Real.pi * t))
      (cocompact ℝ) (𝓝 (0 / Real.sqrt (4 * Real.pi * t))) :=
    hcore.div_const (Real.sqrt (4 * Real.pi * t))
  simpa [zero_div, mul_div_assoc'] using hdiv

import OMAStatements.S_arxiv_1801_07206
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1801.07206`: Energy decay for the linear pseudo-backstepping target

For every `t > 0`, completing the square gives
`-(q t) ^ 2 / 2 + q t * inner ℝ k (w t) ≤ (inner ℝ k (w t)) ^ 2 / 2`,
and Cauchy–Schwarz (`abs_real_inner_le_norm`) gives
`(inner ℝ k (w t)) ^ 2 ≤ ‖k‖ ^ 2 * ‖w t‖ ^ 2`.
Combining this with the assumed differential inequality yields `D t / 2 + α * E t ≤ 0` for
`α = lam - ‖k‖ ^ 2 / 2`.

Consequently, the weighted energy `g s = E s * Real.exp (2 * α * s)` is continuous on `[0, ∞)` and
has nonpositive derivative `(D s + 2 * α * E s) * Real.exp (2 * α * s) ≤ 0` on `(0, ∞)`. By
`antitoneOn_of_deriv_nonpos`, `g t ≤ g 0 = E 0` for all `t ≥ 0`, which rearranges to
`E t ≤ E 0 * Real.exp (-2 * α * t)`.
-/

namespace OMA.Sub6B55_PseudoBacksteppingEnergy

open OMA.S_arxiv_1801_07206

private lemma main_proof : ∀ (L : ℝ), 0 < L → ∀ (lam : ℝ) (k : State L)
    (w : ℝ → State L) (q D : ℝ → ℝ),
    let E := fun t => ‖w t‖ ^ 2
    let α := lam - ‖k‖ ^ 2 / 2
    ContinuousOn E (Set.Ici 0) →
    (∀ t > 0, HasDerivAt E (D t) t) →
    (∀ t > 0, D t / 2 + lam * E t ≤
      -(q t) ^ 2 / 2 + q t * inner ℝ k (w t)) →
    (∀ t > 0, D t / 2 + α * E t ≤ 0) ∧
      ∀ t ≥ 0, E t ≤ E 0 * Real.exp (-2 * α * t) := by
  intro L _ lam k w q D E α hE_cont hE_deriv hineq
  have hpart1 : ∀ t > 0, D t / 2 + α * E t ≤ 0 := by
    intro t ht
    have habs : |inner ℝ k (w t)| ≤ ‖k‖ * ‖w t‖ := abs_real_inner_le_norm k (w t)
    have hsq : (inner ℝ k (w t)) ^ 2 ≤ ‖k‖ ^ 2 * ‖w t‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow] at hpow
      exact hpow
    have hcomp : -(q t) ^ 2 / 2 + q t * inner ℝ k (w t) ≤ (inner ℝ k (w t)) ^ 2 / 2 := by
      nlinarith [sq_nonneg (q t - inner ℝ k (w t))]
    have h1 := hineq t ht
    change D t / 2 + lam * ‖w t‖ ^ 2 ≤ -(q t) ^ 2 / 2 + q t * inner ℝ k (w t) at h1
    change D t / 2 + (lam - ‖k‖ ^ 2 / 2) * ‖w t‖ ^ 2 ≤ 0
    rw [sub_mul, div_mul_eq_mul_div]
    linarith
  refine ⟨hpart1, ?_⟩
  let g : ℝ → ℝ := fun s => E s * Real.exp (2 * α * s)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    hE_cont.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hg_deriv : ∀ s : ℝ, 0 < s →
      HasDerivAt g (D s * Real.exp (2 * α * s) + E s * (Real.exp (2 * α * s) * (2 * α))) s := by
    intro s hs
    have hlin : HasDerivAt (fun x : ℝ => 2 * α * x) (2 * α) s :=
      Eq.mp (congrArg (fun d => HasDerivAt (fun x : ℝ => 2 * α * x) d s) (mul_one (2 * α)))
        ((hasDerivAt_id' s).const_mul (2 * α))
    exact (hE_deriv s hs).mul hlin.exp
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ici (0 : ℝ))) := by
    intro s hs
    rw [interior_Ici] at hs
    exact (hg_deriv s hs).differentiableAt.differentiableWithinAt
  have hg_nonpos : ∀ s ∈ interior (Set.Ici (0 : ℝ)), deriv g s ≤ 0 := by
    intro s hs
    rw [interior_Ici] at hs
    rw [(hg_deriv s hs).deriv]
    have h1 : D s + 2 * α * E s ≤ 0 := by
      have h := hpart1 s hs
      linarith
    have hfact : D s * Real.exp (2 * α * s) + E s * (Real.exp (2 * α * s) * (2 * α)) =
        (D s + 2 * α * E s) * Real.exp (2 * α * s) := by ring
    rw [hfact]
    exact mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos (2 * α * s)).le
  have hant : AntitoneOn g (Set.Ici (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hg_cont hg_diff hg_nonpos
  intro t ht
  have hgt : g t ≤ g 0 := hant Set.self_mem_Ici ht ht
  have hgt' : E t * Real.exp (2 * α * t) ≤ E 0 := by
    change E t * Real.exp (2 * α * t) ≤ E 0 * Real.exp (2 * α * 0) at hgt
    rw [mul_zero, Real.exp_zero, mul_one] at hgt
    exact hgt
  calc E t = E t * Real.exp (2 * α * t) * Real.exp (-2 * α * t) := by
        rw [mul_assoc, ← Real.exp_add]
        have hzero : 2 * α * t + -2 * α * t = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one]
    _ ≤ E 0 * Real.exp (-2 * α * t) :=
        mul_le_mul_of_nonneg_right hgt' (Real.exp_pos (-2 * α * t)).le

end OMA.Sub6B55_PseudoBacksteppingEnergy

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main :=
  OMA.Sub6B55_PseudoBacksteppingEnergy.main_proof

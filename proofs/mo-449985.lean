import OMAStatements.S_mo_449985
import Mathlib

/-!
With `e = exp (-x)` and `d = 1 + e > 0`: `h = e / d ^ 4` and `f = 1 / d` are quotients of smooth
functions with nonvanishing denominators; `f' = e / d ^ 2` by the quotient rule; `f 0 ≠ f 1`
because `exp` is injective; and `f * (1 + f' ^ 2 / h) = (1 / d) * (1 + e) = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_449985.main := by
  have hpos : ∀ x : ℝ, 0 < 1 + Real.exp (-x) := fun x => by positivity
  have hE : ContDiff ℝ ⊤ (fun x : ℝ => Real.exp (-x)) := Real.contDiff_exp.comp contDiff_neg
  have hD : ContDiff ℝ ⊤ (fun x : ℝ => 1 + Real.exp (-x)) := contDiff_const.add hE
  have hderiv : ∀ x : ℝ, HasDerivAt OMA.S_mo_449985.f
      (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * -1) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h2 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (Real.exp (-x) * -1) x :=
      h1.const_add 1
    have h3 := (hasDerivAt_const x (1 : ℝ)).div h2 (hpos x).ne'
    exact h3.congr_deriv (by ring)
  refine ⟨fun x => ?_, ?_, ?_, ⟨0, 1, ?_⟩, hderiv, fun x => ?_⟩
  · show 0 < Real.exp (-x) / (1 + Real.exp (-x)) ^ 4
    have := hpos x
    positivity
  · exact hE.div (hD.pow 4) (fun x => pow_ne_zero 4 (hpos x).ne')
  · exact contDiff_const.div hD (fun x => (hpos x).ne')
  · show (1 : ℝ) / (1 + Real.exp (-0)) ≠ 1 / (1 + Real.exp (-1))
    intro heq
    rw [one_div, one_div, inv_inj] at heq
    have h4 := Real.exp_injective (add_left_cancel heq)
    norm_num at h4
  · rw [(hderiv x).deriv]
    show 1 / (1 + Real.exp (-x)) * (1 + (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) ^ 2
      / (Real.exp (-x) / (1 + Real.exp (-x)) ^ 4)) = 1
    have he := Real.exp_pos (-x)
    have hd := hpos x
    field_simp

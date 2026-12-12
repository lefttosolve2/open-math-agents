import OMAStatements.S_mo_456606
import Mathlib.Tactic.Ring

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_456606.main := by
  intro a b B μ σ p f df ddf dσ dp J dJ hs hp hf hd hj hj' ha hb da db L hl hr
  have lg (x : ℝ) : L x = (μ x + B * σ x * dσ x) * df x + B * (σ x)^2 * ddf x := by
    have d : HasDerivAt (fun z => σ z * df z) (dσ x * df x + σ x * ddf x) x :=
      (hs x).mul (hd x)
    unfold L
    rw [d.deriv]
    ring
  refine ⟨lg, ?_⟩
  let F := fun x => f x * J x + B * (σ x * df x) * (σ x * p x)
  have diff (x : ℝ) : HasDerivAt F (L x * p x - f x * (-dJ x)) x := by
    have h := ((hf x).mul (hj' x)).add
      ((((hs x).mul (hd x)).const_mul B).mul ((hs x).mul (hp x)))
    simp only [Pi.mul_apply, Pi.add_apply] at h
    convert h using 1 <;> first | rfl | (rw [lg, hj]; ring)
  have total := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => diff x) (hl.sub hr)
  rw [intervalIntegral.integral_sub hl hr] at total
  apply sub_eq_zero.mp
  simpa only [F, ha, hb, da, db, zero_mul, mul_zero, add_zero, sub_zero] using total

import OMAStatements.S_mo_250647
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have hpow : ∀ (a y : ℝ), HasDerivAt (fun y : ℝ => -(a - y)^3/3) ((a - y)^2) y := by
    intro a y
    have h1 : HasDerivAt (fun y : ℝ => a - y) (-1) y := (hasDerivAt_id' y).const_sub a
    have h2 : HasDerivAt (fun y : ℝ => (a - y)^3) (((3:ℕ):ℝ) * (a - y)^(3-1) * (-1)) y :=
      h1.pow 3
    have h3 : HasDerivAt (fun y : ℝ => -(a - y)^3/3)
        (-(((3:ℕ):ℝ) * (a - y)^(3-1) * (-1))/3) y := (h2.neg).div_const 3
    refine h3.congr_deriv ?_
    have e1 : (3 - 1 : ℕ) = 2 := rfl
    rw [e1]
    push_cast
    ring
  have inner : ∀ x : ℝ, (∫ y in (0:ℝ)..1, (x - y)^2) = -(x - 1)^3/3 + x^3/3 := by
    intro x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hpow x y)
      ((by fun_prop : Continuous (fun y : ℝ => (x - y)^2)).intervalIntegrable _ _)]
    ring
  have hG : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -(x - 1)^4/12 + x^4/12)
      (-(x - 1)^3/3 + x^3/3) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 x := (hasDerivAt_id' x).sub_const 1
    have h2 : HasDerivAt (fun x : ℝ => (x - 1)^4) (((4:ℕ):ℝ) * (x - 1)^(4-1) * 1) x := h1.pow 4
    have h3 : HasDerivAt (fun x : ℝ => x^4) (((4:ℕ):ℝ) * x^(4-1)) x := hasDerivAt_pow 4 x
    have h4 : HasDerivAt (fun x : ℝ => -(x - 1)^4/12 + x^4/12)
        (-(((4:ℕ):ℝ) * (x - 1)^(4-1) * 1)/12 + (((4:ℕ):ℝ) * x^(4-1))/12) x :=
      ((h2.neg).div_const 12).add (h3.div_const 12)
    refine h4.congr_deriv ?_
    have e1 : (4 - 1 : ℕ) = 3 := rfl
    rw [e1]
    push_cast
    ring
  simp only [inner]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG x)
    ((by fun_prop : Continuous (fun x : ℝ => -(x - 1)^3/3 + x^3/3)).intervalIntegrable _ _)]
  norm_num

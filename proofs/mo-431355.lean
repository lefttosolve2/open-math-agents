import OMAStatements.S_mo_431355
import Mathlib

/-!
The point `i ω` is not real, so the polynomial `Π (z - x)` over the nodes does not vanish there.
Add to `f` the multiple of this polynomial that corrects the value at `i ω`; the correction
vanishes at every node.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431355.main := by
  intro nodes ω hω f hf target
  have hprod : ∏ x ∈ nodes, (Complex.I * (ω : ℂ) - (x : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x _ h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, zero_mul, one_mul, zero_add, sub_zero] at him
    exact hω him
  refine ⟨fun z => f z + (target - f (Complex.I * (ω : ℂ))) /
      (∏ x ∈ nodes, (Complex.I * (ω : ℂ) - (x : ℂ))) * ∏ x ∈ nodes, (z - (x : ℂ)), ?_, ?_, ?_⟩
  · exact hf.add ((differentiable_const _).mul
      (Differentiable.fun_finsetProd fun x _ => differentiable_id.sub (differentiable_const _)))
  · intro x hx
    show f (x : ℂ) + _ * ∏ y ∈ nodes, ((x : ℂ) - (y : ℂ)) = f (x : ℂ)
    rw [Finset.prod_eq_zero (f := fun y : ℝ => (x : ℂ) - (y : ℂ)) hx (sub_self _), mul_zero,
      add_zero]
  · show f (Complex.I * (ω : ℂ)) + (target - f (Complex.I * (ω : ℂ))) /
      (∏ x ∈ nodes, (Complex.I * (ω : ℂ) - (x : ℂ))) *
      ∏ x ∈ nodes, (Complex.I * (ω : ℂ) - (x : ℂ)) = target
    rw [div_mul_cancel₀ _ hprod]
    ring

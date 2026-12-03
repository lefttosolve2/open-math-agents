import OMAStatements.S_mo_207209

namespace OMA.P_mo_207209

open OMA.S_mo_207209

theorem solution : ∀ (f g : ℝ → ℝ) (c x a b : ℝ),
    HasDerivAt f a x → HasDerivAt g b x → f x = c → a ≠ 0 →
    (∀ z, c + (f z - c) * Real.exp (g z) = c ↔ f z = c) ∧
    HasDerivAt (fun z => c + (f z - c) * Real.exp (g z))
      (a * Real.exp (g x)) x ∧ a * Real.exp (g x) ≠ 0 := by
  intro f g c x a b hf hg hfx ha
  refine ⟨?_, ?_, mul_ne_zero ha (Real.exp_ne_zero _)⟩
  · intro z
    constructor
    · intro h
      have hmul : (f z - c) * Real.exp (g z) = 0 := by linarith
      have hsub : f z - c = 0 := (mul_eq_zero.mp hmul).resolve_right (Real.exp_ne_zero _)
      linarith
    · intro h
      rw [h, sub_self, zero_mul, add_zero]
  · have h1 : HasDerivAt (fun z => f z - c) a x := hf.sub_const c
    have h2 : HasDerivAt (fun z => Real.exp (g z)) (Real.exp (g x) * b) x := hg.exp
    have h3 := (h1.mul h2).const_add c
    refine h3.congr_deriv ?_
    rw [hfx, sub_self, zero_mul, add_zero]

end OMA.P_mo_207209

theorem OMA.solution : type_of% @OMA.S_mo_207209.main := OMA.P_mo_207209.solution

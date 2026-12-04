import OMAStatements.S_mo_383427

namespace OMA.P_mo_383427

open OMA.S_mo_383427

theorem solution : ∀ (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (t x : ℝ),
    let u : ℝ → ℝ → ℝ := fun s y => Real.exp (-s) * f ((1+y)*Real.exp (-s)-1)
    ∃ ut ux : ℝ, HasDerivAt (fun s => u s x) ut t ∧
      HasDerivAt (fun y => (1+y)*u t y) ux x ∧ ut + ux = 0 := by
  intro f f' hf t x
  dsimp only
  let arg : ℝ := (1 + x) * Real.exp (-t) - 1
  let ut : ℝ := -Real.exp (-t) * f arg - (1 + x) * Real.exp (-t) ^ 2 * f' arg
  let ux : ℝ := Real.exp (-t) * f arg + (1 + x) * Real.exp (-t) ^ 2 * f' arg
  refine ⟨ut, ux, ?_, ?_, by dsimp only [ut, ux]; ring⟩
  · have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      exact ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
    have harg : HasDerivAt (fun s : ℝ => (1 + x) * Real.exp (-s) - 1)
        (-(1 + x) * Real.exp (-t)) t := by
      exact ((hexp.const_mul (1 + x)).sub_const 1).congr_deriv (by ring)
    have hfcomp : HasDerivAt (fun s : ℝ => f ((1 + x) * Real.exp (-s) - 1))
        (f' arg * (-(1 + x) * Real.exp (-t))) t :=
      (hf arg).comp t harg
    exact (hexp.mul hfcomp).congr_deriv (by dsimp only [ut, arg]; ring)
  · have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
    have harg : HasDerivAt (fun y : ℝ => (1 + y) * Real.exp (-t) - 1) (Real.exp (-t)) x := by
      exact ((hlin.mul_const (Real.exp (-t))).sub_const 1).congr_deriv (by ring)
    have hfcomp : HasDerivAt (fun y : ℝ => f ((1 + y) * Real.exp (-t) - 1))
        (f' arg * Real.exp (-t)) x :=
      (hf arg).comp x harg
    have hu : HasDerivAt (fun y : ℝ => Real.exp (-t) * f ((1 + y) * Real.exp (-t) - 1))
        (Real.exp (-t) * (f' arg * Real.exp (-t))) x :=
      hfcomp.const_mul (Real.exp (-t))
    exact (hlin.mul hu).congr_deriv (by dsimp only [ux, arg]; ring)

end OMA.P_mo_383427

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := OMA.P_mo_383427.solution

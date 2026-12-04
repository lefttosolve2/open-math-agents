import OMAStatements.S_mo_383427
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x u
  show ∃ ut ux : ℝ,
    HasDerivAt (fun s => Real.exp (-s) * f ((1+x)*Real.exp (-s)-1)) ut t ∧
    HasDerivAt (fun y => (1+y)*(Real.exp (-t) * f ((1+y)*Real.exp (-t)-1))) ux x ∧
    ut + ux = 0
  have hE : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    have h := (hasDerivAt_neg t).exp
    convert h using 1
    ring
  have hin1 : HasDerivAt (fun s : ℝ => (1+x)*Real.exp (-s)-1)
      ((1+x) * (-Real.exp (-t))) t :=
    (hE.const_mul (1+x)).sub_const 1
  have hc1 : HasDerivAt (fun s : ℝ => f ((1+x)*Real.exp (-s)-1))
      (f' ((1+x)*Real.exp (-t)-1) * ((1+x) * (-Real.exp (-t)))) t :=
    HasDerivAt.comp t (hf _) hin1
  have h1 : HasDerivAt (fun s => Real.exp (-s) * f ((1+x)*Real.exp (-s)-1))
      (-Real.exp (-t) * f ((1+x)*Real.exp (-t)-1)
        + Real.exp (-t) * (f' ((1+x)*Real.exp (-t)-1) * ((1+x) * (-Real.exp (-t))))) t :=
    hE.mul hc1
  have hy : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
    (hasDerivAt_id' x).const_add 1
  have hin2 : HasDerivAt (fun y : ℝ => (1+y)*Real.exp (-t)-1) (1 * Real.exp (-t)) x :=
    (hy.mul_const (Real.exp (-t))).sub_const 1
  have hc2 : HasDerivAt (fun y : ℝ => f ((1+y)*Real.exp (-t)-1))
      (f' ((1+x)*Real.exp (-t)-1) * (1 * Real.exp (-t))) x :=
    HasDerivAt.comp x (hf _) hin2
  have hc3 : HasDerivAt (fun y : ℝ => Real.exp (-t) * f ((1+y)*Real.exp (-t)-1))
      (Real.exp (-t) * (f' ((1+x)*Real.exp (-t)-1) * (1 * Real.exp (-t)))) x :=
    hc2.const_mul (Real.exp (-t))
  have h2 : HasDerivAt (fun y => (1+y)*(Real.exp (-t) * f ((1+y)*Real.exp (-t)-1)))
      (1 * (Real.exp (-t) * f ((1+x)*Real.exp (-t)-1))
        + (1+x) * (Real.exp (-t) * (f' ((1+x)*Real.exp (-t)-1) * (1 * Real.exp (-t))))) x :=
    hy.mul hc3
  refine ⟨_, _, h1, h2, ?_⟩
  ring

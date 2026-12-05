import OMAStatements.S_mo_368321
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg hTx hT
  constructor
  · have h := (Real.hasDerivAt_exp (T t)).comp t hT
    aesop
  · have he : HasDerivAt (fun y : ℝ => Real.exp (f y)) (Real.exp (f x) * g x) x :=
      (Real.hasDerivAt_exp (f x)).comp x (hf x)
    have hm := he.mul (hg)
    ring_nf at *
    assumption

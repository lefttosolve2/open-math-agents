import OMAStatements.S_mo_227735
import Mathlib

open OMA.S_mo_227735

theorem OMA.solution : type_of% @OMA.S_mo_227735.main := by
  intro a b x y t
  refine ⟨by simp [L], ?_, ?_, ?_⟩
  · show HasDerivAt (fun s => a * x + b * y + s * max a b) (max a b) t
    simpa using ((hasDerivAt_id t).mul_const (max a b)).const_add (a * x + b * y)
  · show HasDerivAt (fun s => a * s + b * y + t * max a b) a x
    simpa using (((hasDerivAt_id x).const_mul a).add_const (b * y)).add_const (t * max a b)
  · show HasDerivAt (fun s => a * x + b * s + t * max a b) b y
    simpa using (((hasDerivAt_id y).const_mul b).const_add (a * x)).add_const (t * max a b)

import OMAStatements.S_mo_227735
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_227735.main := by
  intro a b x y t
  constructor
  · simp [OMA.S_mo_227735.L]
  constructor
  · simpa [OMA.S_mo_227735.L] using
      ((hasDerivAt_id t).mul_const (max a b)).add_const (a * x + b * y)
  constructor
  · simpa [OMA.S_mo_227735.L] using
      ((hasDerivAt_id x).const_mul a).add_const (b * y + t * max a b)
  · simpa [OMA.S_mo_227735.L] using
      ((hasDerivAt_id y).const_mul b).add_const (a * x + t * max a b)

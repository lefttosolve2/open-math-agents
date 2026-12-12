import OMAStatements.S_mo_446144
import Mathlib

open OMA.S_mo_446144

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  rintro R _ f g ⟨f0, fz, fa, fm⟩ ⟨g0, gz, ga, gm⟩
  refine ⟨fun x => add_nonneg (f0 x) (g0 x), fun x => ⟨fun h => ?_, fun h => ?_⟩,
    fun x y => ?_, fun x y => ?_⟩
  · have := f0 x; have := g0 x
    have h0 : f x + g x = 0 := h
    exact (fz x).1 (by linarith)
  · show f x + g x = 0
    rw [(fz x).2 h, (gz x).2 h]; ring
  · have := fa x y; have := ga x y; linarith
  · have h1 := fm x y; have h2 := gm x y
    nlinarith [mul_nonneg (f0 x) (g0 y), mul_nonneg (g0 x) (f0 y)]

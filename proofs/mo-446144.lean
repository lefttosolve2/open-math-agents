import OMAStatements.S_mo_446144
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g hf hg
  obtain ⟨f0, fdef, ftri, fmul⟩ := hf
  obtain ⟨g0, gdef, gtri, gmul⟩ := hg
  refine ⟨fun x => add_nonneg (f0 x) (g0 x), fun x => ⟨fun h => ?_, fun h => ?_⟩,
    fun x y => ?_, fun x y => ?_⟩
  · have hfx : f x = 0 := by linarith [f0 x, g0 x]
    exact (fdef x).1 hfx
  · subst h
    simp only [(fdef 0).2 rfl, (gdef 0).2 rfl, add_zero]
  · simp only
    linarith [ftri x y, gtri x y]
  · simp only
    nlinarith [fmul x y, gmul x y, mul_nonneg (f0 x) (g0 y), mul_nonneg (g0 x) (f0 y)]

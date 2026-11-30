import OMAStatements.S_mo_446144
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g hf hg
  obtain ⟨f0, f1, f2, f3⟩ := hf
  obtain ⟨g0, g1, g2, g3⟩ := hg
  refine ⟨fun x => add_nonneg (f0 x) (g0 x), fun x => ⟨fun h => ?_, fun h => ?_⟩,
    fun x y => ?_, fun x y => ?_⟩
  · have hx : f x = 0 := le_antisymm (by linarith [g0 x]) (f0 x)
    exact (f1 x).mp hx
  · simp only
    rw [(f1 x).mpr h, (g1 x).mpr h]
    simp
  · simp only
    linarith [f2 x y, g2 x y]
  · simp only
    nlinarith [f3 x y, g3 x y, mul_nonneg (f0 x) (g0 y), mul_nonneg (g0 x) (f0 y)]

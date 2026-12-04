import OMAStatements.S_mo_452713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452713.main := by
  intro Ω hΩ M
  refine ⟨(|M| + 1) / MeasureTheory.volume.real Ω, fun x => hasFDerivAt_const _ x, ?_⟩
  have hpos : 0 < (|M| + 1) / MeasureTheory.volume.real Ω := div_pos (by positivity) hΩ
  have he : MeasureTheory.volume.real Ω * ((|M| + 1) / MeasureTheory.volume.real Ω)
      = |M| + 1 := by
    field_simp
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, abs_of_pos hpos, he]
  linarith [le_abs_self M]

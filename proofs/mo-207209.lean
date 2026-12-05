import OMAStatements.S_mo_207209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  intro f g c x a b hf hg hfc ha
  refine ⟨?_, ?_, mul_ne_zero ha (Real.exp_pos _).ne'⟩
  · intro z
    constructor
    · intro h
      have he : (f z - c) * Real.exp (g z) = 0 :=
        add_left_cancel (h.trans (add_zero c).symm)
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (Real.exp_pos _).ne')
    · intro h
      simp [h]
  · have h := (((hf.sub_const c).mul hg.exp).const_add c)
    simpa [hfc] using h

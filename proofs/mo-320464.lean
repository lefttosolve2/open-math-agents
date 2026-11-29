import OMAStatements.S_mo_320464
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  rw [Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hx.2
  rcases hp.isUnit_or_isUnit hq with h | h
  · exact absurd h (Polynomial.not_isUnit_X_sub_C x)
  · have hy2 := hy.2
    rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hy2
    have hqy : q.eval y ≠ 0 := (h.map (Polynomial.evalRingHom y)).ne_zero
    rcases mul_eq_zero.mp hy2 with h1 | h1
    · linarith
    · exact absurd h1 hqy

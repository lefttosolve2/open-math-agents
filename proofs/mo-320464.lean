import OMAStatements.S_mo_320464
import Mathlib

open OMA.S_mo_320464

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  have hrx : p.IsRoot x := hx.2
  have hfac := (Polynomial.mul_divByMonic_eq_iff_isRoot (p := p) (a := x)).2 hrx
  rcases hp.isUnit_or_isUnit hfac.symm with hu | hu
  · exact absurd hu (Polynomial.not_isUnit_X_sub_C x)
  · obtain ⟨r, hr, hrq⟩ := Polynomial.isUnit_iff.1 hu
    have hy2 := hy.2
    rw [← hfac, Polynomial.eval_mul, ← hrq] at hy2
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hy2
    rcases mul_eq_zero.1 hy2 with h | h
    · linarith
    · exact absurd h hr.ne_zero

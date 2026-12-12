import OMAStatements.S_mo_320464
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  by_contra h
  push_neg at h
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h
  simp only [Finset.mem_filter] at hx hy
  have hroot : IsRoot p x := hx.2
  have hm := (mul_divByMonic_eq_iff_isRoot (p := p) (a := x)).2 hroot
  rcases hp.isUnit_or_isUnit hm.symm with hu | hu
  · have h1 := degree_eq_zero_of_isUnit hu
    rw [degree_X_sub_C] at h1
    exact absurd h1 (by decide)
  · have hev : p.eval y = (y - x) * (p /ₘ (X - C x)).eval y := by
      conv_lhs => rw [← hm]
      simp
    have hu2 : IsUnit ((p /ₘ (X - C x)).eval y) := hu.map (evalRingHom y)
    rw [hy.2] at hev
    have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    exact (mul_ne_zero hne hu2.ne_zero) hev.symm

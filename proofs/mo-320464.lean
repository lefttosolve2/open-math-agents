import OMAStatements.S_mo_320464
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy
  have hdx : (Polynomial.X - Polynomial.C x) ∣ p := Polynomial.dvd_iff_isRoot.mpr hx.2
  obtain ⟨q, hq⟩ := hdx
  have hXirr : ¬ IsUnit (Polynomial.X - Polynomial.C x) := Polynomial.not_isUnit_X_sub_C x
  rcases hp.isUnit_or_isUnit hq with h | h
  · exact absurd h hXirr
  · have : p.eval y = (y - x) * q.eval y := by rw [hq]; simp
    rw [hy.2] at this
    have hq0 : q.eval y ≠ 0 := by
      obtain ⟨u, hu, hC⟩ := Polynomial.isUnit_iff.mp h
      rw [← hC]; simp
      exact hu.ne_zero
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · linarith
    · exact absurd h1 hq0

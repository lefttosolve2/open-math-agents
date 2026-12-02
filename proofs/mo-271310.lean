import OMAStatements.S_mo_271310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271310.main := by
  intro k _ p hp
  classical
  by_cases hv : p.vars = ∅
  · exact ⟨p.coeff 0, MvPolynomial.vars_eq_empty_iff_eq_C.mp hv⟩
  · exfalso
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hv
    obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset p.vars
    have h1 := MvPolynomial.degreeOf_rename_of_injective (p := p)
      (Equiv.swap i j).injective i
    rw [hp i j, Equiv.swap_apply_left] at h1
    apply hj
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, h1]
    exact MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi

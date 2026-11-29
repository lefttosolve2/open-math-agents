import OMAStatements.S_mo_233835
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_233835.main := by
  intro f hf
  constructor
  · have h := Polynomial.sub_dvd_eval_sub (f + X) X (f.map C)
    have e1 : (f.map C).eval (f + X) = f.comp (f + X) := by
      rw [Polynomial.eval_map, Polynomial.comp, Polynomial.eval₂_eq_eval_map]
    have e2 : (f.map C).eval X = f := by
      rw [Polynomial.eval_map]; simp
    rw [e1, e2] at h
    have h' : f ∣ f.comp (f + X) - f := by simpa using h
    have := dvd_add h' (dvd_refl f)
    simpa using this
  · have hX : (X : ℤ[X]).natDegree < f.natDegree := by rw [natDegree_X]; omega
    have hd : (f + X).natDegree = f.natDegree := Polynomial.natDegree_add_eq_left_of_natDegree_lt hX
    rw [Polynomial.natDegree_comp, hd, sq]

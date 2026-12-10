import OMAStatements.S_mo_132493
import Mathlib

open OMA.S_mo_132493

theorem not_iso : ¬ Isometric 1 (-1) := by
  rintro ⟨e, he⟩
  have h := congrArg (·.re) (he 1 1)
  simp [lineForm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at h
  nlinarith [sq_nonneg (e 1).re, sq_nonneg (e 1).im]

theorem iso_symm {c d : ℚˣ} (h : Isometric c d) : Isometric d c := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x y => ?_⟩
  simpa using (he (e.symm x) (e.symm y)).symm

theorem iso_trans {c d f : ℚˣ} (h : Isometric c d) (h' : Isometric d f) :
    Isometric c f := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun x y => (he' (e x) (e y)).trans (he x y)⟩

theorem OMA.solution : type_of% @OMA.S_mo_132493.main := by
  refine ⟨QuadraticAlgebra.finrank_eq_two _ _, Module.finrank_self _, not_iso, ?_⟩
  rintro P ⟨c, hc, hu⟩
  classical
  by_cases h : P 1
  · exact ⟨-1, fun h' => not_iso (iso_trans (iso_symm (hu 1 h)) (hu (-1) h'))⟩
  · exact ⟨1, h⟩

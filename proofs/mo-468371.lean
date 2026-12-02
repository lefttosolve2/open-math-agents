import OMAStatements.S_mo_468371
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  open OMA.S_mo_468371 in
  intro h
  let f : ℂ × ℂ → ℂ := Prod.fst
  have hd : Differentiable ℂ f := differentiable_fst
  have hdx (p : ℂ × ℂ) : dx f p = 1 := by simp [dx,f,deriv_id'']
  have hdy (p : ℂ × ℂ) : dy f p = 0 := by simp [dy,f]
  have hU : U f = fun p => Complex.exp p.2 := by
    funext p
    simp [U,hdx]
  have hV : V f = fun p => p.1 * Complex.exp p.2 := by
    funext p
    simp [V,hdx,hdy]
  have hh := congrFun (h.1 f hd) ((0,0) : ℂ × ℂ)
  rw [hU,hV] at hh
  norm_num [U,V,dx,dy,deriv_id] at hh

import OMAStatements.S_mo_397881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397881.main := by
  intro V inst1 inst2 S hscale
  constructor
  · intro hconv x hx y hy
    have hm : ((1/2:ℝ) • x + (1/2:ℝ) • y) ∈ S :=
      hconv hx hy (by norm_num) (by norm_num) (by norm_num)
    have h := hscale 2 (by norm_num) _ hm
    simpa only [smul_add, smul_smul, show (2:ℝ)*(1/2)=1 by norm_num, one_smul] using h
  · intro hadd x hx y hy a b ha hb hab
    exact hadd (a • x) (hscale a ha x hx) (b • y) (hscale b hb y hy)
import OMAStatements.S_mo_397881
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_397881.main := by
  intro V _ _ S hscale
  constructor
  · intro hconv x hx y hy
    have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S := by
      apply hconv
      · exact hx
      · exact hy
      · norm_num
      · norm_num
      · norm_num
    have hscaled := hscale 2 (by norm_num) _ hm
    convert hscaled using 1 <;> module
  · intro hadd x hx y hy a b ha hb hab
    have hax : a • x ∈ S := hscale a ha x hx
    have hby : b • y ∈ S := hscale b hb y hy
    exact hadd _ hax _ hby

import OMAStatements.S_mo_397881
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397881.main := by
  intro V _ _ S hS
  constructor
  · intro hc x hx y hy
    have h := hc hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h2 := hS 2 (by norm_num) _ h
    have e : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = x + y := by
      rw [smul_add, smul_smul, smul_smul]; norm_num
    rw [e] at h2
    exact h2
  · intro hadd x hx y hy a b ha hb _
    exact hadd _ (hS a ha x hx) _ (hS b hb y hy)

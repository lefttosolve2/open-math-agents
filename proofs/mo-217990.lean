import OMAStatements.S_mo_217990
import Mathlib

open OMA

 theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  constructor
  · intro x
    by_cases hx : 0 ≤ x
    · have hs : Real.sqrt (x * x) = x := by
        rw [show x * x = x ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg hx]
      rw [OMA.S_mo_217990.flux3]
      simp [OMA.S_mo_217990.fluxThreeHalves, abs_of_nonneg hx, hx, hs]
      intros
      grind
    · have hx' : x ≤ 0 := le_of_not_ge hx
      have hs : Real.sqrt (x * x) = -x := by
        rw [show x * x = x ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonpos hx']
      have hp : x * |x| = -(x*x) := by
        rw [abs_of_nonpos hx']
        ring
      rw [OMA.S_mo_217990.flux3, hp]
      have hn : -(x*x) ≤ 0 := by nlinarith
      simp [OMA.S_mo_217990.fluxThreeHalves, hn]
      by_contra h_c; push_neg at h_c
      grind
  · intro y
    by_cases hy : 0 ≤ y
    · have hz : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
      have hs : (Real.sqrt y) * (Real.sqrt y) = y := by
        nlinarith [Real.sq_sqrt hy]
      simp [OMA.S_mo_217990.fluxThreeHalves, hy,
        OMA.S_mo_217990.flux3, abs_of_nonneg hz, hs]
    · have hy' : y ≤ 0 := le_of_not_ge hy
      have hz : 0 ≤ Real.sqrt (-y) := Real.sqrt_nonneg (-y)
      have hs : (Real.sqrt (-y)) * (Real.sqrt (-y)) = -y := by
        nlinarith [Real.sq_sqrt (neg_nonneg.mpr hy')]
      simp [OMA.S_mo_217990.fluxThreeHalves, hy,
        OMA.S_mo_217990.flux3, abs_of_nonneg hz, hs]

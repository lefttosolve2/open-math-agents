import OMAStatements.S_mo_269734
import Mathlib

open OMA.S_mo_269734
open Filter
open Topology hiding upper lower

private theorem radius_sq (u : Plane) : radius u ^ 2 = u.1^2 + u.2^2 := Real.sq_sqrt (by positivity)
private theorem radius_zero (u : Plane) : radius u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hs := radius_sq u
    rw [h] at hs
    ext <;> change _ = (0 : ℝ) <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  · rintro rfl
    simp [radius]
private theorem gap_eq (a b c : Plane → ℝ) (r : Plane) :
    upper a b c r - lower a b c r = radius (splitting a b c r) := by
  unfold upper lower
  ring

theorem OMA.solution : type_of% @OMA.S_mo_269734.main := by
  intro a b c
  constructor
  · intro r
    have hs := radius_sq (splitting a b c r)
    change _ = (a r - c r)^2 + (2 * b r)^2 at hs
    refine ⟨?_, ?_, ?_⟩
    · intro E
      rw [Matrix.charpoly_fin_two]
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
      rw [← sub_eq_zero (a := E) (b := upper a b c r), ← sub_eq_zero (a := E) (b := lower a b c r), ← mul_eq_zero]
      unfold upper lower
      constructor <;> intro h <;> nlinarith [hs]
    · rw [gap_eq]; nlinarith
    · rw [← sub_eq_zero, gap_eq, radius_zero]
      simp [splitting, Prod.ext_iff, sub_eq_zero]
  · intro p D hz hd v hv
    constructor
    · have hn : D v ≠ 0 := by simpa using hv
      exact (Real.sqrt_nonneg _).lt_of_ne fun h => hn ((radius_zero _).mp h.symm)
    · let line := fun t : ℝ => p + t • v
      have hl : HasDerivAt line v 0 := by simpa [line] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
      have hp : line 0 = p := by simp [line]
      rw [← hp] at hd
      have h := hasDerivAt_iff_tendsto_slope_zero.mp (hd.comp_hasDerivAt 0 hl)
      simp [hp, hz] at h
      apply ((by unfold radius; fun_prop : Continuous radius).continuousAt.tendsto.comp h).congr'
      filter_upwards with t
      rw [gap_eq]
      change Real.sqrt ((t⁻¹ * _)^2 + (t⁻¹ * _)^2) = Real.sqrt (_^2 + _^2) / |t|
      rw [← Real.sqrt_sq_eq_abs t, ← Real.sqrt_div (by positivity)]
      congr 1
      simp [line, div_eq_mul_inv, mul_pow]; ring

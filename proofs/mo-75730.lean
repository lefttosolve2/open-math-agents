import OMAStatements.S_mo_75730
import Mathlib

open OMA.S_mo_75730
open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75730.main) := by
  intro h
  let c : Fin 2 → ℝ := 0
  let d : Fin 2 → ℝ := fun _ => 1
  have hcd : c ≠ d := by
    intro he
    have hx := congrFun he (0 : Fin 2)
    change (0 : ℝ) = 1 at hx
    exact zero_ne_one hx
  have hzero (b : Fin 2 → ℝ) :
      ellipsoid (0 : Matrix (Fin 2) (Fin 2) ℝ) b = Set.univ := by
    ext x
    simp [ellipsoid, quadratic]
  have hpsd : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
    Matrix.PosSemidef.zero
  have hInterior (b : Fin 2 → ℝ) :
      (interior (ellipsoid (0 : Matrix (Fin 2) (Fin 2) ℝ) b)).Nonempty := by
    rw [hzero, interior_univ]
    exact ⟨0, Set.mem_univ _⟩
  have hIntersection : (ellipsoid 0 c ∩ ellipsoid 0 d).Nonempty :=
    ⟨0, by simp [hzero]⟩
  obtain ⟨A, z, hA, hcover, _⟩ :=
    h 0 0 c d hpsd hpsd hcd (hInterior c) (hInterior d) hIntersection
  let a : ℝ := A 0 0
  have ha : 0 < a := hA.diag_pos (i := 0)
  let t : ℝ := 1 + a⁻¹
  have ht : 1 ≤ t := le_add_of_nonneg_right (inv_nonneg.mpr ha.le)
  have hat : a * t = a + 1 := by
    change a * (1 + a⁻¹) = a + 1
    rw [mul_add, mul_one, mul_inv_cancel₀ ha.ne']
  let u : Fin 2 → ℝ := ![t, 0]
  have hu : quadratic A u = t * (a * t) := by
    simp [u, a, quadratic, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmem : z + u ∈ ellipsoid 0 c ∩ ellipsoid 0 d := by
    simp [hzero]
  have hbound : z + u ∈ ellipsoid A z := hcover hmem
  change quadratic A (z + u - z) ≤ 1 at hbound
  have hshift : z + u - z = u := by abel
  rw [hshift, hu, hat] at hbound
  have hlarge : 1 < t * (a + 1) := calc
    1 < a + 1 := by linarith only [ha]
    _ = 1 * (a + 1) := (one_mul _).symm
    _ ≤ t * (a + 1) := mul_le_mul_of_nonneg_right ht (add_nonneg ha.le zero_le_one)
  exact (not_lt_of_ge hbound) hlarge

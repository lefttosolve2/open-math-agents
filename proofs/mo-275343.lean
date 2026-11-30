import OMAStatements.S_mo_275343
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hA
  set B : Matrix (Fin n) (Fin n) (ZMod 2) := A.map (Int.castRingHom (ZMod 2)) with hB
  have hdet : B.det = ((A.det : ℤ) : ZMod 2) := by
    rw [hB]
    exact ((Int.castRingHom (ZMod 2)).map_det A).symm
  have hvec : (fun _ : Fin n => (1 : ZMod 2)) ᵥ* B = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, one_mul, hB, Matrix.map_apply, Pi.zero_apply]
    rw [← map_sum]
    obtain ⟨k, hk⟩ := hA j
    rw [hk, eq_intCast, Int.cast_add]
    rw [show ((k : ZMod 2) + (k : ZMod 2)) = 2 * (k : ZMod 2) by ring]
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  have hne : (fun _ : Fin n => (1 : ZMod 2)) ≠ 0 := by
    intro h
    have h1 : (1 : ZMod 2) = 0 := congrFun h ⟨0, hn⟩
    exact absurd h1 (by decide)
  have hz : B.det = 0 := Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, hne, hvec⟩
  rw [hdet, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  push_cast at hz
  omega

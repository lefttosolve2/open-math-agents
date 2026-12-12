import OMAStatements.S_mse_1581424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1581424.main := by
  intro n A hA
  set B : Matrix (Fin n) (Fin n) (ZMod 2) := (Int.castRingHom (ZMod 2)).mapMatrix A with hB
  have hdet : B.det = ((A.det : ℤ) : ZMod 2) := by
    rw [hB]
    exact (RingHom.map_det (Int.castRingHom (ZMod 2)) A).symm
  have hdu : IsUnit B.det := by
    rw [hdet]
    obtain ⟨m, hm⟩ := hA
    rw [hm]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
    exact isUnit_one
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det B).mpr hdu
  refine ⟨orderOf u, orderOf_pos u, fun i j => ?_⟩
  have h1 : B ^ orderOf u = 1 := by
    rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have h2 : (Int.castRingHom (ZMod 2)).mapMatrix (A ^ orderOf u - 1) = 0 := by
    rw [map_sub, map_pow, map_one, ← hB, h1, sub_self]
  have h3 := congrFun (congrFun h2 i) j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, eq_intCast] at h3
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h3
  exact_mod_cast h4

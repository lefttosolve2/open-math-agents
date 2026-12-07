import OMAStatements.S_mse_2875139
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2875139.main := by
  intro n A
  have h : (((A.map (fun x => x % 2)).det : ℤ) : ZMod 2) = ((A.det : ℤ) : ZMod 2) := by
    have e1 := RingHom.map_det (Int.castRingHom (ZMod 2)) (A.map (fun x => x % 2))
    have e2 := RingHom.map_det (Int.castRingHom (ZMod 2)) A
    simp only [eq_intCast] at e1 e2
    rw [e1, e2]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    exact_mod_cast ZMod.intCast_mod (A i j) 2
  have h2 : ((A.det - (A.map (fun x => x % 2)).det : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_sub, h, sub_self]
  exact Int.emod_eq_zero_of_dvd (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2)

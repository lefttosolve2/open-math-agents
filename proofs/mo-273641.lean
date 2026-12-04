import OMAStatements.S_mo_273641
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ h
  let C := x * y - y * x
  change x ^ 2 + y ^ 2 = 1 + C ^ 2 at h
  have ht : C.trace = 0 := by
    dsimp [C]
    rw [Matrix.trace_sub, Matrix.trace_mul_comm x y, sub_self]
  have hCH := Matrix.aeval_self_charpoly C
  rw [Matrix.charpoly_fin_two, ht, Polynomial.C_0, zero_mul, sub_zero,
    map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hCH
  change C ^ 2 + Matrix.scalar (Fin 2) C.det = 0 at hCH
  have hc (z : Matrix (Fin 2) (Fin 2) ℂ) : Commute (C ^ 2) z := by
    rw [show C ^ 2 = -Matrix.scalar (Fin 2) C.det from eq_neg_iff_add_eq_zero.mpr hCH]
    exact (Matrix.scalar_commute C.det (fun _ => Commute.all _ _) z).neg_left
  have hx : Commute (x ^ 2) y := by
    rw [eq_sub_of_add_eq h]
    exact ((Commute.one_left y).add_left (hc y)).sub_left ((Commute.refl y).pow_left 2)
  have hy : Commute (y ^ 2) x := by
    rw [eq_sub_of_add_eq (by simpa only [add_comm (y ^ 2) (x ^ 2)] using h :
      y ^ 2 + x ^ 2 = 1 + C ^ 2)]
    exact ((Commute.one_left x).add_left (hc x)).sub_left ((Commute.refl x).pow_left 2)
  have hxC : x * C + C * x = 0 := by
    calc
      x * C + C * x = x ^ 2 * y - y * x ^ 2 := by dsimp [C]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr hx.eq
  have hyC : y * C + C * y = 0 := by
    calc
      y * C + C * y = x * y ^ 2 - y ^ 2 * x := by dsimp [C]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr hy.eq.symm
  change x * (-Complex.I • C) + (-Complex.I • C) * x = 0 ∧
    y * (-Complex.I • C) + (-Complex.I • C) * y = 0
  constructor
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hxC, smul_zero]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hyC, smul_zero]

import OMAStatements.S_mo_388958
import Mathlib

-- Problem: mo-388958
-- Upstream: https://mathoverflow.net/questions/388958
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux388958

open Matrix

lemma core (e f h : Matrix (Fin 3) (Fin 3) ℂ)
    (h1 : h = e * f - f * e) (h2 : h * e - e * h = (2 : ℂ) • e)
    (h3 : h * f - f * h = (-2 : ℂ) • f)
    (hc : ∀ x : Matrix (Fin 3) (Fin 3) ℂ,
        x * h = h * x ↔ x * Matrix.diagonal ![(1 : ℂ), 1, 0] = Matrix.diagonal ![(1 : ℂ), 1, 0] * x) :
    False := by
  have E01 := (hc !![0,1,0;0,0,0;0,0,0]).mpr (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply])
  have E10 := (hc !![0,0,0;1,0,0;0,0,0]).mpr (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply])
  have a01 := congrFun (congrFun E01 0) 1
  have a02 := congrFun (congrFun E01 0) 2
  have a00 := congrFun (congrFun E01 0) 0
  have a21 := congrFun (congrFun E01 2) 1
  have b12 := congrFun (congrFun E10 1) 2
  have b20 := congrFun (congrFun E10 2) 0
  have b00 := congrFun (congrFun E10 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_three] at a01 a02 a00 a21 b12 b20 b00
  -- b ≠ 0
  have hb : h 0 0 ≠ h 2 2 := by
    intro hb
    have E02 := (hc !![0,0,1;0,0,0;0,0,0]).mp (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, a01, a02, a00, ← a21, b12, ← b20, ← b00, hb])
    have := congrFun (congrFun E02 0) 2
    simp [Matrix.mul_apply, Matrix.diagonal_apply] at this
  have ee : ∀ i j, (h * e - e * h) i j = ((2 : ℂ) • e) i j := fun i j => by rw [h2]
  have ff : ∀ i j, (h * f - f * h) i j = ((-2 : ℂ) • f) i j := fun i j => by rw [h3]
  have hh : ∀ i j, h i j = (e * f - f * e) i j := fun i j => by rw [← h1]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at ee ff hh
  have e00 := ee 0 0; have e01 := ee 0 1; have e02 := ee 0 2
  have e10 := ee 1 0; have e11 := ee 1 1; have e12 := ee 1 2
  have e20 := ee 2 0; have e21 := ee 2 1; have e22 := ee 2 2
  have f00 := ff 0 0; have f01 := ff 0 1; have f02 := ff 0 2
  have f10 := ff 1 0; have f11 := ff 1 1; have f12 := ff 1 2
  have f20 := ff 2 0; have f21 := ff 2 1; have f22 := ff 2 2
  have g00 := hh 0 0; have g01 := hh 0 1; have g10 := hh 1 0
  have g11 := hh 1 1; have g22 := hh 2 2
  clear ee ff hh
  have k10 : h 1 0 = 0 := a00
  have k12 : h 1 2 = 0 := a02
  have k20 : h 2 0 = 0 := a21.symm
  have k02 : h 0 2 = 0 := b12
  have k21 : h 2 1 = 0 := b20.symm
  have k01 : h 0 1 = 0 := b00.symm
  have k11 : h 1 1 = h 0 0 := a01
  clear a00 a02 a21 b12 b20 b00 a01
  simp only [k10, k12, k20, k02, k21, k01, k11, mul_zero, zero_mul, add_zero, zero_add]
    at e00 e01 e02 e10 e11 e12 e20 e21 e22 f00 f01 f02 f10 f11 f12 f20 f21 f22 g00 g01 g10 g11 g22
  have z00 : e 0 0 = 0 := by linear_combination (-1/2 : ℂ) * e00
  have z01 : e 0 1 = 0 := by linear_combination (-1/2 : ℂ) * e01
  have z10 : e 1 0 = 0 := by linear_combination (-1/2 : ℂ) * e10
  have z11 : e 1 1 = 0 := by linear_combination (-1/2 : ℂ) * e11
  have z22 : e 2 2 = 0 := by linear_combination (-1/2 : ℂ) * e22
  have y00 : f 0 0 = 0 := by linear_combination (1/2 : ℂ) * f00
  have y01 : f 0 1 = 0 := by linear_combination (1/2 : ℂ) * f01
  have y10 : f 1 0 = 0 := by linear_combination (1/2 : ℂ) * f10
  have y11 : f 1 1 = 0 := by linear_combination (1/2 : ℂ) * f11
  have y22 : f 2 2 = 0 := by linear_combination (1/2 : ℂ) * f22
  simp only [z00, z01, z10, z11, z22, y00, y01, y10, y11, y22, mul_zero, add_zero,
    zero_add] at e02 e12 e20 e21 f02 f12 f20 f21 g00 g01 g10 g11 g22
  have tr : h 2 2 = -2 * h 0 0 := by linear_combination g22 + g00 + g11
  have p02 : (h 0 0 - h 2 2 - 2) * e 0 2 = 0 := by linear_combination e02
  have p12 : (h 0 0 - h 2 2 - 2) * e 1 2 = 0 := by linear_combination e12
  have p20 : (h 0 0 - h 2 2 + 2) * e 2 0 = 0 := by linear_combination -e20
  have p21 : (h 0 0 - h 2 2 + 2) * e 2 1 = 0 := by linear_combination -e21
  have q02 : (h 0 0 - h 2 2 + 2) * f 0 2 = 0 := by linear_combination f02
  have q12 : (h 0 0 - h 2 2 + 2) * f 1 2 = 0 := by linear_combination f12
  have q20 : (h 0 0 - h 2 2 - 2) * f 2 0 = 0 := by linear_combination -f20
  have q21 : (h 0 0 - h 2 2 - 2) * f 2 1 = 0 := by linear_combination -f21
  have key : h 0 0 = 0 → False := fun h0 => hb (by rw [tr, h0]; ring)
  by_cases c1 : h 0 0 - h 2 2 - 2 = 0
  · have c2 : h 0 0 - h 2 2 + 2 ≠ 0 := by
      intro c; have : (4 : ℂ) = 0 := by linear_combination c - c1
      norm_num at this
    have u1 := (mul_eq_zero.mp p20).resolve_left c2
    have u2 := (mul_eq_zero.mp p21).resolve_left c2
    have u3 := (mul_eq_zero.mp q02).resolve_left c2
    have u4 := (mul_eq_zero.mp q12).resolve_left c2
    simp only [u1, u2, u3, u4, mul_zero, sub_zero] at g00 g01 g10 g11
    apply key
    have : h 0 0 ^ 2 = 0 := by
      linear_combination (h 0 0) * g00 + (e 0 2 * f 2 0) * g11 - (e 1 2 * f 2 0) * g01 + 0 * g10
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  · have u1 := (mul_eq_zero.mp p02).resolve_left c1
    have u2 := (mul_eq_zero.mp p12).resolve_left c1
    have u3 := (mul_eq_zero.mp q20).resolve_left c1
    have u4 := (mul_eq_zero.mp q21).resolve_left c1
    simp only [u1, u2, u3, u4, mul_zero, zero_sub] at g00 g01 g10 g11
    apply key
    have : h 0 0 ^ 2 = 0 := by
      linear_combination (h 0 0) * g00 + (- f 0 2 * e 2 0) * g11 + (f 1 2 * e 2 0) * g01 + 0 * g10
    exact pow_eq_zero_iff (by norm_num) |>.mp this

end OMA.Aux388958

theorem OMA.solution : type_of% @OMA.S_mo_388958.main := by
  intro e f h P Q h1 h2 h3 hPQ hQP hc
  have assoc3 : ∀ a b : Matrix (Fin 3) (Fin 3) ℂ, Q * a * P * (Q * b * P) = Q * (a * b) * P := by
    intro a b
    calc Q * a * P * (Q * b * P) = Q * a * (P * Q) * b * P := by simp only [Matrix.mul_assoc]
      _ = Q * (a * b) * P := by rw [hPQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  refine OMA.Aux388958.core (Q * e * P) (Q * f * P) (Q * h * P) ?_ ?_ ?_ ?_
  · rw [assoc3, assoc3, h1, Matrix.mul_sub, Matrix.sub_mul]
  · rw [assoc3, assoc3, ← Matrix.sub_mul, ← Matrix.mul_sub, h2]; simp
  · rw [assoc3, assoc3, ← Matrix.sub_mul, ← Matrix.mul_sub, h3]; simp
  · intro x
    set D := Matrix.diagonal ![(1 : ℂ), 1, 0] with hD
    have key := hc (P * x * Q)
    have conj : ∀ a b : Matrix (Fin 3) (Fin 3) ℂ, P * a * Q = P * b * Q ↔ a = b := by
      intro a b
      constructor
      · intro hab
        have := congrArg (fun m => Q * m * P) hab
        have r : ∀ a : Matrix (Fin 3) (Fin 3) ℂ, Q * (P * a * Q) * P = a := by
          intro a
          calc Q * (P * a * Q) * P = (Q * P) * a * (Q * P) := by simp only [Matrix.mul_assoc]
            _ = a := by rw [hQP]; simp
        rwa [r, r] at this
      · rintro rfl; rfl
    have l1 : P * x * Q * h = P * (x * (Q * h * P)) * Q := by
      calc P * x * Q * h = P * x * Q * h * (P * Q) := by rw [hPQ]; simp
        _ = _ := by simp only [Matrix.mul_assoc]
    have l2 : h * (P * x * Q) = P * ((Q * h * P) * x) * Q := by
      calc h * (P * x * Q) = (P * Q) * h * (P * x * Q) := by rw [hPQ]; simp
        _ = _ := by simp only [Matrix.mul_assoc]
    have l3 : P * x * Q * (P * D * Q) = P * (x * D) * Q := by
      calc P * x * Q * (P * D * Q) = P * x * (Q * P) * D * Q := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQP]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have l4 : (P * D * Q) * (P * x * Q) = P * (D * x) * Q := by
      calc (P * D * Q) * (P * x * Q) = P * D * (Q * P) * x * Q := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQP]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [l1, l2, l3, l4, conj, conj] at key
    exact key

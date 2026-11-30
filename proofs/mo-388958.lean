import OMAStatements.S_mo_388958
import Mathlib

namespace OMA.S_mo_388958

theorem core (e h f : Matrix (Fin 3) (Fin 3) ℂ)
    (he : h * e - e * h = 2 • e) (hf : h * f - f * h = -(2 • f)) (hh : e * f - f * e = h)
    (hL : {X : Matrix (Fin 3) (Fin 3) ℂ | h * X - X * h = 0} = levi) : False := by
  have comm : ∀ X ∈ levi, h * X - X * h = 0 := by
    intro X hX
    rw [← hL] at hX
    exact hX
  have c1 := comm !![1,0,0;0,0,0;0,0,0] (by simp [levi])
  have c2 := comm !![0,0,0;0,0,0;0,0,1] (by simp [levi])
  have c3 := comm !![0,1,0;0,0,0;0,0,0] (by simp [levi])
  have h10 : h 1 0 = 0 := by
    have := congrFun (congrFun c1 1) 0
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have h20 : h 2 0 = 0 := by
    have := congrFun (congrFun c1 2) 0
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have h01 : h 0 1 = 0 := by
    have := congrFun (congrFun c1 0) 1
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have h02 : h 0 2 = 0 := by
    have := congrFun (congrFun c1 0) 2
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have h12 : h 1 2 = 0 := by
    have := congrFun (congrFun c2 1) 2
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have h21 : h 2 1 = 0 := by
    have := congrFun (congrFun c2 2) 1
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have h11 : h 1 1 = h 0 0 := by
    have := congrFun (congrFun c3 0) 1
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at this
    linear_combination -this
  have hab : h 0 0 ≠ h 2 2 := by
    intro hab
    have hmem : (!![0,0,1;0,0,0;0,0,0] : Matrix (Fin 3) (Fin 3) ℂ) ∈ levi := by
      rw [← hL]
      show h * _ - _ * h = 0
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, h10, h20, h01, h02, h12, h21, h11, hab]
    simp [levi] at hmem
  have ke : ∀ i j, (h * e - e * h) i j = (2 • e) i j := fun i j => by rw [he]
  have kf : ∀ i j, (h * f - f * h) i j = (-(2 • f)) i j := fun i j => by rw [hf]
  have kh : ∀ i j, (e * f - f * e) i j = h i j := fun i j => by rw [hh]
  have e00 := ke 0 0
  have e01 := ke 0 1
  have e10 := ke 1 0
  have e11 := ke 1 1
  have e22 := ke 2 2
  have e02 := ke 0 2
  have e12 := ke 1 2
  have e20 := ke 2 0
  have e21 := ke 2 1
  have f00 := kf 0 0
  have f01 := kf 0 1
  have f10 := kf 1 0
  have f11 := kf 1 1
  have f22 := kf 2 2
  have f02 := kf 0 2
  have f12 := kf 1 2
  have f20 := kf 2 0
  have f21 := kf 2 1
  have k00 := kh 0 0
  have k11 := kh 1 1
  have k01 := kh 0 1
  have k10 := kh 1 0
  have k22 := kh 2 2
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three, two_nsmul, Matrix.add_apply,
    Matrix.neg_apply, h10, h20, h01, h02, h12, h21, h11,
    mul_zero, zero_mul, add_zero, zero_add] at e00 e01 e10 e11 e22 e02 e12 e20 e21 f00 f01 f10 f11 f22 f02 f12 f20 f21 k00 k11 k01 k10 k22
  have E00 : e 0 0 = 0 := by linear_combination (-1/2 : ℂ) * e00
  have E01 : e 0 1 = 0 := by linear_combination (-1/2 : ℂ) * e01
  have E10 : e 1 0 = 0 := by linear_combination (-1/2 : ℂ) * e10
  have E11 : e 1 1 = 0 := by linear_combination (-1/2 : ℂ) * e11
  have E22 : e 2 2 = 0 := by linear_combination (-1/2 : ℂ) * e22
  have F00 : f 0 0 = 0 := by linear_combination (1/2 : ℂ) * f00
  have F01 : f 0 1 = 0 := by linear_combination (1/2 : ℂ) * f01
  have F10 : f 1 0 = 0 := by linear_combination (1/2 : ℂ) * f10
  have F11 : f 1 1 = 0 := by linear_combination (1/2 : ℂ) * f11
  have F22 : f 2 2 = 0 := by linear_combination (1/2 : ℂ) * f22
  simp only [E00, E01, E10, E11, E22, F00, F01, F10, F11, F22, mul_zero, add_zero,
    zero_add] at k00 k11 k01 k10 k22
  -- a = h 0 0, b = h 2 2
  have e02' : (h 0 0 - h 2 2 - 2) * e 0 2 = 0 := by linear_combination e02
  have e12' : (h 0 0 - h 2 2 - 2) * e 1 2 = 0 := by linear_combination e12
  have e20' : (h 0 0 - h 2 2 + 2) * e 2 0 = 0 := by linear_combination -e20
  have e21' : (h 0 0 - h 2 2 + 2) * e 2 1 = 0 := by linear_combination -e21
  have f02' : (h 0 0 - h 2 2 + 2) * f 0 2 = 0 := by linear_combination f02
  have f12' : (h 0 0 - h 2 2 + 2) * f 1 2 = 0 := by linear_combination f12
  have f20' : (h 0 0 - h 2 2 - 2) * f 2 0 = 0 := by linear_combination -f20
  have f21' : (h 0 0 - h 2 2 - 2) * f 2 1 = 0 := by linear_combination -f21
  have hsum : h 2 2 = -2 * h 0 0 := by linear_combination -k22 - k00 - k11
  by_cases hp : h 0 0 - h 2 2 - 2 = 0
  · have hq : h 0 0 - h 2 2 + 2 ≠ 0 := by
      intro hq
      have : (4 : ℂ) = 0 := by linear_combination hq - hp
      norm_num at this
    have E20 : e 2 0 = 0 := by simpa [hq] using e20'
    have E21 : e 2 1 = 0 := by simpa [hq] using e21'
    have F02 : f 0 2 = 0 := by simpa [hq] using f02'
    have F12 : f 1 2 = 0 := by simpa [hq] using f12'
    simp only [E20, E21, F02, F12, mul_zero, sub_zero] at k00 k11 k01 k10
    have hsq : h 0 0 * h 0 0 = 0 := by
      linear_combination (-(h 0 0)) * k00 - (e 0 2 * f 2 0) * k11 + (e 1 2 * f 2 0) * k01
    have ha : h 0 0 = 0 := by simpa using hsq
    apply hab
    rw [hsum, ha]
    ring
  · have E02 : e 0 2 = 0 := by simpa [hp] using e02'
    have E12 : e 1 2 = 0 := by simpa [hp] using e12'
    have F20 : f 2 0 = 0 := by simpa [hp] using f20'
    have F21 : f 2 1 = 0 := by simpa [hp] using f21'
    simp only [E02, E12, F20, F21, mul_zero, zero_sub] at k00 k11 k01 k10
    have hsq : h 0 0 * h 0 0 = 0 := by
      linear_combination (-(h 0 0)) * k00 + (f 0 2 * e 2 0) * k11 - (f 1 2 * e 2 0) * k01
    have ha : h 0 0 = 0 := by simpa using hsq
    apply hab
    rw [hsum, ha]
    ring

end OMA.S_mo_388958

theorem OMA.solution : type_of% @OMA.S_mo_388958.main := by
  rintro ⟨e, h, f, P, he, hf, hh, hL⟩
  set p : Matrix (Fin 3) (Fin 3) ℂ := (P : Matrix (Fin 3) (Fin 3) ℂ) with hp
  set q : Matrix (Fin 3) (Fin 3) ℂ :=
    ((P⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) with hq
  have pq : p * q = 1 := by simp [hp, hq]
  have qp : q * p = 1 := by simp [hp, hq]
  have pqc : ∀ A : Matrix (Fin 3) (Fin 3) ℂ, p * (q * A) = A := fun A => by
    rw [← mul_assoc, pq, one_mul]
  have qpc : ∀ A : Matrix (Fin 3) (Fin 3) ℂ, q * (p * A) = A := fun A => by
    rw [← mul_assoc, qp, one_mul]
  refine OMA.S_mo_388958.core (q * e * p) (q * h * p) (q * f * p) ?_ ?_ ?_ ?_
  · calc q * h * p * (q * e * p) - q * e * p * (q * h * p)
        = q * (h * e - e * h) * p := by simp only [mul_assoc, pqc, mul_sub, sub_mul]
      _ = 2 • (q * e * p) := by rw [he]; simp only [mul_smul_comm, smul_mul_assoc]
  · calc q * h * p * (q * f * p) - q * f * p * (q * h * p)
        = q * (h * f - f * h) * p := by simp only [mul_assoc, pqc, mul_sub, sub_mul]
      _ = -(2 • (q * f * p)) := by
        rw [hf]; simp only [mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
  · calc q * e * p * (q * f * p) - q * f * p * (q * e * p)
        = q * (e * f - f * e) * p := by simp only [mul_assoc, pqc, mul_sub, sub_mul]
      _ = q * h * p := by rw [hh]
  · ext X
    have key : (q * h * p * X - X * (q * h * p) = 0) ↔ (h * (p * X * q) - (p * X * q) * h = 0) := by
      constructor
      · intro H
        have : p * (q * h * p * X - X * (q * h * p)) * q = 0 := by rw [H]; simp
        rw [← this]
        simp only [mul_assoc, pqc, mul_sub, sub_mul, pq, mul_one]
      · intro H
        have : q * (h * (p * X * q) - (p * X * q) * h) * p = 0 := by rw [H]; simp
        rw [← this]
        simp only [mul_assoc, qpc, mul_sub, sub_mul, qp, mul_one]
    have hmem : (p * X * q) ∈ {X : Matrix (Fin 3) (Fin 3) ℂ | h * X - X * h = 0} ↔
        X ∈ OMA.S_mo_388958.levi := by
      rw [hL]
      constructor
      · rintro ⟨Y, hY, hXY⟩
        have : X = Y := by
          have h2 : q * (p * X * q) * p = q * (p * Y * q) * p := by rw [hXY]
          simpa only [mul_assoc, qpc, qp, mul_one] using h2
        rw [this]
        exact hY
      · intro hX
        exact ⟨X, hX, rfl⟩
    show (q * h * p * X - X * (q * h * p) = 0) ↔ X ∈ OMA.S_mo_388958.levi
    rw [key]
    exact hmem

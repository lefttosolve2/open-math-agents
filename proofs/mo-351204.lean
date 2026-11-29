import OMAStatements.S_mo_351204
import Mathlib
open Matrix

theorem anti_trace (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det = 1) (h : A * B = -(B * A)) : A.trace = 0 := by
  have hu : IsUnit B.det := by simp [hB]
  have hbi : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hu
  have hab : A = -(B * A * B⁻¹) := by
    calc
      A = (A * B) * B⁻¹ := by rw [mul_assoc, hbi, mul_one]
      _ = -(B * A * B⁻¹) := by rw [h, neg_mul]
  have ht : (B * A * B⁻¹).trace = A.trace := by
    calc
      (B * A * B⁻¹).trace = (B⁻¹ * (B * A)).trace := by exact Matrix.trace_mul_comm (B * A) B⁻¹
      _ = A.trace := by rw [← mul_assoc, Matrix.nonsing_inv_mul B hu, one_mul]
  have hs : A.trace = - A.trace := by
    calc
      A.trace = -(B * A * B⁻¹).trace := by simpa only [trace_neg] using congrArg Matrix.trace hab
      _ = - A.trace := by rw [ht]
  linarith

theorem anti_impossible (A B : Matrix (Fin 2) (Fin 2) ℝ)
  (ha : A.det = 1) (hb : B.det = 1) (h : A * B = -(B * A)) : False := by
  have hat : A.trace = 0 := anti_trace A B hb h
  have hbt : B.trace = 0 := anti_trace B A ha (by rw [h]; simp)
  have aeq : A 1 1 = -(A 0 0) := by
    simp only [Matrix.trace_fin_two] at hat
    linarith
  have beq : B 1 1 = -(B 0 0) := by
    simp only [Matrix.trace_fin_two] at hbt
    linarith
  have da : (A 0 0) ^ 2 + A 0 1 * A 1 0 = -1 := by
    rw [Matrix.det_fin_two, aeq] at ha
    nlinarith
  have db : (B 0 0) ^ 2 + B 0 1 * B 1 0 = -1 := by
    rw [Matrix.det_fin_two, beq] at hb
    nlinarith
  have anti : 2 * (A 0 0) * (B 0 0) + A 0 1 * B 1 0 + A 1 0 * B 0 1 = 0 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at hh
    nlinarith
  have key : (A 0 1 * B 1 0 - A 1 0 * B 0 1)^2 +
      4 * ((A 0 0)^2 + (B 0 0)^2 + 1) = 0 := by
    have hprod : (A 0 1 * A 1 0) * (B 0 1 * B 1 0) =
        ((A 0 0)^2 + 1) * ((B 0 0)^2 + 1) := by
      calc
        (A 0 1 * A 1 0) * (B 0 1 * B 1 0) =
          (-(A 0 0)^2 - 1) * (-(B 0 0)^2 - 1) := by rw [show A 0 1 * A 1 0 = - (A 0 0)^2 - 1 by linarith, show B 0 1 * B 1 0 = - (B 0 0)^2 - 1 by linarith]
        _ = _ := by ring
    calc
      (A 0 1 * B 1 0 - A 1 0 * B 0 1)^2 +
         4 * ((A 0 0)^2 + (B 0 0)^2 + 1) =
          (A 0 1 * B 1 0 + A 1 0 * B 0 1)^2 -
          4 * ((A 0 1 * A 1 0) * (B 0 1 * B 1 0)) +
          4 * ((A 0 0)^2 + (B 0 0)^2 + 1) := by ring
      _ = 0 := by
        rw [hprod, show A 0 1 * B 1 0 + A 1 0 * B 0 1 =
          -2 * A 0 0 * B 0 0 by linarith [anti]]
        ring
  nlinarith [sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1), sq_nonneg (A 0 0), sq_nonneg (B 0 0)]

private def minusSL (R : Type*) [CommRing R] : SpecialLinearGroup (Fin 2) R := ⟨-1, by simp [Matrix.det_neg]⟩

private theorem anti_of_comm {R : Type*} [CommRing R] (A B : SpecialLinearGroup (Fin 2) R)
    (h : ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = -1) :
    (A : Matrix (Fin 2) (Fin 2) R) * B = -(B * A) := by
  have hg : A * B * A⁻¹ * B⁻¹ = minusSL R := by
    apply Subtype.ext
    exact h
  have hanti : A * B = minusSL R * (B * A) := by
    calc
      A * B = (A * B * A⁻¹ * B⁻¹) * (B * A) := by group
      _ = minusSL R * (B * A) := by rw [hg]
  have hm := congrArg (fun C : SpecialLinearGroup (Fin 2) R => (C : Matrix (Fin 2) (Fin 2) R)) hanti
  change (A : Matrix (Fin 2) (Fin 2) R) * B =
    ((minusSL R * (B * A) : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) at hm
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at hm
  change (A : Matrix (Fin 2) (Fin 2) R) * B =
    (-1 : Matrix (Fin 2) (Fin 2) R) * (B * A) at hm
  simpa only [neg_mul, one_mul] using hm


theorem no_real_comm : ¬ ∃ A B : SpecialLinearGroup (Fin 2) ℝ,
  ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  rintro ⟨A,B,h⟩
  exact anti_impossible A B A.property B.property (anti_of_comm A B h)

theorem no_integer_comm : ¬ ∃ A B : SpecialLinearGroup (Fin 2) ℤ,
  ((A * B * A⁻¹ * B⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
  rintro ⟨A,B,h⟩
  let AR : Matrix (Fin 2) (Fin 2) ℝ := (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  let BR : Matrix (Fin 2) (Fin 2) ℝ := (B : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)
  have ha : AR.det = 1 := by
    have hA := A.property
    simp only [Matrix.det_fin_two] at hA ⊢
    change ((A.val 0 0 : ℤ) : ℝ) * ((A.val 1 1 : ℤ) : ℝ) -
      ((A.val 0 1 : ℤ) : ℝ) * ((A.val 1 0 : ℤ) : ℝ) = 1
    exact_mod_cast hA
  have hb : BR.det = 1 := by
    have hB := B.property
    simp only [Matrix.det_fin_two] at hB ⊢
    change ((B.val 0 0 : ℤ) : ℝ) * ((B.val 1 1 : ℤ) : ℝ) -
      ((B.val 0 1 : ℤ) : ℝ) * ((B.val 1 0 : ℤ) : ℝ) = 1
    exact_mod_cast hB
  have hanti : AR * BR = -(BR * AR) := by
    have hz := anti_of_comm A B h
    have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M.map (Int.castRingHom ℝ)) hz
    have hneg : ((-(B * A : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.castRingHom ℝ)) =
        -((B * A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) := by
      ext i j
      simp
    rw [Matrix.map_mul, hneg, Matrix.map_mul] at hc
    exact hc
  exact anti_impossible AR BR ha hb hanti

theorem OMA.solution : type_of% @OMA.S_mo_351204.main := by
  constructor
  · exact no_integer_comm
  · exact no_real_comm

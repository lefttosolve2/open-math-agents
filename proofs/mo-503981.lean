import OMAStatements.S_mo_503981
import Mathlib

open OMA

lemma mat_ext {R : Type*} [CommRing R] {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma contract_val {R : Type*} [CommRing R] (t : R) (p : OMA.S_mo_503981.Parabolic R) :
    (OMA.S_mo_503981.contract t p).val = !![p.val 0 0, t * p.val 0 1; 0, p.val 1 1] := rfl

theorem OMA.solution : type_of% @OMA.S_mo_503981.main := by
  intro R _
  constructor
  · intro a p
    ext i j
    fin_cases i <;> fin_cases j
    · simp [OMA.S_mo_503981.contract, OMA.S_mo_503981.cocharacter,
        Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, p.property.1, mul_assoc, mul_left_comm, mul_comm]
    · simp [OMA.S_mo_503981.contract, OMA.S_mo_503981.cocharacter,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · simp [OMA.S_mo_503981.contract, OMA.S_mo_503981.cocharacter,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, p.property.1]
    · simp [OMA.S_mo_503981.contract, OMA.S_mo_503981.cocharacter,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  constructor
  · intro a
    constructor
    · intro h
      have he := h (⟨!![1, 1; 0, 1], by
        constructor
        · rfl
        · simp [Matrix.det_fin_two]⟩, 1)
      have ho := congrArg (fun z => z.1.val 0 1) he
      dsimp [OMA.S_mo_503981.rees, OMA.S_mo_503981.diagonalAction,
        OMA.S_mo_503981.contract] at ho
      have ha : (a : R) * (a : R) = (a : R) := by simpa using ho
      have : (a : R) = 1 := by
        calc
          (a : R) = (a : R) * 1 := by simp
          _ = (a : R) * ((a : R) * (↑(a⁻¹) : R)) := by simp
          _ = ((a : R) * (a : R)) * (↑(a⁻¹) : R) := by ring
          _ = (a : R) * (↑(a⁻¹) : R) := by rw [ha]
          _ = 1 := by simp
      exact Units.ext this
    · intro ha
      subst a
      intro q
      simp [OMA.S_mo_503981.rees, OMA.S_mo_503981.diagonalAction,
        OMA.S_mo_503981.contract]
  · intro a q
    ext <;> simp [OMA.S_mo_503981.rees, OMA.S_mo_503981.sourceAction,
      OMA.S_mo_503981.diagonalAction, OMA.S_mo_503981.contract,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring

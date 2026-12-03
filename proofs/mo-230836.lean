import OMAStatements.S_mo_230836
import Mathlib

open Matrix OMA.S_mo_230836

theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  have dmul (a b : Matrix (Fin n) (Fin n) R) :
      (a*b).map D = a.map D * b + a * b.map D := by
    ext i j
    simp [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul,
      Finset.sum_add_distrib, mul_comm, add_comm]
  constructor
  · have h1 : (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simp [act, h1]
  · intro g h
    simp only [act, Units.val_mul, _root_.mul_inv_rev, dmul, add_mul, mul_add]
    let G := (g : Matrix (Fin n) (Fin n) R)
    let H := (h : Matrix (Fin n) (Fin n) R)
    let Gi := ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
    let Hi := ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
    have eh : H * Hi = 1 := Units.mul_inv h
    simp only [mul_assoc]
    rw [← mul_assoc H Hi Gi, eh, one_mul]
    abel

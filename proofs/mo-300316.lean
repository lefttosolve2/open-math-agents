import OMAStatements.S_mo_300316
import Mathlib

open OMA.S_mo_300316

theorem OMA.mo300316_trace {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix.trace (sprod X Y) = 0 := by
  unfold sprod
  rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_mul_comm Y X]
  simp only [Fintype.card_fin, smul_eq_mul]
  have h : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp
  ring

theorem OMA.mo300316_equiv {n : ℕ} (X Y Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Z * sprod X Y - sprod X Y * Z = sprod (Z * X - X * Z) Y + sprod X (Z * Y - Y * Z) := by
  have htr : Matrix.trace ((Z * X - X * Z) * Y) + Matrix.trace (X * (Z * Y - Y * Z)) = 0 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    have h1 : Matrix.trace (Z * (X * Y)) = Matrix.trace (X * (Y * Z)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact (Matrix.trace_mul_cycle X Y Z).symm
    rw [h1]
    ring
  have hR : sprod (Z * X - X * Z) Y + sprod X (Z * Y - Y * Z) =
      (Z * X - X * Z) * Y + Y * (Z * X - X * Z) + (X * (Z * Y - Y * Z) + (Z * Y - Y * Z) * X) -
        ((2 : ℂ) / (n + 1) * (Matrix.trace ((Z * X - X * Z) * Y) + Matrix.trace (X * (Z * Y - Y * Z)))) •
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    unfold sprod
    rw [mul_add, add_smul]
    abel
  rw [hR, htr, mul_zero, zero_smul, sub_zero]
  unfold sprod
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_300316.main := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _
    refine ⟨OMA.mo300316_trace X Y, ?_⟩
    unfold sprod
    rw [Matrix.trace_mul_comm X Y, add_comm (X * Y)]
  · intro X Y Z
    exact OMA.mo300316_equiv X Y Z
  · have h01 : (1 : Fin (n + 1)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)] at this
    refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_, ?_, ?_⟩
    · exact Matrix.trace_single_eq_of_ne 0 1 (1 : ℂ) (Ne.symm h01)
    · exact Matrix.trace_single_eq_of_ne 1 0 (1 : ℂ) h01
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      unfold sprod at h00
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, Matrix.trace_single_eq_same] at h00
      simp [h01] at h00
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp at h00
      have : (n : ℂ) = 1 := by linear_combination h00
      have : n = 1 := by exact_mod_cast this
      omega

import OMAStatements.S_arxiv_2505_21373
import Mathlib

namespace Ax250521373

open OMA.S_arxiv_2505_21373

theorem ext2 (M N : Matrix (Fin 2) (Fin 2) ℤ) (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

theorem e00 (n k : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) : (DbNeg n * A * DaPow k) 0 0 = A 0 0 := by
  simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem e01 (n k : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (DbNeg n * A * DaPow k) 0 1 = A 0 0 * k + A 0 1 := by
  simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem e10 (n k : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (DbNeg n * A * DaPow k) 1 0 = n * A 0 0 + A 1 0 := by
  simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem e11 (n k : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (DbNeg n * A * DaPow k) 1 1 = (n * A 0 0 + A 1 0) * k + (n * A 0 1 + A 1 1) := by
  simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem jstep (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = 1) :
    J * A⁻¹ * J = !![A 0 0, -A 1 0; -A 0 1, A 1 1] := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  apply ext2 <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

theorem R1 (A A' : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1) (hA' : A'.det = 1)
    (h00 : A' 0 0 = A 0 0) (hd : A 0 0 ∣ A' 1 0 - A 1 0) : OneStep A A' := by
  obtain ⟨n, hn⟩ := hd
  rw [Matrix.det_fin_two] at hA hA'
  rw [h00] at hA'
  left
  refine ⟨n, (A' 0 1 - A 0 1) * A 1 1 - A 0 1 * (A' 1 1 - n * A' 0 1 - A 1 1), ?_⟩
  apply ext2
  · rw [e00, h00]
  · rw [e01]
    linear_combination (-(A' 0 1)) * hA + A 0 1 * hA' + A 0 1 * A' 0 1 * hn
  · rw [e10]
    linear_combination hn
  · rw [e11]
    linear_combination (-(A' 1 1)) * hA
      + (A' 1 1 * A 0 1 + ((A' 0 1 - A 0 1) * A 1 1
        - A 0 1 * (A' 1 1 - n * A' 0 1 - A 1 1))) * hn
      + (A 1 1 + n * A 0 1) * hA'

theorem inv_of_reach (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1)
    (h : Relation.ReflTransGen OneStep A B) :
    B.det = 1 ∧ B 0 0 = A 0 0 ∧
      (A 0 0 ∣ B 1 0 - A 1 0 ∨ A 0 0 ∣ 1 - A 1 0 * B 1 0) := by
  induction h with
  | refl => exact ⟨hA, rfl, Or.inl ⟨0, by ring⟩⟩
  | @tail B C _ hstep ih =>
    obtain ⟨hdet, h00, halt⟩ := ih
    have hdB := hdet
    rw [Matrix.det_fin_two] at hdB
    rcases hstep with ⟨n, k, rfl⟩ | rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.det_mul, Matrix.det_mul, hdet]
        simp [DbNeg, DaPow, Matrix.det_fin_two]
      · rw [e00, h00]
      · rw [e10]
        rcases halt with ⟨t, ht⟩ | ⟨t, ht⟩
        · left
          exact ⟨n + t, by linear_combination n * h00 + ht⟩
        · right
          exact ⟨t - A 1 0 * n, by linear_combination (-(A 1 0 * n)) * h00 + ht⟩
    · rw [jstep B hdet]
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]
        linear_combination hdB
      · show B 0 0 = A 0 0
        exact h00
      · show A 0 0 ∣ -B 0 1 - A 1 0 ∨ A 0 0 ∣ 1 - A 1 0 * -B 0 1
        rcases halt with ⟨t, ht⟩ | ⟨t, ht⟩
        · right
          exact ⟨B 1 1 - B 0 1 * t, by
            linear_combination (-1 : ℤ) * hdB + B 1 1 * h00 - B 0 1 * ht⟩
        · left
          exact ⟨-(A 1 0 * B 1 1 + t * B 0 1), by
            linear_combination A 1 0 * hdB - A 1 0 * B 1 1 * h00 - B 0 1 * ht⟩

theorem main' (A A' : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1) (hA' : A'.det = 1) :
    (Relation.ReflTransGen OneStep A A' ↔
      A 0 0 = A' 0 0 ∧
        (Int.ModEq (A 0 0) (A 1 0) (A' 1 0) ∨ Int.ModEq (A 0 0) (A 1 0 * A' 1 0) 1)) := by
  constructor
  · intro h
    obtain ⟨_, h00, halt⟩ := inv_of_reach A A' hA h
    refine ⟨h00.symm, ?_⟩
    rcases halt with h1 | h1
    · left
      exact Int.modEq_iff_dvd.mpr h1
    · right
      exact Int.modEq_iff_dvd.mpr h1
  · rintro ⟨h00, halt⟩
    rcases halt with h1 | h1
    · exact Relation.ReflTransGen.single (R1 A A' hA hA' h00.symm (Int.modEq_iff_dvd.mp h1))
    · have hd := Int.modEq_iff_dvd.mp h1
      obtain ⟨t, ht⟩ := hd
      have hA2 := hA
      rw [Matrix.det_fin_two] at hA2
      have hstep1 : OneStep A (J * A⁻¹ * J) := Or.inr rfl
      have hdet1 : (J * A⁻¹ * J).det = 1 := by
        rw [jstep A hA, Matrix.det_fin_two_of]
        linear_combination hA2
      have hstep2 : OneStep (J * A⁻¹ * J) A' := by
        apply R1 _ _ hdet1 hA'
        · rw [jstep A hA]
          show A' 0 0 = A 0 0
          exact h00.symm
        · rw [jstep A hA]
          show A 0 0 ∣ A' 1 0 - -A 0 1
          exact ⟨A 1 1 * A' 1 0 + A 0 1 * t, by
            linear_combination (-(A' 1 0)) * hA2 + A 0 1 * ht⟩
      exact Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2)

end Ax250521373

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373.main := fun A A' hA hA' _ _ => Ax250521373.main' A A' hA hA'

import OMAStatements.S_arxiv_2505_21373
import Mathlib

open OMA.S_arxiv_2505_21373

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373.main := by
  intro A A' hA hA' _ _
  have hJ : ∀ B : Matrix (Fin 2) (Fin 2) ℤ, B.det = 1 →
      J * B⁻¹ * J = !![B 0 0, -B 1 0; -B 0 1, B 1 1] := by
    intro B hB
    have hinv : B⁻¹ = B.adjugate := by rw [Matrix.inv_def, hB, Ring.inverse_one, one_smul]
    rw [hinv, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have e00 : ∀ (B : Matrix (Fin 2) (Fin 2) ℤ) (n k : ℤ),
      (DbNeg n * B * DaPow k) 0 0 = B 0 0 := by
    intro B n k
    simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    try ring
  have e10 : ∀ (B : Matrix (Fin 2) (Fin 2) ℤ) (n k : ℤ),
      (DbNeg n * B * DaPow k) 1 0 = n * B 0 0 + B 1 0 := by
    intro B n k
    simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    try ring
  have e01 : ∀ (B : Matrix (Fin 2) (Fin 2) ℤ) (n k : ℤ),
      (DbNeg n * B * DaPow k) 0 1 = B 0 0 * k + B 0 1 := by
    intro B n k
    simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    try ring
  have e11 : ∀ (B : Matrix (Fin 2) (Fin 2) ℤ) (n k : ℤ),
      (DbNeg n * B * DaPow k) 1 1 = (n * B 0 0 + B 1 0) * k + (n * B 0 1 + B 1 1) := by
    intro B n k
    simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    try ring
  have R1 : ∀ B B' : Matrix (Fin 2) (Fin 2) ℤ, B.det = 1 → B'.det = 1 → B 0 0 = B' 0 0 →
      (∃ n, B' 1 0 - B 1 0 = B 0 0 * n) → OneStep B B' := by
    intro B B' hB hB' h00 hn
    obtain ⟨n, hn⟩ := hn
    left
    refine ⟨n, B 1 1 * B' 0 1 - B 0 1 * B' 1 1 + n * B 0 1 * B' 0 1, ?_⟩
    rw [Matrix.det_fin_two] at hB hB'
    rw [← h00] at hB'
    ext i j
    fin_cases i <;> fin_cases j
    · show B' 0 0 = (DbNeg n * B * DaPow _) 0 0
      rw [e00]; exact h00.symm
    · show B' 0 1 = (DbNeg n * B * DaPow _) 0 1
      rw [e01]
      linear_combination (-B' 0 1) * hB + B 0 1 * hB' + B 0 1 * B' 0 1 * hn
    · show B' 1 0 = (DbNeg n * B * DaPow _) 1 0
      rw [e10]
      linear_combination hn
    · show B' 1 1 = (DbNeg n * B * DaPow _) 1 1
      rw [e11]
      linear_combination (-B' 1 1) * hB + (B 1 1 + n * B 0 1) * hB'
        + (B 1 1 * B' 0 1 + n * B 0 1 * B' 0 1) * hn
  have fwd : ∀ B, Relation.ReflTransGen OneStep A B →
      B.det = 1 ∧ B 0 0 = A 0 0 ∧
        (Int.ModEq (A 0 0) (A 1 0) (B 1 0) ∨ Int.ModEq (A 0 0) (A 1 0 * B 1 0) 1) := by
    intro B h
    induction h with
    | refl => exact ⟨hA, rfl, Or.inl (Int.ModEq.refl _)⟩
    | tail hab hbc ih =>
      rename_i b c
      obtain ⟨hdb, h00, hmod⟩ := ih
      rcases hbc with ⟨n, k, rfl⟩ | rfl
      · refine ⟨?_, ?_, ?_⟩
        · rw [Matrix.det_mul, Matrix.det_mul, hdb]
          simp [DbNeg, DaPow, Matrix.det_fin_two]
        · rw [e00]; exact h00
        · rw [e10]
          have hcb : Int.ModEq (A 0 0) (n * b 0 0 + b 1 0) (b 1 0) := by
            rw [Int.modEq_iff_dvd]
            exact ⟨-n, by rw [h00]; ring⟩
          rcases hmod with h | h
          · exact Or.inl (h.trans hcb.symm)
          · exact Or.inr ((hcb.mul_left _).trans h)
      · rw [hJ b hdb]
        have hdb' := hdb
        rw [Matrix.det_fin_two] at hdb'
        refine ⟨?_, ?_, ?_⟩
        · rw [Matrix.det_fin_two_of]
          linear_combination hdb'
        · simpa using h00
        · have hcb1 : Int.ModEq (A 0 0) (-b 0 1 * b 1 0) 1 := by
            rw [Int.modEq_iff_dvd]
            exact ⟨b 1 1, by rw [← h00]; linear_combination (-1 : ℤ) * hdb'⟩
          have e : (!![b 0 0, -b 1 0; -b 0 1, b 1 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = -b 0 1 := by
            simp
          rw [e]
          rcases hmod with h | h
          · right
            have h1 := h.mul_right (-b 0 1)
            rw [mul_comm (b 1 0)] at h1
            exact h1.trans hcb1
          · left
            have h1 := hcb1.mul_left (A 1 0)
            have h2 := h.mul_right (-b 0 1)
            have e1 : A 1 0 * (-b 0 1 * b 1 0) = A 1 0 * b 1 0 * (-b 0 1) := by ring
            rw [e1, mul_one] at h1
            rw [one_mul] at h2
            exact h1.symm.trans h2
  constructor
  · intro h
    obtain ⟨-, h00, hmod⟩ := fwd A' h
    exact ⟨h00.symm, hmod⟩
  · rintro ⟨h00, hmod⟩
    rcases hmod with h | h
    · obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.mp h
      exact Relation.ReflTransGen.single (R1 A A' hA hA' h00 ⟨n, hn⟩)
    · obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp h
      have hA2 := hA
      rw [Matrix.det_fin_two] at hA2
      have hB : (J * A⁻¹ * J).det = 1 := by
        rw [hJ A hA, Matrix.det_fin_two_of]
        linear_combination hA2
      have hstep : OneStep (J * A⁻¹ * J) A' := by
        apply R1 _ _ hB hA'
        · rw [hJ A hA]; simpa using h00
        · rw [hJ A hA]
          refine ⟨A 1 1 * A' 1 0 + m * A 0 1, ?_⟩
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val', Matrix.cons_val_fin_one]
          linear_combination (-A' 1 0) * hA2 + A 0 1 * hm
      exact Relation.ReflTransGen.head (Or.inr rfl) (Relation.ReflTransGen.single hstep)

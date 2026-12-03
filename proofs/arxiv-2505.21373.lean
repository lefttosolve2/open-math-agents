import OMAStatements.S_arxiv_2505_21373
import Mathlib

open OMA.S_arxiv_2505_21373

theorem OMA.det2_2505 (B : Matrix (Fin 2) (Fin 2) ℤ) : B.det = B 0 0 * B 1 1 - B 0 1 * B 1 0 :=
  Matrix.det_fin_two B

theorem OMA.D_2505 (B : Matrix (Fin 2) (Fin 2) ℤ) (n k : ℤ) :
    DbNeg n * B * DaPow k = !![B 0 0, B 0 0 * k + B 0 1; n * B 0 0 + B 1 0,
      (n * B 0 0 + B 1 0) * k + (n * B 0 1 + B 1 1)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

theorem OMA.J_2505 (B : Matrix (Fin 2) (Fin 2) ℤ) (hB : B.det = 1) :
    J * B⁻¹ * J = !![B 0 0, -B 1 0; -B 0 1, B 1 1] := by
  rw [Matrix.inv_def, hB, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.md_2505 {p a b : ℤ} : Int.ModEq p a b ↔ p ∣ b - a := Int.modEq_iff_dvd

theorem OMA.step1_2505 (B C : Matrix (Fin 2) (Fin 2) ℤ) (hB : B.det = 1) (hC : C.det = 1)
    (h00 : B 0 0 = C 0 0) (h : Int.ModEq (B 0 0) (B 1 0) (C 1 0)) : OneStep B C := by
  left
  rw [OMA.det2_2505] at hB hC
  rw [← h00] at hC
  obtain ⟨n, hn⟩ := OMA.md_2505.mp h
  by_cases hp0 : B 0 0 = 0
  · have hq : C 1 0 = B 1 0 := by rw [hp0, zero_mul] at hn; linarith
    rw [hp0] at hB hC
    rw [hq] at hC
    have h01 : B 0 1 = C 0 1 := by
      linear_combination (-(B 0 1)) * hC + (C 0 1) * hB
    refine ⟨0, -(B 0 1) * (C 1 1 - B 1 1), ?_⟩
    rw [OMA.D_2505]
    ext i j; fin_cases i <;> fin_cases j
    · simp [h00]
    · simp [hp0, h01]
    · simp [hq]
    · simp
      linear_combination (B 1 1 - C 1 1) * hB
  · have hcop : IsCoprime (B 0 0) (B 1 0) := ⟨B 1 1, -(B 0 1), by linear_combination hB⟩
    have hdiv : B 0 0 ∣ B 1 0 * (C 0 1 - B 0 1) := by
      refine ⟨C 1 1 - n * C 0 1 - B 1 1, ?_⟩
      linear_combination (-1 : ℤ) * hC + hB - C 0 1 * hn
    obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_left hdiv
    refine ⟨n, m, ?_⟩
    rw [OMA.D_2505]
    have e11 : (n * B 0 0 + B 1 0) * m + (n * B 0 1 + B 1 1) = C 1 1 := by
      have : B 0 0 * ((n * B 0 0 + B 1 0) * m + (n * B 0 1 + B 1 1) - C 1 1) = 0 := by
        linear_combination (-(n * B 0 0 + B 1 0)) * hm + hB - hC - C 0 1 * hn
      have := (mul_eq_zero.mp this).resolve_left hp0
      linarith
    ext i j; fin_cases i <;> fin_cases j
    · simp [h00]
    · simp; linarith
    · simp; linarith
    · simpa using e11.symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373.main := by
  intro A A' hA hA' _ _
  constructor
  · intro h
    have key : ∀ C, Relation.ReflTransGen OneStep A C →
        C.det = 1 ∧ C 0 0 = A 0 0 ∧
          (Int.ModEq (A 0 0) (A 1 0) (C 1 0) ∨ Int.ModEq (A 0 0) (A 1 0 * C 1 0) 1) := by
      intro C hC
      induction hC with
      | refl => exact ⟨hA, rfl, Or.inl rfl⟩
      | tail _ hbc ih =>
        obtain ⟨hdb, hb0, hmod⟩ := ih
        rename_i b c _
        rcases hbc with ⟨n, k, rfl⟩ | rfl
        · rw [OMA.D_2505]
          refine ⟨?_, by simpa using hb0, ?_⟩
          · rw [OMA.det2_2505] at hdb ⊢; simp; linear_combination hdb
          · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
            rcases hmod with hm | hm
            · left
              obtain ⟨t, ht⟩ := OMA.md_2505.mp hm
              exact OMA.md_2505.mpr ⟨t + n, by linear_combination ht + n * hb0⟩
            · right
              obtain ⟨t, ht⟩ := OMA.md_2505.mp hm
              exact OMA.md_2505.mpr ⟨t - A 1 0 * n, by linear_combination ht - A 1 0 * n * hb0⟩
        · rw [OMA.J_2505 b hdb]
          have hd := hdb
          rw [OMA.det2_2505] at hd
          refine ⟨?_, by simpa using hb0, ?_⟩
          · rw [OMA.det2_2505]; simp; linear_combination hd
          · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
            rcases hmod with hm | hm
            · right
              obtain ⟨t, ht⟩ := OMA.md_2505.mp hm
              refine OMA.md_2505.mpr ⟨b 1 1 - t * b 0 1, ?_⟩
              linear_combination (-1 : ℤ) * hd - b 0 1 * ht + b 1 1 * hb0
            · left
              obtain ⟨t, ht⟩ := OMA.md_2505.mp hm
              refine OMA.md_2505.mpr ⟨-(b 0 1) * t - A 1 0 * b 1 1, ?_⟩
              linear_combination (-(b 0 1)) * ht + A 1 0 * hd - A 1 0 * b 1 1 * hb0
    obtain ⟨_, h0, hm⟩ := key A' h
    exact ⟨h0.symm, hm⟩
  · rintro ⟨h0, hm⟩
    rcases hm with hm | hm
    · exact Relation.ReflTransGen.single (OMA.step1_2505 A A' hA hA' h0 hm)
    · have hB : (J * A⁻¹ * J).det = 1 := by
        rw [OMA.J_2505 A hA, OMA.det2_2505]; simp; rw [OMA.det2_2505] at hA; linear_combination hA
      have s1 : OneStep A (J * A⁻¹ * J) := Or.inr rfl
      have s2 : OneStep (J * A⁻¹ * J) A' := by
        apply OMA.step1_2505 _ A' hB hA'
        · rw [OMA.J_2505 A hA]; simpa using h0
        · rw [OMA.J_2505 A hA]
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
          obtain ⟨t, ht⟩ := OMA.md_2505.mp hm
          have hd := hA
          rw [OMA.det2_2505] at hd
          exact OMA.md_2505.mpr ⟨A' 1 0 * A 1 1 + A 0 1 * t, by linear_combination (-(A' 1 0)) * hd + A 0 1 * ht⟩
      exact Relation.ReflTransGen.single s1 |>.tail s2

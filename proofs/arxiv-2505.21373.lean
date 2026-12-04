import OMAStatements.S_arxiv_2505_21373

open OMA.S_arxiv_2505_21373

private lemma det_DbNeg (n : ℤ) : (DbNeg n).det = 1 := by
  simp [DbNeg, Matrix.det_fin_two]

private lemma det_DaPow (k : ℤ) : (DaPow k).det = 1 := by
  simp [DaPow, Matrix.det_fin_two]

private lemma det_J : J.det = -1 := by
  simp [J, Matrix.det_fin_two]

private lemma inv_eq_adj (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1) :
    A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, hA, Ring.inverse_one, one_smul]

private lemma J_inv_J_entries (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1) :
    J * A⁻¹ * J = !![A 0 0, -A 1 0; -A 0 1, A 1 1] := by
  rw [inv_eq_adj A hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two]

private lemma J_inv_J_det (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1) :
    (J * A⁻¹ * J).det = 1 := by
  rw [J_inv_J_entries A hA, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hA
  linarith

private lemma Db_A_Da_entries (A : Matrix (Fin 2) (Fin 2) ℤ) (n k : ℤ) :
    DbNeg n * A * DaPow k =
      !![A 0 0, A 0 0 * k + A 0 1;
         n * A 0 0 + A 1 0, (n * A 0 0 + A 1 0) * k + (n * A 0 1 + A 1 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DbNeg, DaPow, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

private lemma step_from_modEq (B A' : Matrix (Fin 2) (Fin 2) ℤ)
    (hB : B.det = 1) (hA' : A'.det = 1) (hp : B 0 0 = A' 0 0)
    (hq : Int.ModEq (B 0 0) (B 1 0) (A' 1 0)) :
    ∃ n k : ℤ, A' = DbNeg n * B * DaPow k := by
  have hdvd : B 0 0 ∣ A' 1 0 - B 1 0 := Int.modEq_iff_dvd.1 hq
  rcases hdvd with ⟨n, hn⟩
  set r1 : ℤ := B 0 1
  set s1 : ℤ := n * B 0 1 + B 1 1
  set k : ℤ := A' 0 1 * s1 - r1 * A' 1 1
  refine ⟨n, k, ?_⟩
  have hBdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hB
  have hA'det : A' 0 0 * A' 1 1 - A' 0 1 * A' 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hA'
  have hq' : n * B 0 0 + B 1 0 = A' 1 0 := by linarith
  have hB1det : B 0 0 * s1 - r1 * A' 1 0 = 1 := by
    dsimp only [r1, s1]
    linear_combination hBdet + B 0 1 * hq'
  rw [Db_A_Da_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · exact hp.symm
  · dsimp only [k, r1, s1] at hB1det ⊢
    linear_combination -A' 0 1 * hB1det + B 0 1 * hA'det + (B 0 1 * A' 1 1) * hp
  · exact hq'.symm
  · rw [hq']
    dsimp only [k, r1, s1] at hB1det ⊢
    linear_combination s1 * hA'det - A' 1 1 * hB1det + (A' 1 1 * s1) * hp

private lemma fwd (A B : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = 1)
    (h : Relation.ReflTransGen OneStep A B) :
    B.det = 1 ∧ A 0 0 = B 0 0 ∧
      (Int.ModEq (A 0 0) (A 1 0) (B 1 0) ∨ Int.ModEq (A 0 0) (A 1 0 * B 1 0) 1) := by
  induction h with
  | refl =>
    exact ⟨hA, rfl, Or.inl (Int.ModEq.refl _)⟩
  | @tail B C _ hstep ih =>
    rcases ih with ⟨hBdet, hpB, hmodB⟩
    rcases hstep with ⟨n, k, rfl⟩ | rfl
    · have hCdet : (DbNeg n * B * DaPow k).det = 1 := by
        rw [Matrix.det_mul, Matrix.det_mul, det_DbNeg, hBdet, det_DaPow]; ring
      have hC00 : (DbNeg n * B * DaPow k) 0 0 = B 0 0 := by
        rw [Db_A_Da_entries]; simp
      have hC10 : (DbNeg n * B * DaPow k) 1 0 = n * B 0 0 + B 1 0 := by
        rw [Db_A_Da_entries]; simp
      have hBC : Int.ModEq (A 0 0) (B 1 0) ((DbNeg n * B * DaPow k) 1 0) := by
        rw [Int.modEq_iff_dvd, hC10, hpB]
        exact ⟨n, by ring⟩
      refine ⟨hCdet, hpB.trans hC00.symm, ?_⟩
      rcases hmodB with h1 | h2
      · exact Or.inl (h1.trans hBC)
      · exact Or.inr (((Int.ModEq.refl (A 1 0)).mul hBC).symm.trans h2)
    · have hCdet : (J * B⁻¹ * J).det = 1 := J_inv_J_det B hBdet
      have hC00 : (J * B⁻¹ * J) 0 0 = B 0 0 := by
        rw [J_inv_J_entries B hBdet]; simp
      have hC10 : (J * B⁻¹ * J) 1 0 = -B 0 1 := by
        rw [J_inv_J_entries B hBdet]; simp
      have hBC : Int.ModEq (A 0 0) (B 1 0 * (J * B⁻¹ * J) 1 0) 1 := by
        rw [Int.modEq_iff_dvd, hC10, hpB]
        have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
          simpa [Matrix.det_fin_two] using hBdet
        exact ⟨B 1 1, by linarith⟩
      refine ⟨hCdet, hpB.trans hC00.symm, ?_⟩
      rcases hmodB with h1 | h2
      · exact Or.inr ((h1.mul (Int.ModEq.refl _)).trans hBC)
      · refine Or.inl ?_
        have hstep1 : Int.ModEq (A 0 0) ((A 1 0 * B 1 0) * (J * B⁻¹ * J) 1 0) (1 * (J * B⁻¹ * J) 1 0) :=
          h2.mul (Int.ModEq.refl _)
        have hstep2 : Int.ModEq (A 0 0) (A 1 0 * (B 1 0 * (J * B⁻¹ * J) 1 0)) (A 1 0 * 1) :=
          (Int.ModEq.refl _).mul hBC
        rw [mul_assoc] at hstep1
        rw [one_mul] at hstep1
        rw [mul_one] at hstep2
        exact hstep2.symm.trans hstep1

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373.main := by
  intro A A' hA hA' _ _
  constructor
  · intro h
    exact (fwd A A' hA h).2
  · rintro ⟨hp, hmod | hinv⟩
    · exact Relation.ReflTransGen.single (Or.inl (step_from_modEq A A' hA hA' hp hmod))
    · set B := J * A⁻¹ * J
      have hAB : OneStep A B := Or.inr rfl
      have hBdet : B.det = 1 := J_inv_J_det A hA
      have hB00 : B 0 0 = A 0 0 := by dsimp only [B]; rw [J_inv_J_entries A hA]; simp
      have hB10 : B 1 0 = -A 0 1 := by dsimp only [B]; rw [J_inv_J_entries A hA]; simp
      have hAB_prod : Int.ModEq (A 0 0) (A 1 0 * B 1 0) 1 := by
        rw [Int.modEq_iff_dvd, hB10]
        have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
          simpa [Matrix.det_fin_two] using hA
        exact ⟨A 1 1, by linarith⟩
      have hBA'_mod : Int.ModEq (B 0 0) (B 1 0) (A' 1 0) := by
        rw [hB00]
        have h1 : Int.ModEq (A 0 0) (B 1 0 * (A 1 0 * A' 1 0)) (B 1 0 * 1) :=
          (Int.ModEq.refl _).mul hinv
        have h2 : Int.ModEq (A 0 0) ((A 1 0 * B 1 0) * A' 1 0) (1 * A' 1 0) :=
          hAB_prod.mul (Int.ModEq.refl _)
        have hassoc : B 1 0 * (A 1 0 * A' 1 0) = (A 1 0 * B 1 0) * A' 1 0 := by ring
        rw [hassoc, mul_one] at h1
        rw [one_mul] at h2
        exact h1.symm.trans h2
      have hBA' : OneStep B A' := Or.inl (step_from_modEq B A' hBdet hA' (hB00.trans hp) hBA'_mod)
      exact Relation.ReflTransGen.head hAB (Relation.ReflTransGen.single hBA')

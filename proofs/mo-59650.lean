import OMAStatements.S_mo_59650

-- Problem: SO(3) bundles on K3
-- Upstream: formal-conjectures statements/mo-59650.lean:0 (declaration OMA.S_mo_59650.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_59650

private def orthSum2 {m n : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin (m + n)) (Fin (m + n)) (ZMod 2) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

private lemma orthSum_map {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin n) (Fin n) ℤ) :
    (orthSum A B).map (Int.cast : ℤ → ZMod 2) =
      orthSum2 (A.map (Int.cast : ℤ → ZMod 2)) (B.map (Int.cast : ℤ → ZMod 2)) := by
  ext i j
  simp only [orthSum, orthSum2, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

private lemma orthSum2_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (orthSum2 A B).transpose = orthSum2 A.transpose B.transpose := by
  ext i j
  simp only [orthSum2, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

private lemma orthSum2_mul {m n : ℕ} (A C : Matrix (Fin m) (Fin m) (ZMod 2))
    (B D : Matrix (Fin n) (Fin n) (ZMod 2)) :
    orthSum2 A B * orthSum2 C D = orthSum2 (A * C) (B * D) := by
  have hblocks : Matrix.fromBlocks A (0 : Matrix (Fin m) (Fin n) (ZMod 2)) 0 B *
      Matrix.fromBlocks C 0 0 D = Matrix.fromBlocks (A * C) 0 0 (B * D) := by
    simp [Matrix.fromBlocks_multiply]
  ext i j
  simp only [orthSum2, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp finSumFinEquiv.symm
    (fun k => Matrix.fromBlocks A 0 0 B (finSumFinEquiv.symm i) k *
      Matrix.fromBlocks C 0 0 D k (finSumFinEquiv.symm j))]
  rw [← Matrix.mul_apply, hblocks]

private lemma orthSum2_one {m n : ℕ} :
    orthSum2 (1 : Matrix (Fin m) (Fin m) (ZMod 2)) (1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  ext i j
  simp only [orthSum2, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_one,
    Matrix.one_apply, Equiv.apply_eq_iff_eq]

private def blockH (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if i.1 / 2 = j.1 / 2 ∧ i.1 % 2 ≠ j.1 % 2 then 1 else 0

private lemma orthSum2_blockH {m n : ℕ} (hm : m % 2 = 0) :
    orthSum2 (blockH m) (blockH n) = blockH (m + n) := by
  ext i j
  simp only [orthSum2, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · simp only [finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁, blockH,
        Fin.val_castAdd]
    · simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, blockH, Fin.val_castAdd, Fin.val_natAdd]
      have ha : a.1 < m := a.2
      rw [if_neg]
      omega
  · refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · simp only [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, blockH, Fin.val_castAdd, Fin.val_natAdd]
      have hb : b.1 < m := b.2
      rw [if_neg]
      omega
    · simp only [finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂, blockH,
        Fin.val_natAdd]
      have hiff : (a.1 / 2 = b.1 / 2 ∧ a.1 % 2 ≠ b.1 % 2) ↔
          ((m + a.1) / 2 = (m + b.1) / 2 ∧ (m + a.1) % 2 ≠ (m + b.1) % 2) := by
        omega
      simp only [hiff]

private lemma H_map_eq : H.map (Int.cast : ℤ → ZMod 2) = blockH 2 := by decide

private lemma H_entry_mod2 (a b : Fin 2) :
    ((H a b : ℤ) : ZMod 2) = if a.1 ≠ b.1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma elevenH_map_eq : elevenH.map (Int.cast : ℤ → ZMod 2) = blockH 22 := by
  funext (i : Fin (11 * 2)) (j : Fin (11 * 2))
  simp only [elevenH, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, finProdFinEquiv_symm_apply, Int.cast_mul, blockH]
  have h1 : (((1 : Matrix (Fin 11) (Fin 11) ℤ) (Fin.divNat i) (Fin.divNat j) : ℤ) : ZMod 2) =
      if i.1 / 2 = j.1 / 2 then 1 else 0 := by
    simp only [Matrix.one_apply, Fin.ext_iff, Fin.divNat]
    split_ifs <;> simp
  rw [h1, H_entry_mod2]
  change ((if i.1 / 2 = j.1 / 2 then (1 : ZMod 2) else 0) *
      if i.1 % 2 ≠ j.1 % 2 then 1 else 0) =
    if i.1 / 2 = j.1 / 2 ∧ i.1 % 2 ≠ j.1 % 2 then 1 else 0
  split_ifs <;> simp_all

private def Q8 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 1, 0, 1, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

private def Q8inv : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 1, 0;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

private lemma Q8_mul_inv : Q8 * Q8inv = 1 := by decide

private lemma Q8_cong :
    Q8.transpose * (-CartanMatrix.E₈).map (Int.cast : ℤ → ZMod 2) * Q8 = blockH 8 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_59650.main := by
  let I6 : Matrix (Fin (2 + (2 + 2))) (Fin (2 + (2 + 2))) (ZMod 2) := 1
  let P := orthSum2 (orthSum2 Q8 Q8) I6
  let Pinv := orthSum2 (orthSum2 Q8inv Q8inv) I6
  refine ⟨P, ?_, ?_⟩
  · have hmul : P * Pinv = 1 := by
      dsimp only [P, Pinv, I6]
      rw [orthSum2_mul, orthSum2_mul, Q8_mul_inv, mul_one, orthSum2_one, orthSum2_one]
    have hdet : P.det * Pinv.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Pinv.det, hdet⟩
  · change P.transpose *
        (orthSum (orthSum (-CartanMatrix.E₈) (-CartanMatrix.E₈)) (orthSum H (orthSum H H))).map
          (Int.cast : ℤ → ZMod 2) * P =
      elevenH.map (Int.cast : ℤ → ZMod 2)
    rw [elevenH_map_eq]
    dsimp only [P, I6]
    rw [orthSum_map, orthSum_map, orthSum_map, orthSum_map,
      orthSum2_transpose, orthSum2_transpose, Matrix.transpose_one,
      orthSum2_mul, orthSum2_mul, orthSum2_mul, orthSum2_mul,
      Q8_cong, one_mul, mul_one, H_map_eq]
    rw [orthSum2_blockH (by decide : 8 % 2 = 0),
      orthSum2_blockH (by decide : 2 % 2 = 0),
      orthSum2_blockH (by decide : 2 % 2 = 0),
      orthSum2_blockH (by decide : (8 + 8) % 2 = 0)]

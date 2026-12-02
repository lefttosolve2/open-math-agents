import OMAStatements.S_mo_325520
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Kronecker ComplexOrder
open Matrix Polynomial

namespace OMA.S_mo_325520

private lemma partialTranspose_mul {K : Type*} [CommRing K] {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) K)
    (P R : Matrix (Fin m) (Fin m) K) (Q S : Matrix (Fin n) (Fin n) K) :
    partialTranspose ((P ⊗ₖ Q) * A * (R ⊗ₖ S)) =
      (P ⊗ₖ Sᵀ) * partialTranspose A * (R ⊗ₖ Qᵀ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [partialTranspose, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.transpose_apply, Finset.sum_mul]
  let f (c : Fin m) (d : Fin n) (a : Fin m) (b : Fin n) :=
    P i a * Q l b * A (a, b) (c, d) * (R c k * S d j)
  change (∑ c, ∑ d, ∑ a, ∑ b, f c d a b) = _
  apply Finset.sum_congr rfl
  intro c _
  calc
    (∑ d, ∑ a, ∑ b, f c d a b) = ∑ a, ∑ d, ∑ b, f c d a b := Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, f c b a d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, f c b a d := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      dsimp [f]
      ring

private lemma partialTranspose_det {K : Type*} [CommRing K] {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) K)
    (P R : Matrix (Fin m) (Fin m) K) (Q S : Matrix (Fin n) (Fin n) K)
    (hPR : P * R = 1) (hQS : Q * S = 1) :
    (partialTranspose ((P ⊗ₖ Q) * A * (R ⊗ₖ S))).det = (partialTranspose A).det := by
  have h : (P ⊗ₖ Sᵀ) * (R ⊗ₖ Qᵀ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, hPR, hQS,
      Matrix.transpose_one, Matrix.one_kronecker_one]
  rw [partialTranspose_mul]
  calc
    ((P ⊗ₖ Sᵀ) * partialTranspose A * (R ⊗ₖ Qᵀ)).det =
        (partialTranspose A).det * ((P ⊗ₖ Sᵀ) * (R ⊗ₖ Qᵀ)).det := by
      simp only [Matrix.det_mul]
      ring
    _ = (partialTranspose A).det := by simp [h]

private def parityOrder : (Fin 2 × Fin 2) ≃ (Fin 2 ⊕ Fin 2) where
  toFun := fun (i, j) => if i = j then Sum.inl i else Sum.inr i
  invFun := Sum.elim (fun i => (i, i)) (fun i => (i, 1 - i))
  left_inv := by decide
  right_inv := by decide

private def symmetricBlock (a b c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; b, c]

private def blocks (a b c d u v : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (symmetricBlock a u d) 0 0 (symmetricBlock b v c)

private def state (a b c d u v : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (blocks a b c d u v).submatrix parityOrder parityOrder

private lemma partialTranspose_state (a b c d u v : ℂ) :
    partialTranspose (state a b c d u v) = state a b c d v u := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [partialTranspose, state, blocks, parityOrder, symmetricBlock]

private lemma leftMarginal_state (a b c d u v : ℂ) :
    leftMarginal (state a b c d u v) = diagonal ![a + b, c + d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftMarginal, state, blocks, parityOrder, symmetricBlock, Fin.sum_univ_two]

private lemma rightMarginal_state (a b c d u v : ℂ) :
    rightMarginal (state a b c d u v) = diagonal ![a + c, b + d] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rightMarginal, state, blocks, parityOrder, symmetricBlock, Fin.sum_univ_two]

private lemma trace_state (a b c d u v : ℂ) : (state a b c d u v).trace = a + b + (c + d) := by
  simp [Matrix.trace, state, blocks, parityOrder, symmetricBlock, Fintype.sum_prod_type,
    Fin.sum_univ_two]

private lemma det_symmetricBlock (a b c : ℂ) :
    (symmetricBlock a b c).det = a * c - b * b := by
  simp [symmetricBlock, Matrix.det_fin_two]

private lemma det_state (a b c d u v : ℂ) :
    (state a b c d u v).det = (a * d - u * u) * (b * c - v * v) := by
  rw [state, Matrix.det_submatrix_equiv_self, blocks, Matrix.det_fromBlocks_zero₂₁,
    det_symmetricBlock, det_symmetricBlock]

private lemma block_charpoly (a b c r s : ℂ) (hT : a + c = r + s)
    (hD : a * c - b * b = r * s) :
    (symmetricBlock a b c).charpoly = (X - C r) * (X - C s) := by
  have ht : (symmetricBlock a b c).trace = a + c := by
    simp [Matrix.trace, symmetricBlock, Fin.sum_univ_two]
  rw [Matrix.charpoly_fin_two, ht, det_symmetricBlock, hT, hD, map_add, map_mul]
  ring

private lemma charpoly_state (a b c d u v : ℂ) : (state a b c d u v).charpoly =
    (symmetricBlock a u d).charpoly * (symmetricBlock b v c).charpoly := by
  change (Matrix.reindex parityOrder.symm parityOrder.symm (blocks a b c d u v)).charpoly = _
  rw [Matrix.charpoly_reindex, blocks, Matrix.charpoly_fromBlocks_zero₂₁]

private lemma block_psd (a b c : ℝ) (ha : 0 < a) (hd : 0 ≤ a * c - b * b) :
    (symmetricBlock (a : ℂ) (b : ℂ) (c : ℂ)).PosSemidef := by
  let T : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; ((b/a : ℝ) : ℂ), 1]
  let D : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(a : ℂ), ((c - b*b/a : ℝ) : ℂ)]
  have hd' : 0 ≤ c - b*b/a := by
    rw [sub_nonneg, div_le_iff₀ ha]
    simpa [mul_comm] using sub_nonneg.mp hd
  have hD : D.PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    fin_cases i <;> simp [ha.le, sub_nonneg.mp hd', Complex.le_def]
  have hcast : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  convert hD.mul_mul_conjTranspose_same T using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, T, symmetricBlock, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]
  all_goals field_simp
  all_goals ring

private lemma blocks_psd {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 B).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · show (fromBlocks A 0 0 B)ᴴ = fromBlocks A 0 0 B
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, hA.isHermitian.eq,
      hB.isHermitian.eq]
  · intro x
    have h1 := hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 := hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simpa [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_def]
      using add_nonneg h1 h2

private lemma state_psd (a b c d u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ a * d - u * u) (hv : 0 ≤ b * c - v * v) :
    (state a b c d u v).PosSemidef :=
  (blocks_psd (block_psd a u d ha hu) (block_psd b v c hb hv)).submatrix parityOrder

private lemma example_states :
    ∃ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      A.PosSemidef ∧ B.PosSemidef ∧ A.trace = 1 ∧ B.trace = 1 ∧
      A.charpoly = B.charpoly ∧ leftMarginal A = leftMarginal B ∧
      rightMarginal A = rightMarginal B ∧
      (partialTranspose A).det = -(9 / 6400 : ℂ) ∧
      (partialTranspose B).det = (63 / 160000 : ℂ) ∧
      ¬ (partialTranspose A).PosSemidef ∧ (partialTranspose B).PosSemidef := by
  let A := state (2/5) (1/4) (1/4) (1/10) 0 (1/4)
  let B := state (2/5) (1/4) (1/4) (1/10) (1/5) (3/20)
  have hA : A.PosSemidef := by
    simpa [A] using state_psd (2/5) (1/4) (1/4) (1/10) 0 (1/4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB : B.PosSemidef := by
    simpa [B] using state_psd (2/5) (1/4) (1/4) (1/10) (1/5) (3/20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hneg : (partialTranspose A).det = -(9 / 6400 : ℂ) := by
    norm_num [A, partialTranspose_state, det_state]
  have hpos : (partialTranspose B).det = (63 / 160000 : ℂ) := by
    norm_num [B, partialTranspose_state, det_state]
  refine ⟨A, B, hA, hB, ?_, ?_, ?_, ?_, ?_, hneg, hpos, ?_, ?_⟩
  · norm_num [A, trace_state]
  · norm_num [B, trace_state]
  · dsimp only [A, B]
    rw [charpoly_state, charpoly_state,
      block_charpoly (2/5) 0 (1/10) (2/5) (1/10) (by norm_num) (by norm_num),
      block_charpoly (1/4) (1/4) (1/4) 0 (1/2) (by norm_num) (by norm_num),
      block_charpoly (2/5) (1/5) (1/10) 0 (1/2) (by norm_num) (by norm_num),
      block_charpoly (1/4) (3/20) (1/4) (2/5) (1/10) (by norm_num) (by norm_num), mul_comm]
  · simp [A, B, leftMarginal_state]
  · simp [A, B, rightMarginal_state]
  · intro hh
    have hh' := hh.det_nonneg
    rw [hneg, Complex.le_def] at hh'
    norm_num at hh'
  · dsimp only [B]
    rw [partialTranspose_state]
    simpa using state_psd (2/5) (1/4) (1/4) (1/10) (3/20) (1/5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cannot_recover :
    ¬ ∃ f : Polynomial ℂ → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ → ℂ,
      ∀ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, A.PosSemidef → A.trace = 1 →
        f A.charpoly (leftMarginal A) (rightMarginal A) = (partialTranspose A).det := by
  rintro ⟨f, hf⟩
  obtain ⟨A, B, hA, hB, htA, htB, hs, hL, hR, hdA, hdB, _, _⟩ := example_states
  have h := hf A hA htA
  rw [hs, hL, hR, hf B hB htB, hdA, hdB] at h
  norm_num at h

end OMA.S_mo_325520

theorem OMA.solution : type_of% @OMA.S_mo_325520.main := by
  exact ⟨fun _ _ _ _ => OMA.S_mo_325520.partialTranspose_det,
    OMA.S_mo_325520.example_states, OMA.S_mo_325520.cannot_recover⟩

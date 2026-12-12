import OMAStatements.S_oeis_a228561

/-!
The only possible nonzero entry at an even index sum is the entry at 2.
Permuting rows and columns turns each parity into a block triangular
matrix with two copies of a half-size Hankel block, up to transpose.
The odd case uses the exceptional entry as a unit diagonal block.

The block permutations adapt perturbedmuffin's parity argument for
`OeisA228552.conjecture.R3` to the simultaneous quadratic prime indicator.
-/

namespace OMA.R_oeis_a228561_R1

open OMA.S_oeis_a228561

private def entry (s : ℕ) : ℤ := if s.Prime ∧ (4 * s ^ 2 + 1).Prime then 1 else 0

private def mat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => entry (i.val + j.val + 2)

private def hankel (shift k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => entry (2 * (i.val + j.val) + 3 + 2 * shift)

private theorem a_det (n : ℕ) : a n = (mat n).det := by
  unfold a mat
  congr 1
  ext i j
  change entry (i.val + 1 + (j.val + 1)) = entry (i.val + j.val + 2)
  rw [show i.val + 1 + (j.val + 1) = i.val + j.val + 2 by omega]

private theorem entry_even {s : ℕ} (he : s % 2 = 0) (hs : 2 < s) : entry s = 0 := by
  have hn : ¬ s.Prime := by
    intro hp
    rcases hp.eq_two_or_odd with h | h <;> omega
  simp [entry, hn]

private theorem entry_two : entry 2 = 1 := by decide +kernel

private theorem diagonal_nonzero {D B : ℤ} {u : ℤˣ} (h : (u : ℤ) * D = B * B) :
    D ≠ 0 ↔ B ≠ 0 := by
  constructor
  · intro hd hb
    exact mul_ne_zero (Units.ne_zero u) hd (by rw [h, hb, zero_mul])
  · intro hb hd
    exact mul_ne_zero hb hb (by rw [← h, hd, mul_zero])

/-- At an even size, only the unshifted half-size Hankel determinant matters. -/
theorem even_det (k : ℕ) : a (2 * k) ≠ 0 ↔ (hankel 0 k).det ≠ 0 := by
  rw [a_det]
  let A := hankel 0 k
  let M := mat (2 * k)
  let e1 : Fin k ⊕ Fin k ≃ Fin (2 * k) := {
    toFun
      | Sum.inl r => ⟨2 * r.val, by omega⟩
      | Sum.inr r => ⟨2 * r.val + 1, by omega⟩
    invFun i :=
      if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
      else Sum.inr ⟨i.val / 2, by omega⟩
    left_inv x := by
      rcases x with r | r
      · simp only [Nat.mul_mod_right, ↓reduceIte]; congr 1; ext; dsimp; omega
      · simp only [show (2 * r.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]; congr 1; ext; dsimp; omega
    right_inv i := by
      ext
      dsimp only []
      split_ifs <;> dsimp <;> omega
  }
  let e2 := (Equiv.sumComm (Fin k) (Fin k)).trans e1
  let B := Matrix.of fun (r c : Fin k) => M (e1 (Sum.inl r)) (e2 (Sum.inr c))
  have hsub : M.submatrix e1 e2 = Matrix.fromBlocks A.transpose B 0 A := by
    ext x y
    rcases x with r | r <;> rcases y with c | c
    · change entry (2 * r.val + (2 * c.val + 1) + 2) = entry (2 * (c.val + r.val) + 3 + 2 * 0)
      congr 1
      omega
    · rfl
    · change entry (2 * r.val + 1 + (2 * c.val + 1) + 2) = 0
      exact entry_even (by omega) (by omega)
    · change entry (2 * r.val + 1 + 2 * c.val + 2) = entry (2 * (r.val + c.val) + 3 + 2 * 0)
      congr 1
      omega
  have hperm : M.submatrix e1 e2 =
      (M.submatrix e1 e1).submatrix id (Equiv.sumComm (Fin k) (Fin k)) := rfl
  have h := congrArg Matrix.det hsub
  rw [hperm, Matrix.det_permute', Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose] at h
  exact diagonal_nonzero h

/-- At an odd size, the exceptional entry at 2 leaves a shifted half-size block. -/
theorem odd_det (k : ℕ) : a (2 * k + 1) ≠ 0 ↔ (hankel 1 k).det ≠ 0 := by
  rw [a_det]
  let C := hankel 1 k
  let M := mat (2 * k + 1)
  let e1 : (Unit ⊕ Fin k) ⊕ Fin k ≃ Fin (2 * k + 1) := {
    toFun
      | Sum.inl (Sum.inl ()) => ⟨0, by omega⟩
      | Sum.inl (Sum.inr r) => ⟨2 * r.val + 1, by omega⟩
      | Sum.inr r => ⟨2 * r.val + 2, by omega⟩
    invFun i :=
      if h1 : i.val = 0 then Sum.inl (Sum.inl ())
      else if h2 : i.val % 2 = 1 then Sum.inl (Sum.inr ⟨i.val / 2, by have := i.isLt; omega⟩)
      else Sum.inr ⟨i.val / 2 - 1, by have := i.isLt; omega⟩
    left_inv x := by
      rcases x with ⟨⟨⟩ | r⟩ | r
      · simp
      · dsimp only []
        rw [dif_neg (by omega), dif_pos (by omega)]
        congr 2; ext; dsimp; omega
      · dsimp only []
        rw [dif_neg (by omega), dif_neg (by omega)]
        congr 1; ext; dsimp; omega
    right_inv i := by
      ext
      dsimp only []
      split_ifs <;> dsimp <;> omega
  }
  let swapTail : (Unit ⊕ Fin k) ⊕ Fin k ≃ (Unit ⊕ Fin k) ⊕ Fin k := {
    toFun
      | Sum.inl (Sum.inl ()) => Sum.inl (Sum.inl ())
      | Sum.inl (Sum.inr r) => Sum.inr r
      | Sum.inr r => Sum.inl (Sum.inr r)
    invFun
      | Sum.inl (Sum.inl ()) => Sum.inl (Sum.inl ())
      | Sum.inl (Sum.inr r) => Sum.inr r
      | Sum.inr r => Sum.inl (Sum.inr r)
    left_inv x := by rcases x with ⟨⟨⟩ | r⟩ | r <;> rfl
    right_inv x := by rcases x with ⟨⟨⟩ | r⟩ | r <;> rfl
  }
  let e2 := swapTail.trans e1
  let v : Matrix (Fin k) Unit ℤ := Matrix.of fun r _ =>
    M (e1 (Sum.inl (Sum.inr r))) (e2 (Sum.inl (Sum.inl ())))
  let TL : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℤ := Matrix.fromBlocks 1 0 v C
  let TR : Matrix (Unit ⊕ Fin k) (Fin k) ℤ := Matrix.of fun x c => M (e1 (Sum.inl x)) (e2 (Sum.inr c))
  have hsub : M.submatrix e1 e2 = Matrix.fromBlocks TL TR 0 C.transpose := by
    ext x y
    rcases x with ⟨⟨⟩ | r⟩ | r <;> rcases y with ⟨⟨⟩ | c⟩ | c
    · simpa [TL, M, mat, e1, e2, swapTail] using entry_two
    · change entry (0 + (2 * c.val + 2) + 2) = 0
      exact entry_even (by omega) (by omega)
    · rfl
    · rfl
    · change entry (2 * r.val + 1 + (2 * c.val + 2) + 2) = entry (2 * (r.val + c.val) + 3 + 2 * 1)
      congr 1
      omega
    · rfl
    · change entry (2 * r.val + 2 + 0 + 2) = 0
      exact entry_even (by omega) (by omega)
    · change entry (2 * r.val + 2 + (2 * c.val + 2) + 2) = 0
      exact entry_even (by omega) (by omega)
    · change entry (2 * r.val + 2 + (2 * c.val + 1) + 2) = entry (2 * (c.val + r.val) + 3 + 2 * 1)
      congr 1
      omega
  have hdet_tl : TL.det = C.det := by
    simp only [TL, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hperm : M.submatrix e1 e2 = (M.submatrix e1 e1).submatrix id swapTail := rfl
  have h := congrArg Matrix.det hsub
  rw [hperm, Matrix.det_permute', Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁, hdet_tl, Matrix.det_transpose] at h
  exact diagonal_nonzero h

/-- Nonvanishing of the unshifted quadratic-prime Hankel blocks of order at least 15. -/
def H1 : Prop := ∀ k : ℕ, 15 ≤ k → (hankel 0 k).det ≠ 0

/-- Nonvanishing of the shifted quadratic-prime Hankel blocks of order at least 14. -/
def H2 : Prop := ∀ k : ℕ, 14 ≤ k → (hankel 1 k).det ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228561.main := by
  intro h₁ h₂ n hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n = 2 * k by omega, even_det]
    exact h₁ k (by omega)
  · rw [show n = 2 * k + 1 by omega, odd_det]
    exact h₂ k (by omega)

end OMA.R_oeis_a228561_R1

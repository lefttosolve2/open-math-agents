import OMAStatements.S_mo_32164

open Matrix OMA.S_mo_32164

private theorem preserves_reflection {n : ℕ} (ε v : Fin n → ℝ)
    (hq : v ⬝ᵥ (fun i => ε i * v i) ≠ 0) :
    preserves ε (1 - (2 / (v ⬝ᵥ (fun i => ε i * v i))) •
      vecMulVec v (fun i => ε i * v i)) := by
  let w := fun i => ε i * v i
  let q := v ⬝ᵥ w
  let D := diagonal ε
  let C := vecMulVec v w
  let W := vecMulVec w w
  have h₁ : C.transpose * D = W := by
    simp only [C, transpose_vecMulVec, vecMulVec_mul, D, W]
    congr 1
    funext i
    rw [vecMul_diagonal]
    exact mul_comm _ _
  have h₂ : D * C = W := by
    simp only [C, mul_vecMulVec, D, W]
    congr 1
    funext i
    simp [w, mulVec_diagonal]
  have h₃ : W * C = q • W := by
    ext i j
    simp [W, C, vecMulVec_mul_vecMulVec, vecMulVec_apply, q, dotProduct_comm]
    ring
  change (1 - (2 / q) • C).transpose * D * (1 - (2 / q) • C) = D
  rw [transpose_sub, transpose_one, transpose_smul, sub_mul, one_mul, smul_mul, h₁,
    sub_mul]
  ext i j
  simp only [mul_sub, mul_one, Matrix.mul_smul, Matrix.smul_mul, h₂, h₃, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change q ≠ 0 at hq
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_32164.main := by
  classical
  constructor
  · intro n ε hε A
    constructor
    · rintro ⟨hA, hcomm⟩
      let a : Fin n → ℝ := A.diag
      have ha : A = diagonal a := by
        ext i j
        by_cases h : i = j
        · subst j
          simp [a]
        · let d : Fin n → ℝ := fun k => if k = j then -1 else 1
          have hd : preserves ε (diagonal d) := by
            unfold preserves
            rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
            congr 1
            funext k
            by_cases hk : k = j <;> simp [d, hk]
          have hval := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (hcomm _ hd)
          norm_num [mul_diagonal, diagonal_mul, d, h] at hval
          rw [diagonal_apply_ne _ h]
          linarith
      have hall (i j : Fin n) : a i = a j := by
        by_cases hij : i = j
        · simp [hij]
        · let v : Fin n → ℝ := fun k => if k = i then 1 else if k = j then 2 else 0
          let w := fun k => ε k * v k
          let q := v ⬝ᵥ w
          have hj : j ≠ i := Ne.symm hij
          have hq : q = ε i + 4 * ε j := by
            calc
              q = ∑ k ∈ ({i, j} : Finset (Fin n)), v k * w k := by
                unfold q dotProduct
                symm
                apply Finset.sum_subset (Finset.subset_univ _)
                intro k _ hk
                have hi : k ≠ i := by
                  intro h; exact hk (by simp [h])
                have hj' : k ≠ j := by
                  intro h; exact hk (by simp [h])
                simp [v, hi, hj']
              _ = ε i + 4 * ε j := by
                rw [Finset.sum_pair hij]
                simp [v, w, hj]
                ring
          have hqn : q ≠ 0 := by
            rw [hq]
            rcases hε i with hh | hh <;> rcases hε j with hk | hk <;> norm_num [hh, hk]
          let B : Matrix (Fin n) (Fin n) ℝ := 1 - (2 / q) • vecMulVec v w
          have hB : preserves ε B := preserves_reflection ε v hqn
          have hBij : B i j ≠ 0 := by
            have hεj : ε j ≠ 0 := by rcases hε j with h | h <;> rw [h] <;> norm_num
            simp [B, one_apply_ne hij, vecMulVec_apply, v, w, hj, hεj, hqn]
          have hval := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (hcomm B hB)
          simp only [ha, mul_diagonal, diagonal_mul] at hval
          exact mul_right_cancel₀ hBij (by simpa only [mul_comm (B i j)] using hval)
      by_cases hn : n = 0
      · left
        subst n
        ext i j
        exact Fin.elim0 i
      · let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        simp only [preserves] at hA
        rw [ha, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal] at hA
        have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hA
        simp only [diagonal_apply_eq] at he
        have hval : a i = 1 ∨ a i = -1 := by
          have hpow : a i ^ 2 = 1 := by
            rcases hε i with h | h <;> rw [h] at he <;> nlinarith
          exact sq_eq_one_iff.mp hpow
        rcases hval with h | h
        · left
          rw [ha, show a = fun _ => 1 from funext fun j => (hall j i).trans h, diagonal_one]
        · right
          rw [ha, show a = fun _ => -1 from funext fun j => (hall j i).trans h]
          simp [← diagonal_neg, diagonal_one]
    · rintro (rfl | rfl) <;> simp [preserves]
  · intro n
    constructor
    · intro h
      by_contra! hn
      apply h
      have hz : n = 0 := by omega
      subst n
      ext i j
      exact Fin.elim0 i
    · intro hn h
      let i : Fin n := ⟨0, hn⟩
      have hval := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) h
      norm_num at hval

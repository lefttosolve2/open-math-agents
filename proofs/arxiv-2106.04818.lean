import OMAStatements.S_arxiv_2106_04818
import Mathlib

open OMA.S_arxiv_2106_04818

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main := by
  intro F _ _ n ζ h4 hdvd hndvd hord
  have hn : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    subst h0
    refine hndvd ?_
    rw [zero_add, pow_one]
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hw2 : (ζ ^ 2 ^ m) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, ← hord, pow_orderOf_eq_one]
  have hw1 : ζ ^ 2 ^ m ≠ 1 := by
    apply pow_ne_one_of_lt_orderOf (by positivity)
    rw [hord]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hw : ζ ^ 2 ^ m = -1 := by
    have h : (ζ ^ 2 ^ m - 1) * (ζ ^ 2 ^ m + 1) = 0 := by linear_combination hw2
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (sub_eq_zero.mp h) hw1
    · exact eq_neg_of_add_eq_zero_left h
  have h2 : (2 : F) ≠ 0 := by
    intro h
    apply hw1
    rw [hw]
    linear_combination (-1 : F) * h
  have hP2 : (xm ζ * zm) * (xm ζ * zm) = ζ • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xm, zm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hPpow : ∀ k : ℕ, (xm ζ * zm) ^ (2 * k) = ζ ^ k • (1 : Matrix (Fin 2) (Fin 2) F) := by
    intro k
    rw [pow_mul, pow_two, hP2, smul_pow, one_pow]
  have hxpow : ∀ k : ℕ, xm ζ ^ k = !![ζ ^ k, 0; 0, 1] := by
    intro k
    induction k with
    | zero => simp [Matrix.one_fin_two]
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [xm, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xm, ym, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · have hdet : (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
      rw [Matrix.det_fin_two_of]
      intro h
      apply h2
      linear_combination h
    obtain ⟨g, hcoe⟩ : ∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
        (g : Matrix (Fin 2) (Fin 2) F) = !![1, -1; 1, 1] :=
      ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, rfl⟩
    refine ⟨g, ?_⟩
    have hcomm : (g : Matrix (Fin 2) (Fin 2) F) * zm
        = xm ζ ^ (2 ^ (m + 1 - 1)) * (g : Matrix (Fin 2) (Fin 2) F) := by
      rw [hcoe, hxpow, Nat.add_sub_cancel, hw]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [zm, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hcomm, Units.mul_inv_cancel_right]
  · apply orderOf_eq_prime_pow
    · rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring, hPpow, hw]
      intro h
      have h00 : ((-1 : F) • (1 : Matrix (Fin 2) (Fin 2) F)) 0 0
          = (1 : Matrix (Fin 2) (Fin 2) F) 0 0 := by rw [h]
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      apply hw1
      rw [hw]
      exact h00
    · rw [show 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) by ring, hPpow, ← hord, pow_orderOf_eq_one,
        one_smul]
  · rw [show 2 ^ (m + 1) + 1 = 2 * 2 ^ m + 1 by ring, pow_succ, hPpow, hw]
    simp
  · have hdet : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
      rw [Matrix.det_fin_two_of]
      simp
    obtain ⟨g, hcoe⟩ : ∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
        (g : Matrix (Fin 2) (Fin 2) F) = !![1, 0; 0, -1] :=
      ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, rfl⟩
    refine ⟨g, ?_⟩
    have hcomm : (g : Matrix (Fin 2) (Fin 2) F) * (xm ζ * zm)
        = -(xm ζ * zm) * (g : Matrix (Fin 2) (Fin 2) F) := by
      rw [hcoe]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [xm, zm, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hcomm, Units.mul_inv_cancel_right]
